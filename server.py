#!/usr/bin/env python3
"""nettopo — lightweight realtime network topology (stdlib only).

Two zones, kept visually separate:
  * lan  — physical network: routers / AiMesh nodes / APs / switches / clients
  * k8s  — Kubernetes cluster: nodes, namespaces (pods, ingress hosts)

Sources (all optional, configured in topology.json):
  nodes/links         static infra + known devices
  router_sources      ASUS/AiMesh dump (clientlist.json + nmp names + leases + mesh nodes)
  neigh_sources       commands printing `ip neigh` (e.g. via ssh on a LAN host)
  wifi_sources        commands printing `iw dev X station dump` (OpenWrt etc.)
  kubernetes          kubectl -> nodes, namespaces, pods (or from kube-state-metrics), ingresses
  local_arp           /proc/net/arp of this host (off by default: in a pod it only sees pods)
OS is guessed from config > router hints > hostname/vendor > a cached TCP port fingerprint.
"""
import argparse, hashlib, json, math, os, queue, random, re, shutil, socket, subprocess, sys
import threading, time, ipaddress, ssl
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler

HERE = os.path.dirname(os.path.abspath(__file__))
STATE = {"nodes": [], "links": [], "ts": 0}
LOCK = threading.Lock()
SUBSCRIBERS = set()
PREV = {}
MAC_RE = r"[0-9a-fA-F]{2}(?::[0-9a-fA-F]{2}){5}"


def router_ttl():
    """seconds between router reads: quick while somebody has the map open, slow otherwise"""
    return 10 if SUBSCRIBERS else 30


def probe_ttl(node):
    """seconds between reachability checks: phones and tablets sleep, so ask them less (saves their battery)"""
    return 60 if node.get("type") in ("phone", "tablet") else 10


def rate(key, total, now):
    prev = PREV.get(key)
    PREV[key] = (total, now)
    if not prev or total < prev[0] or now <= prev[1]:
        return 0.0
    return (total - prev[0]) / (now - prev[1])


def ipv4(text):
    """canonical IPv4 address, or None. Everything a router or a browser calls an address goes through here:
    ipaddress.ip_address() is not enough, it lets any text through as an IPv6 scope (fe80::1%...)."""
    try:
        return str(ipaddress.IPv4Address(str(text)))
    except ValueError:
        return None


def sh(cmd, timeout=10):
    """stdout of a command: a string runs in a shell (commands from topology.json), a list does not"""
    try:
        return subprocess.run(cmd, shell=isinstance(cmd, str), capture_output=True, text=True, timeout=timeout).stdout
    except (subprocess.SubprocessError, OSError):
        return ""


FAILED = object()  # what a reader returns when the host did not answer
MISSES = 3  # failed reads in a row after which the last answer is dropped


def answered(text, parse, *args):
    """parse(text, ...), or FAILED when the host did not answer (text is None)"""
    return FAILED if text is None else parse(text, *args)


class Cache:
    """value cache with TTL, refreshed in background so the loop never blocks."""
    def __init__(self, pool):
        self.pool, self.data, self.busy, self.misses = pool, {}, set(), {}

    def peek(self, key):
        v = self.data.get(key)
        return v[1] if v else None

    def get(self, key, ttl, fn, *a):
        v = self.peek(key)
        self.refresh(key, ttl, fn, *a)
        return v

    def refresh(self, key, ttl, fn, *a):
        v = self.data.get(key)
        if (v is None or time.time() - v[0] > ttl) and key not in self.busy:
            self.busy.add(key)
            def run():
                try:
                    try:
                        v = fn(*a)
                    except Exception as e:  # an answer that cannot be read is no answer
                        if not self.misses.get(key):  # said once, until it works again
                            name = " ".join(map(str, key)) if isinstance(key, tuple) else key
                            print("reading", name, "failed:", type(e).__name__, e, flush=True)
                        v = FAILED
                    if v is FAILED:  # one lost read must not empty the map
                        self.misses[key] = self.misses.get(key, 0) + 1
                        v = self.peek(key) if self.misses[key] < MISSES else None
                    else:
                        self.misses.pop(key, None)
                    self.data[key] = (time.time(), v)
                finally:
                    self.busy.discard(key)
            self.pool.submit(run)


# ---------------------------------------------------------------- parsers
def parse_proc_arp(text):
    out = {}
    for line in text.splitlines()[1:]:
        p = line.split()
        if len(p) >= 6 and p[3] != "00:00:00:00:00:00" and p[2] != "0x0":
            out[p[3].lower()] = {"ip": p[0], "iface": p[5]}
    return out


def parse_ip_neigh(text):
    out = {}
    for line in text.splitlines():
        m = re.match(rf"(\d+\.\d+\.\d+\.\d+) dev (\S+) lladdr ({MAC_RE}).*?(\w+)$", line.strip())
        if m and m.group(4) != "FAILED":
            out[m.group(3).lower()] = {"ip": m.group(1), "iface": m.group(2), "state": m.group(4)}
    return out


def parse_station_dump(text):
    stations, cur = {}, None
    for line in text.splitlines():
        m = re.match(rf"^Station ({MAC_RE})", line.strip())
        if m:
            cur = stations.setdefault(m.group(1).lower(), {})
            continue
        if cur is None or ":" not in line:
            continue
        k, v = (s.strip() for s in line.split(":", 1))
        if k in ("signal", "signal avg"):
            cur[k.replace(" ", "_")] = int(re.match(r"-?\d+", v).group())
        elif k in ("rx bytes", "tx bytes"):
            cur[k.replace(" ", "_")] = int(v)
        elif k in ("tx bitrate", "rx bitrate", "connected time", "inactive time"):
            cur[k.replace(" ", "_")] = v
    return stations


ASUS_CMD = ("cat /tmp/clientlist.json; echo; echo ===NMP===; cat /jffs/nmp_cl_json.js 2>/dev/null; "
            "echo; echo ===LEASES===; cat /var/lib/misc/dnsmasq.leases; "
            "echo ===MESH===; nvram get cfg_device_list; echo ===SELF===; nvram get productid; nvram get lan_ipaddr")
MODEL_CMD = "nvram get productid"  # install.py: does the login work?


REFUSED = set()  # (host, port, user, password) logins the host said no to
LOGIN_LOCKS = {}  # the same -> one try at a time, so that a wrong password is sent once


class Refused(RuntimeError):
    pass


LOCKED = "nettopo-refused"  # what a locked key (key_line) answers to a command it does not know


def unlocked(out):
    """output of a command on a host -> the same; raises when a locked key did not run it"""
    if out.strip() == LOCKED:
        raise RuntimeError("the key is locked on the router and does not allow this command: make the line again with --key-line")
    return out


def ssh_exec(spec, command, pin=None):
    """Run `command` with paramiko -> (stdout, stderr); raises on failure.
    pin: file that remembers the host key on first contact, when the spec has no known_hosts.
    The key is stored before logging in; if that fails, a password is not sent."""
    import paramiko
    known = spec.get("known_hosts") or (pin if pin and os.path.exists(pin) else None)
    c = paramiko.SSHClient()

    class Remember(paramiko.MissingHostKeyPolicy):
        def missing_host_key(self, client, hostname, key):
            try:
                if not pin:
                    raise OSError("nowhere to store it")
                client.get_host_keys().add(hostname, key.get_name(), key)
                os.makedirs(os.path.dirname(pin), exist_ok=True)
                tmp = f"{pin}.{threading.get_ident()}"
                client.save_host_keys(tmp)
                os.replace(tmp, pin)
            except OSError as e:
                if spec.get("password_file"):
                    raise paramiko.SSHException(f"host key not remembered ({e}), password not sent: set known_hosts")
                print("ssh", hostname, "host key not remembered:", e)

    try:
        if known:
            c.load_host_keys(known)
        c.set_missing_host_key_policy(paramiko.RejectPolicy() if known else Remember())
        user = open(spec["user_file"]).read().strip() if spec.get("user_file") else spec["user"]
        pw = open(spec["password_file"]).read().strip() if spec.get("password_file") else None
        login = (spec["host"], spec.get("port", 22), user, pw)
        with LOGIN_LOCKS.setdefault(login, threading.Lock()) if pw is not None else nullcontext():
            if login in REFUSED:
                if not spec.get("key"):
                    raise Refused("password refused before, not sent again")
                pw = None  # the key may work by now
            try:
                c.connect(spec["host"], port=spec.get("port", 22), username=user, key_filename=spec.get("key"), password=pw,
                          timeout=6, banner_timeout=6, auth_timeout=6, look_for_keys=False, allow_agent=False)
            except paramiko.AuthenticationException as e:
                # only a clear no counts: a lost connection or a slow host raises this class too
                if pw is not None and (str(e) == "Authentication failed." or isinstance(e, paramiko.BadAuthenticationType)):
                    REFUSED.add(login)
                    print(f"ssh {spec['host']}: password refused. A router blocks you after a few tries, so it is not sent "
                          f"again until {spec['password_file']} changes or nettopo restarts.", flush=True)
                raise
        _, out, err = c.exec_command(command, timeout=15)
        return unlocked(out.read().decode("utf-8", "replace")), err.read().decode("utf-8", "replace")
    finally:
        c.close()


SSH_PINS = {"dir": None}  # where host keys are remembered (next to --state)


def ssh_pin(spec):
    name = re.sub(r"[^\w.-]", "_", f"{spec['host']}_{spec.get('port', 22)}")
    return SSH_PINS["dir"] and os.path.join(SSH_PINS["dir"], "known_hosts_" + name)


SSH_SLOTS = {}  # host -> semaphore


def ssh_run(spec, command, failed=""):
    """Run `command` on a host -> stdout, `failed` on failure (printed). spec: {"host","user","key","known_hosts","port"}.
    Uses paramiko when importable (container), else the ssh CLI (workstation).
    Two connections per host at most: ASUS routers refuse the fourth one that is still logging in."""
    with SSH_SLOTS.setdefault(spec.get("host"), threading.Semaphore(2)):
        try:
            try:
                import paramiko
            except ImportError:
                return ssh_cli(spec, command, ssh_pin(spec))
            return ssh_exec(spec, command, ssh_pin(spec))[0]
        except Refused:
            return failed  # ssh_exec said so when the password was refused
        except Exception as e:
            print("ssh", spec.get("host"), "failed:", type(e).__name__, e, flush=True)
            return failed


def ssh_cli(spec, command, pin=None):
    if spec.get("password_file"):
        raise RuntimeError("password_file needs paramiko (pip install paramiko)")
    args = ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=5", "-o", "IdentitiesOnly=yes"]
    if spec.get("key"):
        args += ["-i", spec["key"]]
    if spec.get("known_hosts"):
        args += ["-o", f"UserKnownHostsFile={spec['known_hosts']}"]
    else:
        args += ["-o", "StrictHostKeyChecking=accept-new"] + (["-o", f"UserKnownHostsFile={pin}"] if pin else [])
        if pin:
            os.makedirs(os.path.dirname(pin), exist_ok=True)
    user = open(spec["user_file"]).read().strip() if spec.get("user_file") else spec["user"]
    p = subprocess.run(args + ["-p", str(spec.get("port", 22)), "--", f"{user}@{spec['host']}", command],
                       capture_output=True, text=True, errors="replace", timeout=20)
    if p.returncode == 255:  # ssh itself failed, not the command
        raise RuntimeError(p.stderr.strip()[-300:])
    return unlocked(p.stdout)


IPV4 = r"([0-9]+[.]){3}[0-9]+"
NEIGH_CMD, STATION_CMD = "ip -4 neigh", "iw dev wlan0 station dump"  # neigh_sources and wifi_sources without a "command"


def own_commands(cfg):
    """what topology.json has run over SSH besides the built-in commands: a locked key has to know these too"""
    out = []
    for name, usual in (("router_sources", None), ("neigh_sources", NEIGH_CMD), ("wifi_sources", STATION_CMD)):
        out += [v.get("command", usual) for k, v in (cfg.get(name) or {}).items()
                if not k.startswith("_") and isinstance(v, dict) and "ssh" in v]
    return [c for c in dict.fromkeys(out) if c]  # a router's usual command is ASUS_CMD: already known


def key_line(public_key, custom=()):
    """The line for the router's Authorized Keys that lets nettopo's key run nettopo's commands and nothing else.
    The router takes the fingerprint of the command it is asked to run, addresses blanked, and runs it if it knows it.
    A change to one of these commands locks people out until they paste a new line: say so in CHANGELOG.md."""
    key = public_key.strip()
    if not re.fullmatch(r"(ssh|ecdsa)-\S+ [A-Za-z0-9+/=]+( [^\r\n]*)?", key):
        raise ValueError("that is not a public key: give the .pub file")
    commands = [ASUS_CMD, SSID_CMD, NET_CMD, SCAN_CMD, MODEL_CMD, conntrack_command("0.0.0.0"), *custom]
    known = "|".join(hashlib.sha256((re.sub(IPV4, "@", c) + "\n").encode()).hexdigest()[:32] + "*" for c in commands)
    # no double quote in here (it ends the option) and no > (the router's web page makes a new line of it)
    check = ("set -f;IFS=;c=$SSH_ORIGINAL_COMMAND;case $({ printf %s $c;echo;}|sed -r 's/" + IPV4 + "/@/g'|sha256sum) in "
             + known + ")exec sh -c $c;;esac;echo " + LOCKED + ";exit 1")
    return f'no-port-forwarding,no-agent-forwarding,no-X11-forwarding,no-pty,command="{check}" {key}'


def run_source(spec, default_cmd=None):
    if isinstance(spec, dict) and "ssh" in spec:
        return ssh_run(spec["ssh"], spec.get("command", default_cmd))
    return sh(spec, 15)


SSID_CMD = (r"""for v in $(ls /sys/class/net | grep -E '^(wl|eth)[0-9]+(\.[0-9]+)?$'); do """
            r"""s=$(wl -i $v ssid 2>/dev/null | sed -n 's/^Current SSID: "\(.*\)"$/\1/p'); [ -z "$s" ] && continue; """
            r"""b=$(wl -i $v band 2>/dev/null); for m in $(wl -i $v assoclist 2>/dev/null | awk '{print $2}'); do echo "$v|$b|$m|$s"; done; done""")


def parse_ssid(text, host):
    out = {}
    for line in text.splitlines():
        p = line.split("|", 3)
        if len(p) == 4 and re.fullmatch(MAC_RE, p[2]):
            out[p[2].lower()] = {"ssid": p[3], "vif": p[0], "radio": {"a": "5 GHz", "b": "2.4 GHz", "6g": "6 GHz"}.get(p[1].strip(), p[1].strip()), "host": host}
    return out


def mesh_uplink(mac, stations):
    """How an AiMesh node reaches the network -> (host it is connected to over Wi-Fi or None, "wifi"/"cable"/"unknown").
    stations: {host: {station mac: ...}} from SSID_CMD, main router first. A node's own radio connects with an address
    just above the node's main address. "cable" needs an answer from every other node: it could be on any of them."""
    base = int(mac.replace(":", ""), 16)
    for host, macs in stations.items():
        for m in macs:
            if 0 <= (int(m.replace(":", ""), 16) & ~(2 << 40)) - (base & ~(2 << 40)) < 16:
                return host, "wifi"
    return None, "cable" if stations and all(stations.values()) else "unknown"


NV_KEYS = ("productid lan_ipaddr lan_netmask dhcp_start dhcp_end lan_domain dhcp_dns1_x wan0_ipaddr wan0_netmask wan0_gateway "
           "wan0_proto wan0_dns wan0_ifname wgc1_desc wgc1_enable wgc1_addr wgc2_desc wgc2_enable vpndirector_rulelist "
           "sdn_rl vlan_rl subnet_rl apg1_ssid apg2_ssid apg3_ssid apg4_ssid apg5_ssid wl0_nband wl1_nband wl2_nband wl3_nband")
# ---- neighbouring Wi-Fi: acsd2's cached background scan (passive, no extra scan triggered)
SCAN_CMD = ("cat /proc/uptime; for v in wl0 wl1 wl2 wl3; do [ -d /sys/class/net/$v ] || continue; "
            "echo \"==IF $v $(wl -i $v chanspec 2>/dev/null)\"; acs_cli2 -i $v dump scanresults 2>/dev/null; done")


def decode_chanspec(cs):
    """Broadcom chanspec -> (band, center channel, width MHz)."""
    band = {0x0000: "2.4 GHz", 0x4000: "6 GHz", 0xC000: "5 GHz"}.get(cs & 0xC000, "?")
    width = {2: 20, 3: 40, 4: 80, 5: 160, 6: 320}.get((cs >> 11) & 7, 20)
    return band, cs & 0xFF, width


def ch_freq(band, ch):
    if band == "2.4 GHz":
        return 2484 if ch == 14 else 2407 + 5 * ch
    return (5950 if band == "6 GHz" else 5000) + 5 * ch


def parse_scan(text, own_ssids=()):
    lines = text.splitlines()
    try:
        uptime = float(lines[0].split()[0])
    except (IndexError, ValueError):
        uptime = None
    radios, nets, cur, radio = {}, [], None, None
    for ln in lines[1:]:
        ln = ln.strip()
        if ln.startswith("==IF"):
            m = re.search(r"==IF (\S+) (\S+).*\((0x[0-9a-fA-F]+)\)", ln)
            radio = m.group(1) if m else None
            if m:
                b, c, w = decode_chanspec(int(m.group(3), 16))
                radios[b] = {"iface": radio, "band": b, "channel": c, "width": w, "label": m.group(2)}
            continue
        if ln.startswith("SSID:"):
            cur = {"ssid": ln[5:].strip().strip('"'), "radio": radio}
            nets.append(cur)
        elif cur is not None and ln.startswith("BSSID:"):
            m = re.search(r"BSSID:\s*(\S+)\s+chanspec:\s*(0x[0-9a-fA-F]+)", ln)
            if m:
                cur["bssid"] = m.group(1).lower()
                cur["band"], cur["channel"], cur["width"] = decode_chanspec(int(m.group(2), 16))
        elif cur is not None and ln.startswith("RSSI:"):
            m = re.search(r"RSSI:\s*(-?\d+)\s*dBm\s+Type:\s*(\S+)", ln)
            if m:
                cur["rssi"], cur["phy"] = int(m.group(1)), m.group(2)
        elif cur is not None and ln.startswith("timestamp:") and uptime:
            try:
                cur["age"] = max(0, int(uptime - float(ln.split()[1])))
            except (IndexError, ValueError):
                pass
    own = set(own_ssids)
    seen, out = set(), []
    for n in nets:
        if "bssid" not in n or n["bssid"] in seen:
            continue
        seen.add(n["bssid"])
        n["hidden"] = not n["ssid"]
        n["own"] = n["ssid"] in own or bool(re.fullmatch(r"[0-9A-F]{24,}", n["ssid"]))
        r = radios.get(n["band"])
        n["overlap"], n["relation"], n["score"] = 0.0, "clear", 0.0
        if r and n.get("rssi") is not None:
            lo1, hi1 = ch_freq(r["band"], r["channel"]) - r["width"] / 2, ch_freq(r["band"], r["channel"]) + r["width"] / 2
            w2 = max(n["width"], 22 if n["band"] == "2.4 GHz" else 20)
            lo2, hi2 = ch_freq(n["band"], n["channel"]) - w2 / 2, ch_freq(n["band"], n["channel"]) + w2 / 2
            ov = max(0.0, min(hi1, hi2) - max(lo1, lo2))
            if ov > 0:
                n["overlap"] = round(ov / w2, 2)
                n["relation"] = "co-channel" if n["channel"] == r["channel"] or ov >= min(r["width"], w2) else "overlap"
                # partial overlap hurts more than clean co-channel sharing (CSMA backs off for the latter)
                w = 1.0 if n["relation"] == "co-channel" else 1.5
                n["score"] = round(n["overlap"] * w * (10 ** (n["rssi"] / 10)) * 1e9, 3) if not n["own"] else 0.0
        n["stale"] = n.get("age", 0) > 6 * 3600
        if n["stale"]:
            n["score"] = 0.0
        out.append(n)
    out.sort(key=lambda n: -n["score"])
    worst = {}
    for n in out:
        if n["score"] > 0 and n["band"] not in worst:
            worst[n["band"]] = n["bssid"]
    top = out[0]["bssid"] if out and out[0]["score"] > 0 else None
    return {"radios": radios, "networks": out, "worst_per_band": worst, "worst": top, "ts": time.time()}


# ---- upstream cable modem (Ziggo SmartWifi / Connect Box REST API) ----
def _http_json(url, method="GET", body=None, token=None, timeout=6):
    import urllib.request, urllib.error
    h = {"Content-Type": "application/json"}
    if token:
        h["Authorization"] = "Bearer " + token
    req = urllib.request.Request(url, data=json.dumps(body).encode() if body is not None else None, headers=h, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            raw = r.read()
            return r.status, (json.loads(raw) if raw else {})
    except urllib.error.HTTPError as e:
        try:
            return e.code, json.loads(e.read() or b"{}")
        except ValueError:
            return e.code, {}


def _modem_health(v, lo_ok, hi_ok, lo_warn, hi_warn):
    return "ok" if lo_ok <= v <= hi_ok else "warn" if lo_warn <= v <= hi_warn else "bad"


def modem_public(base):
    """Unauthenticated: DOCSIS state + channel levels. Safe to poll."""
    out = {"url": base, "ts": time.time()}
    try:
        st, d = _http_json(base + "/rest/v1/cablemodem/state_")
    except (OSError, ValueError) as e:  # switched off, unplugged, or something else at that address
        return dict(out, reachable=False, error=type(e).__name__)
    if st != 200:
        return dict(out, reachable=False, error=f"HTTP {st}")
    cm = d.get("cablemodem", {})
    out.update(reachable=True, status=cm.get("status"), docsis=cm.get("docsisVersion"), uptime=cm.get("upTime"))
    st, m = _http_json(base + "/rest/v1/system/modemmode")
    if st == 200:
        out["bridge_mode"] = bool((m.get("modemmode") or {}).get("enable"))
    ds = (_http_json(base + "/rest/v1/cablemodem/downstream")[1].get("downstream") or {}).get("channels") or []
    us = (_http_json(base + "/rest/v1/cablemodem/upstream")[1].get("upstream") or {}).get("channels") or []
    chans = []
    for c in ds:
        ofdm = c.get("channelType") == "ofdm"
        row = {"dir": "down", "id": c.get("channelId"), "type": c.get("channelType"), "mod": c.get("modulation"),
               "freq_mhz": round(c["frequency"] / 1e6, 1) if c.get("frequency") else None,
               "width_mhz": round(c["channelWidth"] / 1e6) if c.get("channelWidth") else None,
               "power": None if ofdm else c.get("power"), "snr": c.get("snr") or (c.get("rxMer") or None),
               "corrected": c.get("correctedErrors"), "uncorrected": c.get("uncorrectedErrors"), "locked": c.get("lockStatus")}
        hs = []
        if row["power"] is not None:
            hs.append(_modem_health(row["power"], -7, 15, -15, 20))
        if row["snr"]:
            hs.append("ok" if row["snr"] >= 35 else "warn" if row["snr"] >= 30 else "bad")
        if not row["locked"]:
            hs.append("bad")
        row["health"] = "bad" if "bad" in hs else "warn" if "warn" in hs else "ok"
        chans.append(row)
    for c in us:
        ofdma = c.get("channelType") == "ofdma"
        row = {"dir": "up", "id": c.get("channelId"), "type": c.get("channelType"), "mod": c.get("modulation"),
               "freq_mhz": round(c["frequency"] / 1e6, 1) if c.get("frequency") else None,
               "width_mhz": round(c["channelWidth"] / 1e6, 1) if c.get("channelWidth") else None,
               "power": None if ofdma or (c.get("power") or 0) >= 200 else c.get("power"),
               "t3": c.get("t3Timeout"), "t4": c.get("t4Timeout"), "locked": c.get("lockStatus")}
        hs = []
        if row["power"] is not None:
            hs.append(_modem_health(row["power"], 30, 51, 25, 54))
        if row.get("t4"):
            hs.append("bad")
        elif row.get("t3"):
            hs.append("warn")
        if not row["locked"]:
            hs.append("bad")
        row["health"] = "bad" if "bad" in hs else "warn" if "warn" in hs else "ok"
        chans.append(row)
    out["channels"] = chans
    dsp = [c["power"] for c in chans if c["dir"] == "down" and c["power"] is not None]
    usp = [c["power"] for c in chans if c["dir"] == "up" and c["power"] is not None]
    snr = [c["snr"] for c in chans if c["dir"] == "down" and c.get("snr")]
    out["summary"] = {"ds": sum(c["dir"] == "down" for c in chans), "us": sum(c["dir"] == "up" for c in chans),
                      "ds_power": [min(dsp), max(dsp)] if dsp else None, "us_power": [min(usp), max(usp)] if usp else None,
                      "snr_min": min(snr) if snr else None,
                      "uncorrected": sum(c.get("uncorrected") or 0 for c in chans if c["dir"] == "down"),
                      "t3": sum(c.get("t3") or 0 for c in chans if c["dir"] == "up"),
                      "health": "bad" if any(c["health"] == "bad" for c in chans) else "warn" if any(c["health"] == "warn" for c in chans) else "ok"}
    return out


def modem_private(base, password):
    """Authenticated extras (model/firmware, LAN hosts). The modem allows ONE session: log in, read, log out;
    skip quietly when someone else is logged in."""
    st, d = _http_json(base + "/rest/v1/user/login", "POST", {"password": password})
    if st != 201 and st != 200:
        return {"auth": "busy" if st == 503 else f"failed (HTTP {st})", "ts": time.time()}
    c = d.get("created") or {}
    tok, uid = c.get("token"), c.get("userId")
    out = {"auth": "ok", "ts": time.time()}
    try:
        st, info = _http_json(base + "/rest/v1/system/info", token=tok)
        if st == 200:
            out["info"] = info.get("systemInfo") or info
        st, h = _http_json(base + "/rest/v1/network/hosts?connectedOnly=true", token=tok)
        if st == 200:
            hosts = (h.get("hosts") or {}).get("hosts") if isinstance(h.get("hosts"), dict) else h.get("hosts")
            out["hosts"] = [{"mac": (x.get("macAddress") or "").lower(), "ip": (x.get("config") or {}).get("ipv4", {}).get("address") if isinstance(x.get("config"), dict) else x.get("ipAddress"),
                             "name": x.get("hostname") or (x.get("config") or {}).get("hostname") if isinstance(x, dict) else None,
                             "iface": (x.get("config") or {}).get("connected", {}).get("interface") if isinstance(x.get("config"), dict) else x.get("interface"),
                             "raw_keys": sorted(x)[:12]} for x in (hosts or []) if isinstance(x, dict)]
    finally:
        if tok and uid is not None:
            _http_json(f"{base}/rest/v1/user/{uid}/token/{tok}", "DELETE", token=tok)
    return out


NET_CMD = ("echo ===ADDR; ip -4 -o addr; echo ===BR; brctl show; echo ===ROUTE; ip route; echo ===RULE; ip rule; "
           "echo ===WL; for i in 0 1 2 3; do for j in '' .1 .2 .3 .4; do v=wl$i$j; s=$(nvram get ${v}_ssid); [ -z \"$s\" ] && continue; "
           "echo \"$v|$(nvram get ${v}_bss_enabled)|$(nvram get ${v}_ap_isolate)|$(nvram get ${v}_lanaccess)|$(nvram get ${v}_closed)|$s\"; done; done; "
           "echo ===NV; for k in " + NV_KEYS + "; do echo \"$k=$(nvram get $k)\"; done; "
           "echo ===WG; wg show all latest-handshakes 2>/dev/null; wg show all endpoints 2>/dev/null")


def parse_networks(text):
    sec, cur = {}, None
    for line in text.splitlines():
        m = re.match(r"^===(\w+)$", line.strip())
        if m:
            cur = sec.setdefault(m.group(1), []); continue
        if cur is not None and line.strip():
            cur.append(line.rstrip())
    nv = dict(l.split("=", 1) for l in sec.get("NV", []) if "=" in l)
    addrs = {}
    for l in sec.get("ADDR", []):
        p = l.split()
        if len(p) >= 4 and p[2] == "inet" and p[1] != "lo":
            addrs.setdefault(p[1], []).append(p[3])
    bridges, br = {}, None
    for l in sec.get("BR", [])[1:]:
        p = l.split()
        if not l.startswith(("\t", " ")) and p:
            br = p[0]; bridges[br] = p[3:4]
        elif br and p:
            bridges[br].append(p[0])
    band = {i: {"1": "5 GHz", "2": "2.4 GHz", "4": "6 GHz"}.get(nv.get(f"wl{i}_nband", ""), "") for i in "0123"}
    wl = {}
    for l in sec.get("WL", []):
        p = l.split("|", 5)
        if len(p) == 6:
            wl[p[0]] = {"enabled": p[1] == "1", "isolate": p[2] == "1", "lanaccess": p[3], "hidden": p[4] == "1",
                        "ssid": p[5], "band": band.get(p[0][2], "")}
    sdn = []
    for item in (nv.get("sdn_rl") or "").split("<"):
        f = item.split(">")
        if len(f) > 6 and f[0].isdigit():
            sdn.append({"idx": f[0], "name": f[1], "enabled": f[2] == "1", "vlan_idx": f[3], "subnet_idx": f[4],
                        "apg": f[5], "ssid": nv.get(f"apg{f[5]}_ssid", "") if f[5] != "0" else ""})
    def kv_list(raw):
        return [x.split(">") for x in (raw or "").split("<") if x.strip(">")]
    vpn_rules = [{"enabled": r[0] == "1", "name": r[1], "src": r[2], "dst": r[3], "iface": r[4]}
                 for r in kv_list(nv.get("vpndirector_rulelist")) if len(r) >= 5]
    tunnels = []
    for unit in "12":
        ifn = f"wgc{unit}"
        if nv.get(f"wgc{unit}_desc") or ifn in addrs:
            tunnels.append({"iface": ifn, "desc": nv.get(f"wgc{unit}_desc"), "enabled": nv.get(f"wgc{unit}_enable") == "1",
                            "addr": ", ".join(addrs.get(ifn, [])) or nv.get(f"wgc{unit}_addr"), "kind": "WireGuard client"})
    hs = {}
    for l in sec.get("WG", []):
        p = l.split()
        if len(p) == 3 and p[2].isdigit():
            hs[p[0]] = int(p[2])
        elif len(p) == 3:
            hs.setdefault(p[0] + "_ep", p[2])
    for t in tunnels:
        if t["iface"] in hs:
            t["handshake_age"] = int(time.time()) - hs[t["iface"]] if hs[t["iface"]] else None
        t["endpoint"] = hs.get(t["iface"] + "_ep")
    lans = []
    for brn, members in bridges.items():
        cidr = (addrs.get(brn) or [None])[0]
        net = str(ipaddress.ip_interface(cidr).network) if cidr else None
        mem = []
        for m in members:
            if m in wl:
                mem.append(dict(wl[m], iface=m, kind="wifi"))
            elif m.startswith("vlan"):
                mem.append({"iface": m, "kind": "vlan", "vlan": m[4:],
                            "note": "AiMesh backhaul / management VLAN" if m == "vlan4094" else ""})
            else:
                mem.append({"iface": m, "kind": "wired"})
        lans.append({"bridge": brn, "cidr": cidr, "subnet": net, "gateway": cidr.split("/")[0] if cidr else None,
                     "dhcp": f'{nv.get("dhcp_start", "")} – {nv.get("dhcp_end", "")}' if brn == "br0" else None,
                     "domain": nv.get("lan_domain") if brn == "br0" else None, "members": mem})
    wan_if = nv.get("wan0_ifname") or "eth0"
    return {"model": nv.get("productid"), "lans": lans, "sdn": sdn, "vpn_rules": vpn_rules, "tunnels": tunnels,
            "wan": {"iface": wan_if, "cidr": (addrs.get(wan_if) or [None])[0] or nv.get("wan0_ipaddr"),
                    "gateway": nv.get("wan0_gateway"), "proto": nv.get("wan0_proto"), "dns": nv.get("wan0_dns")},
            "routes": sec.get("ROUTE", []), "rules": sec.get("RULE", []),
            "vlans": [x for x in (nv.get("vlan_rl") or "").split("<") if x],
            "subnets": [x for x in (nv.get("subnet_rl") or "").split("<") if x]}


def parse_asus(text):
    """Parse ASUS (stock or Merlin) dump produced by ASUS_CMD -> {mesh:[], clients:{mac:{}}}"""
    parts = re.split(r"^===(\w+)===\s*$", text, flags=re.M)
    sec = {"CLIENTS": parts[0]}
    for i in range(1, len(parts) - 1, 2):
        sec[parts[i]] = parts[i + 1]
    res = {"mesh": [], "clients": {}, "leases": {}}  # leases: address -> MAC the DHCP server gave it to
    for m in re.finditer(rf"<([^<>]+)>(\d+\.\d+\.\d+\.\d+)>({MAC_RE})", sec.get("MESH", "")):
        res["mesh"].append({"model": m.group(1), "ip": m.group(2), "mac": m.group(3).lower()})
    selfp = sec.get("SELF", "").split()
    if len(selfp) > 1:  # main router first
        res["mesh"].sort(key=lambda m: m["ip"] != selfp[1])
    if selfp and not res["mesh"]:
        res["mesh"].append({"model": selfp[0], "ip": selfp[1] if len(selfp) > 1 else None, "mac": None})
    try:
        cl = json.loads(sec["CLIENTS"].strip() or "{}")
    except ValueError:
        cl = {}
    for node_mac, bands in cl.items():
        for band, clients in (bands or {}).items():
            if not isinstance(clients, dict):
                continue
            for mac, info in clients.items():
                c = res["clients"].setdefault(mac.lower(), {})
                c["mesh_mac"] = node_mac.lower()
                c["ip"] = ipv4((info or {}).get("ip")) or c.get("ip")
                if band.lower().startswith("wired"):
                    c["link"] = "wired"
                else:
                    bm = re.match(r"(\d)G_?(\d)?", band)
                    c["link"] = "wireless"
                    c["band"] = ({"2": "2.4", "5": "5", "6": "6"}.get(bm.group(1), bm.group(1)) + " GHz"
                                 + (f" #{bm.group(2)}" if bm and bm.group(2) and bm.group(2) != "1" else "")) if bm else band
                    rssi = (info or {}).get("rssi")
                    if rssi not in (None, "", "0"):
                        c["rssi"] = int(rssi)
    try:
        nmp = json.loads(sec.get("NMP", "").strip() or "{}")
    except ValueError:
        nmp = {}
    for mac, info in nmp.items():
        if not isinstance(info, dict):
            continue
        c = res["clients"].setdefault(mac.lower(), {})
        for k_src, k_dst in (("name", "hostname"), ("nickName", "hostname"), ("vendor", "vendor"),
                             ("ip", "ip"), ("os_type", "os_hint"), ("type", "type_hint")):
            if info.get(k_src) not in (None, "", 0, "0") and (k_src != "ip" or ipv4(info["ip"])):
                c[k_dst] = info[k_src]
    for line in sec.get("LEASES", "").splitlines():
        p = line.split()
        if len(p) >= 4 and re.fullmatch(MAC_RE, p[1]) and ipv4(p[2]):
            res["leases"][p[2]] = p[1].lower()
            c = res["clients"].setdefault(p[1].lower(), {"lease_only": True})
            c.setdefault("ip", p[2])
            if p[3] != "*":
                c.setdefault("hostname", p[3])
    return res


# ---------------------------------------------------------------- OS guessing
OS_RULES = [
    ("router", r"^rt-|\brt-[a-z]{2}\d|asus|zenwifi|\bgt-|openwrt|unifi|tp-?link|fritz"),
    ("windows", r"desktop-|laptop-|\bwin|windows|msft|microsoft|surface|xbox"),
    ("ios", r"iphone|ipad|ipod|apple-?watch"),
    ("macos", r"macbook|imac|mac-?mini|mac-?studio|\bmac\b|apple"),
    ("android", r"android|galaxy|\bsm-|pixel|oneplus|xiaomi|redmi|huawei|oppo|\bs2\d|\ba\d{2}\b|shield|chromecast|tizen|samsung"),
    ("linux", r"ubuntu|debian|fedora|\barch\b|raspberry|\bpi\b|-pi|linux|nas|qnap|synology|k3s|proxmox|server"),
]
PORT_FP = [(62078, "ios"), (3389, "windows"), (135, "windows"), (548, "macos"),
           (5555, "android"), (22, "linux")]


def os_from_text(*texts):
    t = " ".join(str(x) for x in texts if x).lower()
    for os_name, rx in OS_RULES:
        if re.search(rx, t):
            return os_name
    return None


# the mark drawn for a device (static/brands.js). First match wins, so the narrow ones come first.
BRAND_RULES = [
    ("playstation", r"playstation|\bps[345]\b|sony interactive"),
    ("sonos", r"sonos"),
    ("sony", r"\bsony|bravia"),
    ("samsung", r"samsung(?! electro.?mech)|galaxy|\bsm-[a-z]\d|tizen"),  # not the Wi-Fi modules others buy
    ("lg", r"\blg\b(?! ?innotek)|lgwebos|\bwebos"),
    ("googlecast", r"chromecast|google.?cast"),
    ("googlehome", r"google.?(home|nest)|\bnest.?(mini|hub|audio)"),
    ("google", r"google|\bpixel(book|\d)?\b|\bnest.?(labs|thermostat|cam|protect|doorbell)"),
    ("philipshue", r"philips.?hue|\bhue\b|signify|philips lighting"),
    ("raspberrypi", r"raspberry|\brpi\d?\b"),
    ("homeassistant", r"home.?assistant|\bhassio\b"),
    ("shelly", r"shelly|allterco"),
    ("tasmota", r"tasmota"),
    ("espressif", r"espressif|\besp(32|8266)|\besp[- ][0-9a-f]{4}"),
    ("synology", r"synology|diskstation"),
    ("qnap", r"qnap"),
    ("nvidia", r"nvidia|\bshield\b"),
    ("steamdeck", r"steam.?deck"),
    ("meta", r"oculus|meta.?quest|meta platforms"),
    ("roku", r"\broku"),
    ("bose", r"\bbose\b"),
    ("denon", r"denon|\bheos\b|d&m holdings"),
    ("yamaha", r"yamaha"),
    ("jbl", r"\bjbl\b"),
    ("panasonic", r"panasonic|\bviera\b"),
    ("sharp", r"\bsharp\b"),
    ("toshiba", r"toshiba"),
    ("ikea", r"\bikea\b|tradfri|dirigera"),
    ("tado", r"\btado\b"),
    ("ring", r"\bring llc\b|\bring.?(doorbell|chime|cam)"),
    ("irobot", r"irobot|roomba"),
    ("tesla", r"\btesla\b"),
    ("xiaomi", r"xiaomi|redmi"),
    ("huawei", r"huawei"),
    ("oneplus", r"oneplus"),
    ("oppo", r"\boppo\b"),
    ("motorola", r"motorola|\bmoto.?[eg]\d"),
    ("nokia", r"nokia"),
    ("hp", r"\bhp\b|hewlett|\bhp[0-9a-f]{6}\b"),
    ("epson", r"epson"),
    ("dell", r"\bdell\b"),
    ("lenovo", r"lenovo|thinkpad"),
    ("tplink", r"tp-?link|\btapo\b|\bkasa\b"),
    ("ubiquiti", r"ubiquiti|unifi"),
    ("netgear", r"netgear"),
]


def brand_from_text(*texts):
    t = " ".join(str(x) for x in texts if x).lower().replace("_", " ")  # _ would hide the end of a word
    for brand, rx in BRAND_RULES:
        if re.search(rx, t):
            return brand
    return None


def port_fingerprint(ip):
    open_ports = []
    for port in [p for p, _ in PORT_FP] + [8009]:
        try:
            with socket.create_connection((ip, port), timeout=0.6):
                open_ports.append(port)
        except OSError:
            pass
    for port, os_name in PORT_FP:
        if port in open_ports:
            return {"os": os_name, "open_ports": open_ports}
    return {"os": None, "open_ports": open_ports, "cast": 8009 in open_ports}


PING = shutil.which("ping")


def probe(ip, timeout=1.0):
    if PING:
        r = sh([PING, "-c1", "-W1", ip], timeout + 1)
        m = re.search(r"ttl=(\d+).*time[=<]([\d.]+)", r)
        if m:
            return {"latency_ms": float(m.group(2)), "ttl": int(m.group(1))}
    for port in (80, 443, 22, 53, 445, 62078):
        t0 = time.monotonic()
        try:
            with socket.create_connection((ip, port), timeout=timeout / 2):
                return {"latency_ms": round((time.monotonic() - t0) * 1000, 2)}
        except ConnectionRefusedError:
            return {"latency_ms": round((time.monotonic() - t0) * 1000, 2)}
        except OSError:
            continue
    return {"latency_ms": None}


def rdns(ip):
    try:
        return socket.gethostbyaddr(ip)[0]
    except OSError:
        return None


def quality(dbm):
    return max(0, min(100, round((dbm + 90) * 100 / 60)))


def cert_check(host):
    """TLS handshake with verification -> {ok, days_left, issuer, not_after} or {ok: False, error}."""
    try:
        ctx = ssl.create_default_context()
        # IPv4 only: a local DNS server may answer "no such name" for IPv6, and musl (alpine) then fails the whole lookup
        ip = socket.getaddrinfo(host, 443, socket.AF_INET, socket.SOCK_STREAM)[0][4][0]
        with socket.create_connection((ip, 443), timeout=5) as sock:
            with ctx.wrap_socket(sock, server_hostname=host) as ss:
                c = ss.getpeercert()
        exp = ssl.cert_time_to_seconds(c["notAfter"])
        issuer = dict(x[0] for x in c.get("issuer", []))
        return {"ok": True, "days_left": int((exp - time.time()) // 86400), "not_after": c["notAfter"],
                "issuer": issuer.get("organizationName", "") + " " + issuer.get("commonName", "")}
    except ssl.SSLCertVerificationError as e:
        return {"ok": False, "error": e.verify_message or str(e)}
    except (OSError, ValueError) as e:
        return {"ok": False, "error": type(e).__name__ + ": " + str(e)[:120]}


# ---------------------------------------------------------------- kubernetes
def parse_pod_metrics(text):
    """kube-state-metrics' answer -> pods as kube_snapshot shows them. It holds no environment, so no passwords."""
    pods = {}
    for line in text.splitlines():
        m = re.match(r"kube_pod_(info|status_phase|container_status_ready|container_status_restarts_total)\{(.*)\} (\S+)", line)
        if not m:
            continue
        what, value = m.group(1), float(m.group(3))
        label = dict(re.findall(r'(\w+)="((?:[^"\\]|\\.)*)"', m.group(2)))
        p = pods.setdefault((label["namespace"], label["pod"]), {
            "namespace": label["namespace"], "name": label["pod"], "phase": None, "ip": None, "node": None,
            "ready": 0, "containers": 0, "restarts": 0})
        if what == "info":
            p["ip"], p["node"] = label.get("pod_ip") or None, label.get("node") or None
        elif what == "status_phase":
            if value:
                p["phase"] = label.get("phase")
        elif what == "container_status_ready":
            p["containers"] += 1
            p["ready"] += int(value)
        else:
            p["restarts"] += int(value)
    return list(pods.values())


def kube_snapshot(cfg):
    kc = cfg.get("kubectl", "kubectl")
    sa = "/var/run/secrets/kubernetes.io/serviceaccount"
    in_cluster = cfg.get("in_cluster", os.path.exists(sa + "/token") and not shutil.which(kc))
    API = {"nodes": "/api/v1/nodes", "pods -A": "/api/v1/pods", "namespaces": "/api/v1/namespaces",
           "ingress -A": "/apis/networking.k8s.io/v1/ingresses",
           "ingressroutes.traefik.io -A": "/apis/traefik.io/v1alpha1/ingressroutes"}
    def get(kind):
        try:
            if in_cluster:
                import urllib.request
                host = os.environ["KUBERNETES_SERVICE_HOST"]; port = os.environ.get("KUBERNETES_SERVICE_PORT", "443")
                req = urllib.request.Request(f"https://{host}:{port}{API[kind]}",
                                             headers={"Authorization": "Bearer " + open(sa + "/token").read().strip()})
                ctx = ssl.create_default_context(cafile=sa + "/ca.crt")
                with urllib.request.urlopen(req, context=ctx, timeout=20) as r:
                    return json.load(r).get("items", [])
            return json.loads(sh(f"{kc} get {kind} -o json", 20) or "{}").get("items", [])
        except Exception as e:
            if getattr(e, "code", None) == 404:
                return []  # this cluster has no such resource (no Traefik)
            print("kube get", kind, "failed:", type(e).__name__, e)
            return []
    def api_pods():
        out = []
        for p in get("pods -A"):
            st = p.get("status", {})
            cs = st.get("containerStatuses", []) or []
            out.append({"namespace": p["metadata"]["namespace"], "name": p["metadata"]["name"], "phase": st.get("phase"),
                        "ip": st.get("podIP"), "node": p["spec"].get("nodeName"), "containers": len(cs),
                        "ready": sum(1 for c in cs if c.get("ready")), "restarts": sum(c.get("restartCount", 0) for c in cs)})
        return out
    def metric_pods(url):
        try:
            import urllib.request
            with urllib.request.urlopen(url, timeout=20) as r:  # without the token: this is not the API
                found = parse_pod_metrics(r.read().decode("utf-8", "replace"))
            if not found:
                print("pod_metrics: no kube_pod_ metrics at", url)
            return found
        except Exception as e:
            print("pod_metrics failed:", type(e).__name__, e)
            return []
    nodes, ings = get("nodes"), get("ingress -A")
    pods = metric_pods(cfg["pod_metrics"]) if cfg.get("pod_metrics") else api_pods()
    nss, irs = get("namespaces"), get("ingressroutes.traefik.io -A")
    if not nodes:
        return None
    out = {"nodes": [], "namespaces": {}, "ingresses": []}
    for n in nss:
        out["namespaces"].setdefault(n["metadata"]["name"], {"pods": [], "hosts": [], "nodes": set(),
                                                             "phase": n.get("status", {}).get("phase")})
    for n in nodes:
        st = n.get("status", {})
        info = st.get("nodeInfo", {})
        ready = any(c["type"] == "Ready" and c["status"] == "True" for c in st.get("conditions", []))
        ip = next((a["address"] for a in st.get("addresses", []) if a["type"] == "InternalIP"), None)
        out["nodes"].append({"name": n["metadata"]["name"], "ip": ip, "ready": ready, "pod_cidr": n.get("spec", {}).get("podCIDR"),
                             "os_image": info.get("osImage"), "kubelet": info.get("kubeletVersion"),
                             "kernel": info.get("kernelVersion"), "runtime": info.get("containerRuntimeVersion"),
                             "cpu": st.get("capacity", {}).get("cpu"), "memory": st.get("capacity", {}).get("memory"),
                             "roles": [k.split("/")[-1] for k in n["metadata"].get("labels", {})
                                       if k.startswith("node-role.kubernetes.io/")]})
    for p in pods:
        d = out["namespaces"].setdefault(p["namespace"], {"pods": [], "hosts": [], "nodes": set()})
        d["pods"].append({"name": p["name"], "phase": p["phase"], "ip": p["ip"],
                          "ready": f'{p["ready"]}/{p["containers"]}', "restarts": p["restarts"], "node": p["node"]})
        if p["node"]:
            d["nodes"].add(p["node"])
    for i in ings:
        ns = i["metadata"]["namespace"]
        d = out["namespaces"].setdefault(ns, {"pods": [], "hosts": [], "nodes": set()})
        spec = i.get("spec", {})
        tls_hosts = {h for t in spec.get("tls", []) or [] for h in t.get("hosts", []) or []}
        secrets = {h: t.get("secretName") for t in spec.get("tls", []) or [] for h in t.get("hosts", []) or []}
        ann = i["metadata"].get("annotations", {}) or {}
        for r in spec.get("rules", []):
            if r.get("host"):
                d["hosts"].append(r["host"])
                svcs = sorted({f'{p["backend"]["service"]["name"]}:{p["backend"]["service"].get("port", {}).get("number") or p["backend"]["service"].get("port", {}).get("name")}'
                               for p in (r.get("http") or {}).get("paths", []) if p.get("backend", {}).get("service")})
                out["ingresses"].append({"host": r["host"], "namespace": ns, "name": i["metadata"]["name"],
                                         "kind": "Ingress", "tls": r["host"] in tls_hosts,
                                         "secret": secrets.get(r["host"]), "services": svcs,
                                         "issuer": ann.get("cert-manager.io/cluster-issuer"),
                                         "middlewares": ann.get("traefik.ingress.kubernetes.io/router.middlewares")})
    for i in irs:
        ns = i["metadata"]["namespace"]
        d = out["namespaces"].setdefault(ns, {"pods": [], "hosts": [], "nodes": set()})
        spec = i.get("spec", {})
        for route in spec.get("routes", []):
            for host in re.findall(r"Host\(([^)]*)\)", route.get("match", "")):
                for h in re.findall(r"`([^`]+)`", host):
                    d["hosts"].append(h)
                    out["ingresses"].append({"host": h, "namespace": ns, "name": i["metadata"]["name"],
                                             "kind": "IngressRoute", "tls": isinstance(spec.get("tls"), dict),
                                             "secret": (spec.get("tls") or {}).get("secretName"),
                                             "services": [f'{x.get("name")}:{x.get("port")}' for x in route.get("services", [])],
                                             "entrypoints": spec.get("entryPoints"),
                                             "middlewares": ",".join(m.get("name", "") for m in route.get("middlewares") or [])})
    for d in out["namespaces"].values():
        d["nodes"] = sorted(d["nodes"])
    return out


# ---------------------------------------------------------------- made-up router answers for --demo
# Written the way NET_CMD and SCAN_CMD print them, so the Networks and Wi-Fi tabs read them like real ones.
DEMO_NET = """===ADDR
8: eth0    inet 192.0.2.57/24 scope global eth0
12: br0    inet 192.168.50.1/24 scope global br0
13: br52    inet 192.168.52.1/24 scope global br52
20: wgc1    inet 10.6.0.2/32 scope global wgc1
===BR
bridge name bridge id STP enabled interfaces
br0 8000.020000000001 no eth1
\teth2
\twl0
\twl1
\twl2
br52 8000.020000000001 no eth1.52
\twl0.1
===ROUTE
default via 192.0.2.1 dev eth0
192.0.2.0/24 dev eth0 proto kernel scope link src 192.0.2.57
192.168.50.0/24 dev br0 proto kernel scope link src 192.168.50.1
192.168.52.0/24 dev br52 proto kernel scope link src 192.168.52.1
===RULE
0: from all lookup local
10010: from 192.168.50.21 lookup wgc1
32766: from all lookup main
===WL
wl0|1|0|on|0|Demo Home
wl1|1|0|on|0|Demo Home
wl2|1|0|on|0|Demo Home
wl0.1|1|1|off|0|Demo IoT
===NV
productid=RT-AX88U
dhcp_start=192.168.50.100
dhcp_end=192.168.50.250
lan_domain=home.example.org
wan0_ifname=eth0
wan0_gateway=192.0.2.1
wan0_proto=dhcp
wan0_dns=192.0.2.1
wgc1_desc=Demo VPN
wgc1_enable=1
vpndirector_rulelist=<1>Laptop over VPN>192.168.50.21>>WGC1
sdn_rl=<1>IoT>1>1>1>1>0
vlan_rl=<1>52
subnet_rl=<1>br52>192.168.52.1
apg1_ssid=Demo IoT
wl0_nband=2
wl1_nband=1
wl2_nband=4
===WG
"""
DEMO_SCAN = """86400.00 80000.00
==IF wl0 6 (0x1006)
SSID: "Demo Home"
BSSID: 02:00:00:00:00:10 chanspec: 0x1006
RSSI: -38 dBm Type: 11ax
timestamp: 86390
SSID: "Neighbour One"
BSSID: 02:00:00:00:00:11 chanspec: 0x1006
RSSI: -55 dBm Type: 11n
timestamp: 86380
SSID: "Neighbour Two"
BSSID: 02:00:00:00:00:12 chanspec: 0x1004
RSSI: -68 dBm Type: 11n
timestamp: 86370
SSID: "Cafe Guest"
BSSID: 02:00:00:00:00:13 chanspec: 0x100b
RSSI: -77 dBm Type: 11n
timestamp: 86300
SSID: ""
BSSID: 02:00:00:00:00:14 chanspec: 0x1001
RSSI: -83 dBm Type: 11g
timestamp: 86200
==IF wl1 36/80 (0xe02a)
SSID: "Demo Home"
BSSID: 02:00:00:00:00:20 chanspec: 0xe02a
RSSI: -46 dBm Type: 11ax
timestamp: 86390
SSID: "Neighbour Three"
BSSID: 02:00:00:00:00:21 chanspec: 0xe02a
RSSI: -67 dBm Type: 11ac
timestamp: 86360
SSID: "Office 5G"
BSSID: 02:00:00:00:00:22 chanspec: 0xe06a
RSSI: -74 dBm Type: 11ac
timestamp: 86340
SSID: "Neighbour Four"
BSSID: 02:00:00:00:00:23 chanspec: 0xe09b
RSSI: -81 dBm Type: 11ac
timestamp: 86100
==IF wl2 6g33/80 (0x6027)
SSID: "Demo Home"
BSSID: 02:00:00:00:00:30 chanspec: 0x6027
RSSI: -52 dBm Type: 11be
timestamp: 86390
SSID: "Neighbour Five"
BSSID: 02:00:00:00:00:31 chanspec: 0x6027
RSSI: -79 dBm Type: 11ax
timestamp: 86320
"""


# ---------------------------------------------------------------- graph build
class Collector:
    def __init__(self, args):
        self.args = args
        self.pool = ThreadPoolExecutor(48)
        self.cache = Cache(self.pool)
        self.t0 = time.time()
        self.networks, self.ssid_counts, self.k8s_net, self.wifi_scan = None, {}, None, None
        self.backhaul = {}  # mesh node mac -> (host it is on, "wifi"/"cable"/"unknown")
        self.known_path = args.state
        SSH_PINS["dir"] = os.path.dirname(os.path.abspath(args.state))
        try:
            self.known = json.load(open(self.known_path))
            self.seeding = False
        except (OSError, ValueError):
            self.known, self.seeding = {}, True  # first run: everything seen in the first 2 min is "old"
        self.known_dirty, self.known_saved = False, 0

    def load_cfg(self):
        try:
            with open(self.args.config) as f:
                return json.load(f)
        except (OSError, ValueError) as e:
            print("config error:", e)
            return {"nodes": [], "links": []}

    def build(self):
        cfg, now = self.load_cfg(), time.time()
        DETAIL["cfg"] = cfg
        nodes = {}
        for n in cfg.get("nodes", []):
            nodes[n["id"]] = dict(n, status="unknown", source="config", zone=n.get("zone", "lan"))
        links = {(l["source"], l["target"]): dict(l, kind=l.get("kind", "wired")) for l in cfg.get("links", [])}
        by_mac = {n["mac"].lower(): n for n in nodes.values() if n.get("mac")}
        by_ip = {n["ip"]: n for n in nodes.values() if n.get("ip")}
        default_parent = cfg.get("default_parent") or next(
            (n["id"] for n in nodes.values() if n.get("type") == "router"), None)
        nets = [ipaddress.ip_network(c) for c in cfg.get("lan_cidrs", [])]

        def in_lan(ip):
            try:
                return not nets or any(ipaddress.ip_address(ip) in n for n in nets)
            except ValueError:
                return False

        def upsert(mac, ip=None, **kw):
            mac = mac.lower() if mac else None
            n = (by_mac.get(mac) if mac else None) or (by_ip.get(ip) if ip else None)
            if not n:
                nid = "mac-" + mac.replace(":", "") if mac else "ip-" + ip
                n = nodes[nid] = {"id": nid, "label": kw.pop("label", None) or ip or mac, "type": kw.pop("type", "device"),
                                  "status": "unknown", "source": kw.get("source", "?"), "zone": "lan"}
            if mac:
                n.setdefault("mac", mac); by_mac[mac] = n
            if ip:
                n.setdefault("ip", ip); by_ip[ip] = n
            for k, v in kw.items():
                if v is not None and (k not in n or k in ("rssi", "band", "link", "parent", "state")):
                    n[k] = v
            return n

        # ---- ASUS / AiMesh routers: every client of every mesh node
        backhaul = []  # mesh nodes: (main router id, node id, mac, ip)
        lan_ip = {}  # SSH host of a router -> its LAN address (the settings may give a name)
        routers = []  # (source, what it said)
        for rname, cmd in (cfg.get("router_sources") or {}).items():
            if rname.startswith("_"):
                continue
            data = self.cache.get(("router", rname), router_ttl(),
                                  lambda c=cmd: answered(run_source(c, ASUS_CMD) or None, parse_asus))
            if data:
                routers.append((cmd, data))
        # whose each address is now: who the DHCP server gave it to, or else who is connected with it
        owner = {ip: mac for _, d in routers for ip, mac in d["leases"].items()}
        owner.update({c["ip"]: mac for _, d in routers for mac, c in d["clients"].items() if c.get("mesh_mac") and c.get("ip")})
        for cmd, data in routers:
            if isinstance(cmd, dict) and "ssh" in cmd and data["mesh"]:
                lan_ip[cmd["ssh"].get("host")] = data["mesh"][0]["ip"]
            mesh_ids = {}
            for i, m in enumerate(data["mesh"]):
                existing = by_ip.get(m["ip"]) or (by_mac.get(m["mac"]) if m["mac"] else None)
                if existing:
                    n = existing
                    if n.get("label") in (m["ip"], m["mac"], None) or n.get("source", "").startswith("neigh"):
                        n["label"] = m["model"] + ("" if i == 0 else " (mesh)")
                    n["type"] = "router" if i == 0 else "ap"
                else:
                    n = upsert(m["mac"], m["ip"], source="aimesh", type="router" if i == 0 else "ap",
                               label=m["model"] + ("" if i == 0 else " (mesh)"))
                n["model"] = m["model"]; n["status"] = "up"; n["os"] = n.get("os") or "router"
                if m["mac"]:
                    mesh_ids[m["mac"]] = n["id"]
                if i == 0:
                    root = n["id"]
                elif not any(n["id"] == k[1] for k in links):
                    if m["mac"]:
                        backhaul.append((root, n["id"], m["mac"], m["ip"]))
                    links[(root, n["id"])] = {"source": root, "target": n["id"], "kind": "wired",
                                              "label": "AiMesh backhaul", "backhaul": "unknown"}
            root_id = next(iter(mesh_ids.values()), default_parent)
            for mac, c in data["clients"].items():
                if mac in mesh_ids:
                    continue
                if not c.get("mesh_mac"):  # only remembered (leases / name cache), not associated now
                    ip = c.get("ip")
                    if not ip:
                        continue
                    if owner.get(ip, mac) != mac or ((by_ip.get(ip) or {}).get("mac") or mac).lower() != mac:
                        if mac not in by_mac:
                            continue  # another device has that address now: it must not get this one's name
                        ip = None
                    n = upsert(mac, ip, source="router-history", hostname=c.get("hostname"),
                               vendor=c.get("vendor"), os_hint=c.get("os_hint"))
                    n.setdefault("parent", root_id); n.setdefault("link", "seen"); n["router_known"] = True
                    continue
                parent = mesh_ids.get(c.get("mesh_mac"), root_id)
                n = upsert(mac, c.get("ip"), source="router", hostname=c.get("hostname"), vendor=c.get("vendor"),
                           parent=parent, link=c.get("link", "wired"), band=c.get("band"), rssi=c.get("rssi"),
                           os_hint=c.get("os_hint"))
                n["status"] = "up"; n["router_seen"] = True

        # ---- SSID per client (every AiMesh node: `wl assoclist` per virtual interface)
        ssid, stations = {}, {}
        for src in cfg.get("ssid_sources") or []:
            host = lan_ip.get(src["host"]) or src["host"]
            stations[host] = self.cache.get(("ssid", src["host"]), 30,
                                            lambda sp=src: answered(ssh_run(sp, SSID_CMD, None), parse_ssid, sp["host"])) or {}
            ssid.update(stations[host])
        mesh_by_ip = {n.get("ip"): n for n in nodes.values() if n.get("type") in ("router", "ap")}
        for root, nid, mac, ip in backhaul:  # cable or Wi-Fi, and to which node
            others = {h: stations.get(h) for h in [nodes[root].get("ip")] + [b[3] for b in backhaul] if h != ip}
            if others.get(nodes[root].get("ip")):  # else the main router did not answer: keep what we knew
                self.backhaul[mac] = mesh_uplink(mac, {h: v or {} for h, v in others.items()})
            host, how = self.backhaul.get(mac, (None, "unknown"))
            up = mesh_by_ip.get(host, {}).get("id", root)
            links.pop((root, nid))
            links[(up, nid)] = {"source": up, "target": nid, "kind": "wireless" if how == "wifi" else "wired",
                                "label": "AiMesh backhaul", "backhaul": how}
        for mac, w in ssid.items():
            n = by_mac.get(mac)
            if n:
                n["ssid"], n["wifi_if"] = w["ssid"], w["vif"]
                n["ssid_node"] = (mesh_by_ip.get(lan_ip.get(w["host"]) or w["host"]) or {}).get("label", w["host"])
        self.ssid_counts = {}
        for w in ssid.values():
            self.ssid_counts[w["ssid"]] = self.ssid_counts.get(w["ssid"], 0) + 1
        # ---- subnets / VLANs / tunnels (main router)
        nspec = next((v["ssh"] for k, v in (cfg.get("router_sources") or {}).items()
                      if not k.startswith("_") and isinstance(v, dict) and "ssh" in v), None)
        self.networks = self.cache.get("networks", 60, lambda sp=nspec: answered(
            ssh_run(sp, NET_CMD) or None, parse_networks)) if nspec else None
        own = {m.get("ssid") for l in (self.networks or {}).get("lans", []) for m in l.get("members", []) if m.get("ssid")}
        raw = self.cache.get("wifi_scan_raw", 60, lambda sp=nspec: (ssh_run(sp, SCAN_CMD), time.time())) if nspec else None
        if raw and raw[0]:
            self.wifi_scan = parse_scan(raw[0], own)
            self.wifi_scan["ts"] = raw[1]

        # ---- upstream modem
        mc = cfg.get("modem") or {}
        if mc.get("url") and "modem" in nodes:
            base = mc["url"].rstrip("/")
            pub = self.cache.get("modem_pub", 60, modem_public, base)
            pwf = mc.get("password_file")
            priv = None
            if pwf and os.path.exists(pwf):
                pw = open(pwf).read().strip()
                priv = self.cache.get("modem_priv", int(mc.get("login_interval", 600)), modem_private, base, pw)
            self.modem = dict(pub or {}, private=priv)
            n = nodes["modem"]
            if pub:
                n["status"] = "up" if pub.get("reachable") and pub.get("status") == "operational" else "degraded" if pub.get("reachable") else "down"
                sm = pub.get("summary") or {}
                mode = None if "bridge_mode" not in pub else "bridge" if pub["bridge_mode"] else "router (NAT)"
                n.update(docsis=pub.get("docsis"), cable_status=pub.get("status"), mode=mode,
                         ds_channels=sm.get("ds"), us_channels=sm.get("us"),
                         ds_power=sm.get("ds_power") and f'{sm["ds_power"][0]} … {sm["ds_power"][1]} dBmV',
                         us_power=sm.get("us_power") and f'{sm["us_power"][0]} … {sm["us_power"][1]} dBmV',
                         snr_min=sm.get("snr_min") and f'{sm["snr_min"]} dB', signal_health=sm.get("health"),
                         uptime=pub.get("uptime") and f'{pub["uptime"] // 86400}d {pub["uptime"] % 86400 // 3600}h')
            if priv and priv.get("info"):
                i = priv["info"]
                n.update(model=i.get("modelName") or i.get("model"), firmware=i.get("softwareVersion") or i.get("firmwareVersion"))
            if priv:
                n["modem_login"] = priv.get("auth")

        # ---- ip neigh from LAN hosts
        for hname, cmd in (cfg.get("neigh_sources") or {}).items():
            if hname.startswith("_"):
                continue
            data = self.cache.get(("neigh", hname), 8, lambda c=cmd: parse_ip_neigh(run_source(c, NEIGH_CMD)))
            for mac, a in (data or {}).items():
                if in_lan(a["ip"]):
                    upsert(mac, a["ip"], source="neigh:" + hname, state=a["state"])

        if cfg.get("local_arp") and not self.args.no_discover:
            try:
                arp = parse_proc_arp(open("/proc/net/arp").read())
            except OSError:
                arp = {}
            for mac, a in arp.items():
                if in_lan(a["ip"]):
                    upsert(mac, a["ip"], source="arp")

        # ---- iw station dumps
        for ap_id, cmd in (cfg.get("wifi_sources") or {}).items():
            if ap_id.startswith("_"):
                continue
            for mac, st in (self.cache.get(("wifi", ap_id), 5, lambda c=cmd: parse_station_dump(run_source(c, STATION_CMD))) or {}).items():
                n = upsert(mac, source="wifi", parent=ap_id, link="wireless")
                n["wifi"] = st; n["status"] = "up"
                if "signal" in st:
                    n["rssi"] = st.get("signal_avg", st["signal"])

        # ---- kubernetes zone
        kcfg = cfg.get("kubernetes") or {}
        if kcfg.get("enabled") and not self.args.demo:
            k = self.cache.get("kube", kcfg.get("refresh", 15), kube_snapshot, kcfg)
            if k:
                self.add_kube(nodes, links, k, kcfg, by_ip)

        # ---- parents for everything in the LAN zone
        for n in nodes.values():
            if n["zone"] != "lan" or n.get("type") == "internet" or any(n["id"] == k[1] for k in links):
                continue
            parent = n.get("parent") or default_parent
            if parent and parent in nodes and parent != n["id"]:
                links[(parent, n["id"])] = {"source": parent, "target": n["id"], "kind": n.get("link", "wired")}

        # ---- enrich: names, os, reachability (all cached/background)
        for n in nodes.values():
            ip = n.get("ip")
            if n["zone"] == "lan" and ip and not self.args.demo:
                if not n.get("hostname"):
                    n["hostname"] = self.cache.get(("rdns", ip), 300, rdns, ip)
                pr = self.cache.peek(("probe", ip)) or {}  # refreshed below, once the type is known
                n.update({k: v for k, v in pr.items() if v is not None})
                if n.get("source") == "router-history" and n["status"] == "unknown":
                    n["status"] = "up" if pr.get("latency_ms") is not None else "down"
                if n["status"] == "unknown" and ("latency_ms" in pr or n.get("state")):
                    n["status"] = "up" if pr.get("latency_ms") is not None or n.get("state") == "REACHABLE" else (
                        "idle" if n.get("state") in ("STALE", "DELAY", "PROBE") else "down")
            if n.get("hostname") and n.get("label") in (n.get("ip"), n.get("mac"), None):
                n["label"] = n["hostname"].split(".")[0]
            if not n.get("os"):
                n["os"] = (os_from_text(n.get("hostname"), n.get("vendor"), n.get("label"), n.get("model"))
                           or self.os_from_hints(n))
            if not n.get("os") and ip and n["zone"] == "lan" and not self.args.demo:
                fp = self.cache.get(("fp", ip), 600, port_fingerprint, ip)
                if fp:
                    n["os"], n["open_ports"] = fp["os"], fp["open_ports"]
                    n["os_source"] = "ports"
                    if fp.get("cast") and n.get("type") == "device":
                        n["type"] = "tv"
            if n.get("type") == "device":
                n["type"] = self.type_guess(n)
            if n["zone"] == "lan" and not n.get("brand") and n.get("type") not in ("internet", "router", "ap", "switch"):
                brand = brand_from_text(n.get("hostname"), n.get("vendor"), n.get("label"), n.get("model"))
                if brand:
                    n["brand"] = brand
            if n["zone"] == "lan" and ip and not self.args.demo:
                self.cache.refresh(("probe", ip), probe_ttl(n), probe, ip)

        # ---- local interface rates
        try:
            nd = {l.split(":")[0].strip(): [int(x) for x in l.split(":")[1].split()]
                  for l in open("/proc/net/dev").read().splitlines()[2:]}
        except OSError:
            nd = {}
        for l in links.values():
            if l.get("iface") in nd:
                v = nd[l["iface"]]
                l["rx_bps"] = rate(("if", l["iface"], "rx"), v[0], now)
                l["tx_bps"] = rate(("if", l["iface"], "tx"), v[8], now)

        # ---- wireless link metrics
        for l in links.values():
            t = nodes.get(l["target"], {})
            if t.get("rssi") is not None:
                l["kind"] = "wireless"; l["signal_dbm"] = t["rssi"]; l["quality"] = quality(t["rssi"])
                l["band"] = t.get("band")
            st = t.get("wifi") or {}
            if "rx_bytes" in st:
                l["tx_bps"] = rate(("w", t["id"], "rx"), st["rx_bytes"], now)
                l["rx_bps"] = rate(("w", t["id"], "tx"), st["tx_bytes"], now)
                l["bitrate"] = st.get("tx_bitrate")

        if self.args.demo:
            self.demo(nodes, links, now)
            if not nspec:  # no router to ask: make up what it would say
                self.demo_network(nodes, links, now)
        self.mark_new(nodes, cfg, now)
        net = dict(self.networks or {}, ssid_clients=getattr(self, "ssid_counts", {}), k8s=getattr(self, "k8s_net", None))

        out_links = []
        for l in links.values():
            if l["source"] in nodes and l["target"] in nodes:
                l["id"] = f'{l["source"]}--{l["target"]}'
                out_links.append(l)
        return {"nodes": list(nodes.values()), "links": out_links, "ts": now, "demo": self.args.demo,
                "networks": net,
                "wifi_scan": getattr(self, "wifi_scan", None),
                "modem": getattr(self, "modem", None),
                "features": {"firewall": bool(FIREWALL and FIREWALL.mode), "sessions": any(isinstance(v, dict) and "ssh" in v for k, v in (cfg.get("router_sources") or {}).items() if not k.startswith("_")),
                             "adguard": bool((cfg.get("adguard") or {}).get("url") or os.environ.get("NETTOPO_ADGUARD_URL"))},
                "zones": cfg.get("zones", {"lan": "Physical network", "k8s": "Kubernetes cluster"})}

    def mark_new(self, nodes, cfg, now):
        if self.seeding and now - self.t0 > 120:
            self.seeding = False
        hours = cfg.get("new_device_hours", 24)
        for n in nodes.values():
            if n["zone"] != "lan" or n.get("type") == "internet" or n.get("source") == "config":
                continue
            key = n.get("mac") or n["id"]
            k = self.known.get(key)
            if k is None:
                k = self.known[key] = {"first_seen": 0 if self.seeding else now, "label": n.get("label")}
                self.known_dirty = True
            if n.get("status") == "up" and now - k.get("last_seen", 0) > 60:
                k["last_seen"] = now; self.known_dirty = True
            n["first_seen"] = k["first_seen"] or None
            n["last_seen"] = k.get("last_seen")
            n["new"] = bool(k["first_seen"]) and now - k["first_seen"] < hours * 3600
        if self.known_dirty and now - self.known_saved > 30 and self.known_path:
            try:
                os.makedirs(os.path.dirname(os.path.abspath(self.known_path)), exist_ok=True)
                tmp = self.known_path + ".tmp"
                json.dump(self.known, open(tmp, "w")); os.replace(tmp, self.known_path)
                self.known_dirty, self.known_saved = False, now
            except OSError as e:
                print("state save failed:", e)

    @staticmethod
    def os_from_hints(n):
        h = str(n.get("os_hint", "")).lower()
        if h in ("1", "windows"): return "windows"
        if h in ("2", "android"): return "android"
        if h in ("3", "ios", "apple", "macos"): return "macos" if "mac" in h else "ios"
        if h in ("4", "linux"): return "linux"
        if n.get("type") in ("server", "nas", "k8s-node"): return "linux"
        if n.get("type") in ("router", "switch", "ap"): return "router"
        return None

    @staticmethod
    def type_guess(n):
        t = " ".join(str(n.get(k, "")) for k in ("hostname", "vendor", "label", "type_hint")).lower()
        if n.get("os") == "router":
            return "ap"
        for typ, rx in (("tv", r"sonos|sonyaudio|speaker|soundbar|\bzp\b|zp$"), ("phone", r"phone|galaxy|pixel|\bs2\d|\ba\d{2}\b|android"), ("tablet", r"ipad|tab"),
                        ("tv", r"\btv\b|bravia|chromecast|shield|tizen|roku|firetv"),
                        ("laptop", r"laptop|macbook|book"), ("desktop", r"desktop|imac|pc"),
                        ("printer", r"print|epson|brother|canon|hp[- ]"), ("console", r"xbox|playstation|ps5|switch"),
                        ("nas", r"nas|qnap|synology"), ("server", r"server|k3s|proxmox"),
                        ("iot", r"esp|tasmota|shelly|hue|nest|sonos|echo|plug|cam")):
            if re.search(rx, t):
                return typ
        return {"ios": "phone", "android": "phone", "windows": "desktop", "macos": "laptop"}.get(n.get("os"), "device")

    def add_kube(self, nodes, links, k, kcfg, by_ip):
        self.k8s_net = {"nodes": [{"name": kn["name"], "ip": kn.get("ip"), "pod_cidr": kn.get("pod_cidr")} for kn in k["nodes"]],
                        "service_cidr": kcfg.get("service_cidr", "10.43.0.0/16"), "cni": kcfg.get("cni", "flannel (vxlan)")}
        cl = "k8s-cluster"
        nodes[cl] = {"id": cl, "label": kcfg.get("name", "K3s cluster"), "type": "k8s-cluster", "zone": "k8s",
                     "status": "up", "source": "kubectl", "os": "k8s",
                     "nodes": len(k["nodes"]), "namespaces": len(k["namespaces"]),
                     "pods": sum(len(d["pods"]) for d in k["namespaces"].values())}
        for kn in k["nodes"]:
            nid = "k8s-node-" + kn["name"]
            nodes[nid] = dict({"id": nid, "label": kn["name"], "type": "k8s-node", "zone": "k8s", "source": "kubectl",
                               "status": "up" if kn["ready"] else "down", "os": "linux"}, **kn)
            links[(cl, nid)] = {"source": cl, "target": nid, "kind": "k8s"}
            host = by_ip.get(kn["ip"])  # physical machine running this node
            if host and host["zone"] == "lan":
                host["k8s_node"] = kn["name"]; host.setdefault("type", "server"); host["os"] = host.get("os") or "linux"
                links[(host["id"], nid)] = {"source": host["id"], "target": nid, "kind": "hosts",
                                            "label": "runs k8s node"}
        hide = set(kcfg.get("hide_namespaces", []))
        for ns, d in sorted(k["namespaces"].items()):
            if ns in hide:
                continue
            running = sum(1 for p in d["pods"] if p["phase"] in ("Running", "Succeeded"))
            bad = [p for p in d["pods"] if p["phase"] not in ("Running", "Succeeded")]
            nid = "ns-" + ns
            nodes[nid] = {"id": nid, "label": ns, "type": "k8s-ns", "zone": "k8s", "source": "kubectl", "os": "k8s",
                          "status": "up" if not bad else ("degraded" if running else "down"),
                          "pods_running": running, "pods_total": len(d["pods"]), "hosts": sorted(set(d["hosts"])),
                          "pod_list": d["pods"][:200], "ingress": bool(d["hosts"])}
            if not d["pods"]:
                nodes[nid]["status"] = "idle"
            for kn in d["nodes"] or [k["nodes"][0]["name"]]:
                links[("k8s-node-" + kn, nid)] = {"source": "k8s-node-" + kn, "target": nid, "kind": "k8s"}
        for ing in sorted(k.get("ingresses", []), key=lambda x: (not x["tls"], not x.get("secret"))):
            iid = "ing-" + ing["host"]
            obj = f'{ing["kind"]} {ing["namespace"]}/{ing["name"]}'
            if iid in nodes:  # same host in several objects: merge
                if obj not in nodes[iid]["objects"]:
                    nodes[iid]["objects"].append(obj)
                continue
            cert = self.cache.get(("cert", ing["host"]), 1800, cert_check, ing["host"]) if ing["tls"] and not self.args.demo else None
            if not ing["tls"]:
                st, why = "down", "no TLS configured"
            elif cert is None:
                st, why = "unknown", "checking certificate…"
            elif not cert["ok"]:
                st, why = "down", "certificate problem: " + cert["error"]
            elif cert["days_left"] < 14:
                st, why = "degraded", f'certificate expires in {cert["days_left"]} days'
            else:
                st, why = "up", f'valid, {cert["days_left"]} days left'
            nodes[iid] = dict(ing, id=iid, label=ing["host"], type="k8s-ingress", zone="k8s", source="kubectl",
                              os="k8s", status=st, cert=cert, reason=why,
                              objects=[obj])

    def demo(self, nodes, links, now):
        t = now - self.t0
        if not any(n["zone"] == "k8s" for n in nodes.values()):
            fake = {"nodes": [{"name": "k3s-node", "ip": next((n.get("ip") for n in nodes.values()
                                                               if n.get("type") == "server"), "10.0.0.2"),
                               "ready": True, "os_image": "Ubuntu 24.04", "roles": ["control-plane"],
                               "pod_cidr": "10.42.0.0/24"}],
                    "namespaces": {ns: {"pods": [{"name": f"{ns}-{i}", "phase": "Running", "ip": f"10.42.0.{i}",
                                                  "ready": "1/1", "restarts": 0, "node": "k3s-node"} for i in range(c)],
                                        "hosts": [f"{ns}.example.lan"] if c > 1 else [], "nodes": ["k3s-node"]}
                                   for ns, c in (("traefik-system", 1), ("argocd", 7), ("monitoring", 9),
                                                 ("authelia", 2), ("harbor", 8), ("blog", 1))},
                    "ingresses": [{"host": f"{ns}.example.lan", "namespace": ns, "name": ns, "kind": "Ingress",
                                   "tls": ns != "blog", "services": [f"{ns}:80"]} for ns in
                                  ("argocd", "monitoring", "authelia", "harbor", "blog")]}
            self.add_kube(nodes, links, fake, {}, {n["ip"]: n for n in nodes.values() if n.get("ip")})
        for n in nodes.values():
            h = sum(map(ord, n["id"]))
            if n["status"] == "unknown":
                n["status"] = "down" if (h % 13 == 0 and int(t / 20) % 2) else "up"
            n.setdefault("latency_ms", round(1 + (h % 30) + 3 * math.sin(t / 5 + h), 1))
        for l in links.values():
            h = sum(map(ord, l["source"] + l["target"]))
            burst = max(0, math.sin(t / (3 + h % 7) + h)) ** 3
            base = 10 ** (2 + (h % 5))
            if l["kind"] == "hosts":
                base = 1e5
            l["rx_bps"] = l.get("rx_bps") or base * (0.2 + 4 * burst) * random.uniform(.8, 1.2)
            l["tx_bps"] = l.get("tx_bps") or base * 0.3 * (0.2 + 3 * burst) * random.uniform(.8, 1.2)
            if l["kind"] == "wireless" and "signal_dbm" not in l:
                l["signal_dbm"] = round(-45 - (h % 40) + 4 * math.sin(t / 7 + h))
                l["quality"] = quality(l["signal_dbm"])
                l["band"] = ["2.4 GHz", "5 GHz", "6 GHz"][h % 3]
                l["bitrate"] = f"{[72, 144, 300, 866, 1201][h % 5]}.0 MBit/s"
            if nodes[l["target"]]["status"] == "down":
                l["rx_bps"] = l["tx_bps"] = 0

    def demo_network(self, nodes, links, now):
        """Networks, a Wi-Fi scan, and for each device an address and a Wi-Fi name."""
        self.networks = parse_networks(DEMO_NET + f"wgc1\tdemo\t{int(now) - 40}\nwgc1\tdemo\t198.51.100.7:51820\n")
        self.wifi_scan = parse_scan(DEMO_SCAN, {m["ssid"] for l in self.networks["lans"] for m in l["members"] if m.get("ssid")})
        self.ssid_counts, last = {}, {}
        up = {l["target"]: l for l in links.values()}
        for n in nodes.values():
            l, kind = up.get(n["id"]), n.get("type")
            if not l or n["zone"] != "lan" or kind in ("internet", "router", "switch", "modem"):
                continue
            wireless = l["kind"] == "wireless" and kind != "ap"
            iot = wireless and kind in ("iot", "tv", "printer") and not n.get("ip")
            net, first = ("192.168.52", 20) if iot else ("192.168.50", 2 if kind == "ap" else 20)
            if not n.get("ip"):
                last[net, first] = last.get((net, first), first - 1) + 1
                n["ip"] = f"{net}.{last[net, first]}"
            if wireless:
                l["band"] = n["band"] = "2.4 GHz" if iot else l.get("band") or "5 GHz"
                n["ssid"] = "Demo IoT" if iot else "Demo Home"
                n["wifi_if"] = "wl0.1" if iot else {"5 GHz": "wl1", "6 GHz": "wl2"}.get(n["band"], "wl0")
                n["ssid_node"] = nodes[l["source"]].get("label", l["source"])
                self.ssid_counts[n["ssid"]] = self.ssid_counts.get(n["ssid"], 0) + 1

    def loop(self):
        while True:
            t = time.time()
            try:
                st = self.build()
                with LOCK:
                    STATE.clear(); STATE.update(st)
                data = json.dumps(st, default=str)
                for q in list(SUBSCRIBERS):
                    try:
                        q.put_nowait(data)
                    except queue.Full:
                        pass
            except Exception as e:
                import traceback; traceback.print_exc()
            time.sleep(max(0.2, self.args.interval - (time.time() - t)))


def metrics():
    def lbl(**kw):
        return ",".join(f'{k}="{str(v).replace(chr(92), "").replace(chr(34), "")}"' for k, v in kw.items() if v not in (None, ""))
    with LOCK:
        st = dict(STATE)
    N = {n["id"]: n for n in st.get("nodes", [])}
    up = {l["target"]: l for l in st.get("links", []) if l.get("kind") not in ("hosts", "k8s")}
    out = ["# HELP nettopo_device_up 1 if the LAN device is reachable/associated, 0 if only known",
           "# TYPE nettopo_device_up gauge"]
    rssi, new, ing_ok, ing_days = [], [], [], []
    for n in N.values():
        if n.get("zone") == "lan" and n.get("type") != "internet":
            par = N.get(up.get(n["id"], {}).get("source"), {})
            l = lbl(name=n.get("label"), ip=n.get("ip"), mac=n.get("mac"), os=n.get("os"), type=n.get("type"),
                    ap=par.get("label"), link=up.get(n["id"], {}).get("kind"), band=up.get(n["id"], {}).get("band"))
            out.append(f'nettopo_device_up{{{l}}} {1 if n.get("status") == "up" else 0}')
            if up.get(n["id"], {}).get("signal_dbm") is not None:
                rssi.append(f'nettopo_device_rssi_dbm{{{l}}} {up[n["id"]]["signal_dbm"]}')
            new.append(f'nettopo_device_new{{{l}}} {1 if n.get("new") else 0}')
        if n.get("type") == "k8s-ingress":
            l = lbl(host=n["host"], namespace=n.get("namespace"), kind=n.get("kind"))
            ing_ok.append(f'nettopo_ingress_https_ok{{{l}}} {1 if n.get("status") in ("up", "degraded") else 0}')
            if (n.get("cert") or {}).get("days_left") is not None:
                ing_days.append(f'nettopo_ingress_cert_days_left{{{l}}} {n["cert"]["days_left"]}')
    out += ["# TYPE nettopo_device_rssi_dbm gauge", *rssi, "# TYPE nettopo_device_new gauge", *new,
            "# TYPE nettopo_ingress_https_ok gauge", *ing_ok, "# TYPE nettopo_ingress_cert_days_left gauge", *ing_days]
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------- per-device detail (on click)
CT_RE = re.compile(r"^\S+\s+\d+\s+(tcp|udp)\s+\d+\s+(\d+)\s+(?:([A-Z_]+)\s+)?src=(\S+) dst=(\S+) sport=(\d+) dport=(\d+)"
                   r"(?: packets=(\d+) bytes=(\d+))?.*?src=\S+ dst=\S+ sport=\d+ dport=\d+(?: packets=(\d+) bytes=(\d+))?")
DETAIL = {"cfg": {}, "cache": {}}


def adguard_log(ip, limit=200):
    url = (DETAIL["cfg"].get("adguard") or {}).get("url") or os.environ.get("NETTOPO_ADGUARD_URL")
    if not url:
        return None
    import urllib.request, urllib.parse
    try:
        q = urllib.parse.urlencode({"search": ip, "limit": limit})
        with urllib.request.urlopen(f"{url.rstrip('/')}/control/querylog?{q}", timeout=6) as r:
            data = json.load(r).get("data", [])
    except Exception as e:
        return {"error": f"{type(e).__name__}: {e}"}
    out = []
    for e in data:
        if e.get("client") != ip:
            continue
        ans = [a.get("value") for a in e.get("answer") or [] if a.get("value")]
        out.append({"time": e.get("time"), "domain": (e.get("question") or {}).get("name"),
                    "type": (e.get("question") or {}).get("type"), "reason": e.get("reason"),
                    "blocked": str(e.get("reason", "")).startswith("Filtered"), "cached": e.get("cached"),
                    "ms": round(float(e.get("elapsedMs") or 0), 1), "answers": ans[:6]})
    return out


def conntrack_command(ip):
    import shlex
    return f"grep -E {shlex.quote(f'src={ip} |dst={ip} ')} /proc/net/nf_conntrack | head -1500"


def conntrack(ip):
    spec = next((v["ssh"] for k, v in (DETAIL["cfg"].get("router_sources") or {}).items()
                 if not k.startswith("_") and isinstance(v, dict) and "ssh" in v), None)
    if not spec:
        return {"error": "no router_sources entry with ssh settings"}
    text = ssh_run(spec, conntrack_command(ip))
    rows = []
    for line in text.splitlines():
        m = CT_RE.match(line)
        if not m:
            continue
        proto, timeout, state, src, dst, sport, dport, p1, b1, p2, b2 = m.groups()
        out = src == ip
        if not out and dst != ip:
            continue
        rows.append({"proto": proto, "state": state or ("ASSURED" if "[ASSURED]" in line else "UNREPLIED" if "[UNREPLIED]" in line else ""),
                     "dir": "out" if out else "in", "remote": dst if out else src,
                     "rport": int(dport) if out else int(sport), "lport": int(sport) if out else int(dport),
                     "tx": int(b1 or 0) if out else int(b2 or 0), "rx": int(b2 or 0) if out else int(b1 or 0),
                     "packets": int(p1 or 0) + int(p2 or 0), "ttl": int(timeout)})
    return rows


PORTS = {22: "ssh", 53: "dns", 80: "http", 123: "ntp", 443: "https", 853: "dot", 993: "imaps", 1883: "mqtt",
         3389: "rdp", 5222: "xmpp", 5228: "google push", 5353: "mdns", 8009: "cast", 8080: "http-alt", 8443: "https-alt"}


def device_detail(collector, ip):
    ip = ipv4(ip)  # it ends up in a command on the router
    if not ip:
        raise ValueError("not an IPv4 address")
    c = DETAIL["cache"].get(ip)
    if c and time.time() - c[0] < 4:
        return c[1]
    fut_ct = collector.pool.submit(conntrack, ip)
    dns = adguard_log(ip)
    ct = fut_ct.result()
    names = {}
    for q in dns if isinstance(dns, list) else []:
        for a in q["answers"]:
            names.setdefault(a, q["domain"])
    if isinstance(ct, list):
        for r in ct:
            r["name"] = names.get(r["remote"]) or collector.cache.get(("rdns", r["remote"]), 3600, rdns, r["remote"])
            r["service"] = PORTS.get(r["rport"])
        ct.sort(key=lambda r: (r["proto"] != "tcp", -(r["rx"] + r["tx"])))
    res = {"ip": ip, "ts": time.time(), "sessions": ct, "dns": dns,
           "adguard": dns is not None}
    DETAIL["cache"][ip] = (time.time(), res)
    return res


# On-demand quick scan: plain TCP connects to common ports, only for LAN devices already on the map.
SCAN_PORTS = {
    21: "ftp", 22: "ssh", 23: "telnet", 25: "smtp", 53: "dns", 80: "http", 81: "http-alt", 88: "kerberos", 110: "pop3",
    111: "rpcbind", 135: "msrpc", 139: "netbios", 143: "imap", 389: "ldap", 443: "https", 445: "smb", 465: "smtps",
    515: "printer (lpd)", 548: "afp", 554: "rtsp (camera)", 587: "submission", 631: "ipp (printer)", 636: "ldaps",
    853: "dns-over-tls", 873: "rsync", 990: "ftps", 993: "imaps", 995: "pop3s", 1080: "socks", 1194: "openvpn",
    1400: "sonos", 1433: "mssql", 1521: "oracle", 1723: "pptp", 1883: "mqtt", 1900: "upnp", 2049: "nfs", 2222: "ssh-alt",
    2375: "docker (no TLS)", 2376: "docker", 3000: "web app", 3001: "web app", 3128: "proxy", 3306: "mysql",
    3389: "rdp", 3689: "daap", 4070: "spotify connect", 4443: "https-alt", 5000: "web / upnp", 5001: "web / nas",
    5060: "sip", 5201: "iperf3", 5357: "wsd (windows)", 5432: "postgres", 5555: "adb (android)", 5672: "amqp",
    5900: "vnc", 5901: "vnc", 5985: "winrm", 6053: "esphome", 6379: "redis", 6443: "kubernetes api", 6668: "tuya",
    7000: "airplay", 7100: "airplay", 7680: "windows update p2p", 8000: "http-alt", 8001: "samsung tv", 8002: "samsung tv",
    8006: "proxmox", 8008: "cast http", 8009: "cast", 8080: "http-alt", 8081: "http-alt", 8086: "influxdb",
    8096: "jellyfin", 8123: "home assistant", 8200: "dlna", 8443: "https-alt", 8686: "lidarr", 8883: "mqtts",
    8888: "http-alt", 9000: "web app", 9090: "prometheus", 9100: "printer / node-exporter", 9200: "elasticsearch",
    9443: "https-alt", 10001: "ubiquiti", 10250: "kubelet", 11434: "ollama", 25565: "minecraft", 27017: "mongodb",
    32400: "plex", 32469: "plex dlna", 49152: "upnp", 49153: "upnp", 62078: "iphone sync"}
SCAN_WEB = {80: "http", 81: "http", 443: "https", 3000: "http", 3001: "http", 4443: "https", 5000: "http", 5001: "https",
            8000: "http", 8006: "https", 8080: "http", 8081: "http", 8096: "http", 8123: "http", 8443: "https",
            8888: "http", 9000: "http", 9090: "http", 9443: "https", 32400: "http"}
SCAN_POOL = ThreadPoolExecutor(32)  # own pool: a scan must not starve the collector
SCAN_LOCK = threading.Lock()


def scan_port(ip, port):
    try:
        with socket.create_connection((ip, port), timeout=1.3):  # long enough for one SYN retransmit over Wi-Fi
            return "open"
    except ConnectionRefusedError:
        return "closed"
    except OSError:
        return "silent"


def port_scan(ip):
    t = time.time()
    res = dict(zip(SCAN_PORTS, SCAN_POOL.map(lambda p: scan_port(ip, p), SCAN_PORTS)))
    n = lambda s: sum(v == s for v in res.values())
    return {"ip": ip, "ts": time.time(), "took": round(time.time() - t, 1), "total": len(res),
            "closed": n("closed"), "silent": n("silent"),
            "open": [{"port": p, "service": SCAN_PORTS[p], "web": SCAN_WEB.get(p)} for p, v in res.items() if v == "open"]}


# ---------------------------------------------------------------- firewall tab (optional)
# Sources, all giving `iptables-save -c` + `ip6tables-save -c` text (iptables-nft included):
#   local  --firewall                  run it here (root or CAP_NET_ADMIN in the host's network namespace)
#   file   --firewall-file PATH        snapshot kept fresh by `--firewall-dump PATH` in another process/pod
#   ssh    --firewall-host user@host   run it on a remote host with a key; the public half is shown to install
FW_RULE = re.compile(r"^(?:\[(\d+):(\d+)\] )?-A (\S+)(.*)$")
FW_SYS = re.compile(r"^(KUBE-|CNI-|FLANNEL-|cali-|cilium|CILIUM)")  # generated by Kubernetes / the CNI
FW_HOST = re.compile(r"^(?:([A-Za-z_][\w.-]*)@)?([A-Za-z0-9][A-Za-z0-9.-]*|\[[0-9a-fA-F:]+\])(?::(\d{1,5}))?$")


def fw_command(user):
    pre = "" if user == "root" else "sudo -n "
    return f"{pre}iptables-save -c; {pre}ip6tables-save -c"


def fw_local():
    out = []
    for c in ("iptables-save", "ip6tables-save"):
        p = subprocess.run([c, "-c"], capture_output=True, text=True, timeout=10)
        if p.returncode:
            raise RuntimeError(f"{c}: {(p.stderr or 'failed').strip()[:200]}")
        out.append(p.stdout)
    return "".join(out)


def fw_args(spec):
    """'-s 10.0.0.0/8 -p tcp -m tcp --dport 22 -j ACCEPT' -> columns + the rest as `match`."""
    import shlex
    try:
        t = shlex.split(spec)
    except ValueError:
        t = spec.split()
    f, rest, neg, i = {}, [], "", 0
    cols = {"-s": "src", "-d": "dst", "-p": "proto", "-i": "in", "-o": "out", "--dport": "dport", "--dports": "dport",
            "--sport": "sport", "--sports": "sport"}
    while i < len(t):
        a, v = t[i], t[i + 1] if i + 1 < len(t) else ""
        if a == "!":
            neg = "!"; i += 1; continue
        if a in cols:
            f[cols[a]] = neg + v; i += 2
        elif a == "--comment":
            f["comment"] = v; i += 2
        elif a in ("-j", "-g"):
            f["target"] = v
            if FW_SYS.match(v):
                f["sys"] = True  # jumps into a chain that may be hidden
            if t[i + 2:]:
                f["args"] = " ".join(t[i + 2:])  # target options come last
            break
        elif a == "-m":
            i += 2  # the module name says nothing its options don't
        else:
            rest.append(("! " if neg else "") + a); i += 1
        neg = ""
    f["match"] = " ".join(rest)
    return f


def parse_firewall(text):
    chains, idx, fam, table = [], {}, 4, None
    for line in text.splitlines():
        if line.startswith("# Generated by"):
            fam = 6 if "ip6tables" in line else 4
        elif line.startswith("*"):
            table = line[1:].strip()
        elif line.startswith(":") and table:
            m = re.match(r":(\S+) (\S+)(?: \[(\d+):(\d+)\])?", line)
            if m:
                c = {"fam": fam, "table": table, "name": m[1], "policy": None if m[2] == "-" else m[2],
                     "p": int(m[3] or 0), "b": int(m[4] or 0), "sys": bool(FW_SYS.match(m[1])), "rules": []}
                idx[fam, table, m[1]] = c
                chains.append(c)
        else:
            m = FW_RULE.match(line)
            c = m and idx.get((fam, table, m[3]))
            if c:
                c["rules"].append({"p": int(m[1] or 0), "b": int(m[2] or 0), "text": m[4].strip()})
    return chains


def fw_demo(t):
    n = lambda base, rate: f"[{int(base + t * rate)}:{int((base + t * rate) * 420)}]"
    return f"""# Generated by iptables-save
*filter
:INPUT DROP {n(5200, .4)}
:FORWARD ACCEPT [0:0]
:OUTPUT ACCEPT {n(91000, 30)}
:f2b-sshd - [0:0]
:KUBE-FORWARD - [0:0]
{n(400, .1)} -A INPUT -p tcp -m multiport --dports 22 -j f2b-sshd
{n(80000, 25)} -A INPUT -m conntrack --ctstate RELATED,ESTABLISHED -j ACCEPT
{n(900, 0)} -A INPUT -i lo -j ACCEPT
{n(120, .05)} -A INPUT -s 10.0.0.0/24 -p tcp -m tcp --dport 22 -m comment --comment "ssh from LAN" -j ACCEPT
{n(7000, 3)} -A INPUT -p tcp -m multiport --dports 80,443 -m comment --comment web -j ACCEPT
{n(60, .3)} -A INPUT -p tcp -m tcp --dport 23 -j DROP
{n(12, 0)} -A f2b-sshd -s 203.0.113.7/32 -j REJECT --reject-with icmp-port-unreachable
{n(388, .1)} -A f2b-sshd -j RETURN
{n(50, 5)} -A FORWARD -m comment --comment "kubernetes forwarding rules" -j KUBE-FORWARD
{n(50, 5)} -A KUBE-FORWARD -j ACCEPT
COMMIT
# Generated by ip6tables-save
*filter
:INPUT DROP {n(40, .1)}
{n(300, 1)} -A INPUT -p ipv6-icmp -j ACCEPT
COMMIT
"""


class Firewall:
    """Reads on demand (a tab is open), at most every 2 s; keeps a short log of rules that came and went."""
    def __init__(self, args):
        self.lock, self.prev, self.changes = threading.Lock(), None, []
        self.snap = {"ts": None, "chains": [], "read": 0}
        self.t0, self.error, self.pub, self.user = time.time(), None, None, None
        self.file, self.mode = args.firewall_file, None
        if args.demo:
            self.mode = "demo"
        elif args.firewall_host:
            m = FW_HOST.match(args.firewall_host)
            if not m or int(m[3] or 22) > 65535:
                raise SystemExit("--firewall-host must look like user@host or user@host:port")
            self.mode, self.user = "ssh", m[1] or "root"
            self.host = m[2].strip("[]")
            d = os.path.dirname(os.path.abspath(args.state))
            self.key = args.firewall_key or os.path.join(d, "firewall_ed25519")
            self.pin = None if args.firewall_known_hosts else os.path.join(d, "firewall_known_hosts")
            self.spec = {"host": self.host, "port": int(m[3] or 22), "user": self.user, "key": self.key,
                         "known_hosts": args.firewall_known_hosts}
            self.pub = self.ensure_key(create=not args.firewall_key)
        elif self.file:
            self.mode = "file"
        elif args.firewall:
            self.mode = "local"

    def ensure_key(self, create):
        from cryptography.hazmat.primitives import serialization as ser
        from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
        if create and not os.path.exists(self.key):
            os.makedirs(os.path.dirname(self.key), exist_ok=True)
            with os.fdopen(os.open(self.key, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb") as f:
                f.write(Ed25519PrivateKey.generate().private_bytes(ser.Encoding.PEM, ser.PrivateFormat.OpenSSH, ser.NoEncryption()))
        with open(self.key, "rb") as f:
            k = ser.load_ssh_private_key(f.read(), None)
        return k.public_key().public_bytes(ser.Encoding.OpenSSH, ser.PublicFormat.OpenSSH).decode() + " nettopo-firewall"

    def setup(self):
        """What to install on the remote host; the forced command makes the key useless for anything else."""
        out = {"authorized_keys": f'restrict,command="{fw_command(self.user)}" {self.pub}', "user": self.user, "host": self.host}
        if self.user != "root":
            out["sudoers"] = f"{self.user} ALL=(root) NOPASSWD: /usr/sbin/iptables-save -c, /usr/sbin/ip6tables-save -c"
        return out

    def ssh(self):
        text, err = ssh_exec(self.spec, fw_command(self.user), self.pin)
        if "-save" not in text[:200]:
            raise RuntimeError(err.strip()[:200] or "no iptables output")
        return text

    def read(self):
        """-> (text, time it was taken)"""
        if self.mode == "file":
            with open(self.file) as f:
                return f.read(), os.fstat(f.fileno()).st_mtime
        t = time.time()
        return (fw_demo(t - self.t0) if self.mode == "demo" else self.ssh() if self.mode == "ssh" else fw_local()), t

    def get(self, sys_chains=False):
        with self.lock:
            if time.time() - self.snap["read"] > 2:
                try:
                    text, ts = self.read()
                    chains = parse_firewall(text)
                    self.track(chains, ts)
                    self.snap, self.error = {"ts": ts, "chains": chains}, None
                except Exception as e:
                    self.error = f"{type(e).__name__}: {e}"
                self.snap["read"] = time.time()
            s = self.snap
            ch = s["chains"]
            shown = [c for c in ch if sys_chains or not c["sys"]]
            for r in (r for c in shown for r in c["rules"] if "match" not in r):  # splitting is slow: only what is shown, once
                r.update(fw_args(r["text"]))
        err = self.error or (f"snapshot is {int(time.time() - s['ts'])} s old: is the reader running?"
                             if self.mode == "file" and s["ts"] and time.time() - s["ts"] > 30 else None)
        return {"mode": self.mode, "host": f"{self.user}@{self.host}" if self.mode == "ssh" else None, "ts": s["ts"], "error": err,
                "total": sum(len(c["rules"]) for c in ch), "hidden": sum(len(c["rules"]) for c in ch if c["sys"]),
                "chains": shown, "changes": self.changes[-50:][::-1],
                "setup": self.setup() if self.mode == "ssh" else None}

    def track(self, chains, ts):
        cur = {(c["fam"], c["table"], c["name"], r["text"]) for c in chains if not c["sys"] for r in c["rules"]}
        cur |= {(c["fam"], c["table"], c["name"], "policy " + c["policy"]) for c in chains if c["policy"]}
        if self.prev is not None:
            for op, keys in (("added", cur - self.prev), ("removed", self.prev - cur)):
                self.changes += [{"ts": ts, "op": op, "fam": k[0], "table": k[1], "chain": k[2], "rule": k[3]} for k in sorted(keys)]
            del self.changes[:-200]
        self.prev = cur


def firewall_dump(path, interval):
    """Reader process: the only part that needs NET_ADMIN. Opens no port; writes the snapshot atomically."""
    os.umask(0o027)
    while True:
        t = time.time()
        try:
            text = fw_local()
            with open(path + ".tmp", "w") as f:
                f.write(text)
            os.replace(path + ".tmp", path)
        except Exception as e:
            print("firewall:", type(e).__name__, e, flush=True)
        time.sleep(max(0.5, interval - (time.time() - t)))


FIREWALL = None


# ---------------------------------------------------------------- http
STATIC_FILES = {"/index.html": "text/html; charset=utf-8", "/sw.js": "text/javascript", "/manifest.webmanifest": "application/manifest+json",
             "/brands.js": "text/javascript", "/logo.svg": "image/svg+xml", "/pwa-180.png": "image/png",
             "/pwa-192.png": "image/png", "/pwa-512.png": "image/png", "/pwa-mask-512.png": "image/png"}


def host_ok(header):
    """Is this a name nettopo is meant to be reached by? There is no login, so without this check any website could point
    its own domain at the LAN address and read the map through a visitor's browser (DNS rebinding).
    IP addresses and names that cannot be registered publicly are fine; list others in NETTOPO_HOSTS."""
    h = (header or "").strip().lower()
    h = h[1:h.find("]")] if h.startswith("[") else h.rsplit(":", 1)[0] if ":" in h else h
    h = h.rstrip(".")
    try:
        ipaddress.ip_address(h)
        return True
    except ValueError:
        pass
    return (not h or "." not in h or h.endswith((".local", ".lan", ".internal", ".home.arpa"))
            or h in re.split(r"[\s,]+", os.environ.get("NETTOPO_HOSTS", "").lower()))


def lan_device(ip):
    """is this the address of a device on the map?"""
    with LOCK:
        return bool(ip) and any(n.get("ip") == ip and n.get("zone") == "lan" for n in STATE["nodes"])


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def parse_request(self):
        if not super().parse_request():
            return False
        if self.path == "/healthz" or host_ok(self.headers.get("Host")):
            return True
        self.send(403, b"nettopo does not know this host name. Add it to NETTOPO_HOSTS (comma separated) and restart.\n", "text/plain")
        return False

    def send(self, code, body, ctype, cache=None):
        self.send_response(code)
        if cache:
            self.send_header("Cache-Control", cache)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_POST(self):
        from urllib.parse import urlparse, parse_qs
        u = urlparse(self.path)
        js = lambda code, d: self.send(code, json.dumps(d).encode(), "application/json")
        if u.path != "/api/scan":
            return js(404, {"error": "not found"})
        if self.headers.get("X-Nettopo") != "scan":  # other sites cannot set this header, so they cannot trigger scans
            return js(403, {"error": "missing X-Nettopo header"})
        ip = (parse_qs(u.query).get("ip") or [""])[0]
        try:
            known = lan_device(ip) and ipaddress.ip_address(ip).is_private
        except ValueError:
            known = False
        if not known:
            return js(400, {"error": "not a LAN device on the map"})
        if not SCAN_LOCK.acquire(blocking=False):
            return js(409, {"error": "another scan is running, try again in a few seconds"})
        try:
            res = port_scan(ip)
        finally:
            SCAN_LOCK.release()
        return js(200, res)

    def do_GET(self):
        path = self.path.split("?")[0]
        if path == "/":
            path = "/index.html"
        if path in STATIC_FILES:
            with open(os.path.join(os.environ.get("NETTOPO_STATIC", os.path.join(HERE, "static")), path[1:]), "rb") as f:
                return self.send(200, f.read(), STATIC_FILES[path], "no-cache")
        if path.startswith("/icons/"):
            name = path[len("/icons/"):]
            if not re.fullmatch(r"[a-z0-9-]+\.webp", name):
                return self.send(404, b"not found", "text/plain")
            try:
                with open(os.path.join(os.environ.get("NETTOPO_ICONS", os.path.join(HERE, "icons")), name), "rb") as f:
                    return self.send(200, f.read(), "image/webp")
            except OSError:
                return self.send(404, b"not found", "text/plain")
        if path == "/api/topology":
            with LOCK:
                body = json.dumps(STATE, default=str).encode()
            return self.send(200, body, "application/json")  # outside the lock: a slow browser holds up only itself
        if path == "/api/asus-command":
            return self.send(200, ASUS_CMD.encode(), "text/plain")
        if path == "/api/device":
            from urllib.parse import urlparse, parse_qs
            ip = (parse_qs(urlparse(self.path).query).get("ip") or [""])[0]
            if not (ipv4(ip) and lan_device(ip)):
                return self.send(400, b'{"error": "not a LAN device on the map"}', "application/json")
            body = json.dumps(device_detail(COLLECTOR, ip), default=str).encode()
            return self.send(200, body, "application/json")
        if path == "/api/firewall":
            if not (FIREWALL and FIREWALL.mode):
                return self.send(404, b"firewall tab is off", "text/plain")
            return self.send(200, json.dumps(FIREWALL.get("sys=1" in self.path)).encode(), "application/json")
        if path == "/metrics":
            return self.send(200, metrics().encode(), "text/plain; version=0.0.4")
        if path == "/healthz":
            return self.send(200, b"ok", "text/plain")
        if path == "/api/stream":
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Cache-Control", "no-cache")
            self.send_header("X-Accel-Buffering", "no")
            self.end_headers()
            q = queue.Queue(4)
            SUBSCRIBERS.add(q)
            try:
                with LOCK:
                    first = json.dumps(STATE, default=str)
                self.wfile.write(f"data: {first}\n\n".encode())
                self.wfile.flush()
                while True:
                    try:
                        self.wfile.write(f"data: {q.get(timeout=15)}\n\n".encode())
                    except queue.Empty:
                        self.wfile.write(b": ping\n\n")
                    self.wfile.flush()
            except OSError:
                pass
            finally:
                SUBSCRIBERS.discard(q)
            return
        self.send(404, b"not found", "text/plain")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--port", type=int, default=int(os.environ.get("PORT", 8088)))
    ap.add_argument("--config", default=os.environ.get("NETTOPO_CONFIG", os.path.join(HERE, "topology.json")))
    ap.add_argument("--interval", type=float, default=float(os.environ.get("NETTOPO_INTERVAL", 2)))
    ap.add_argument("--demo", action="store_true", default=os.environ.get("NETTOPO_DEMO") == "1")
    ap.add_argument("--state", default=os.environ.get("NETTOPO_STATE", os.path.join(HERE, "state", "known-devices.json")),
                    help="where first-seen times are kept (for the NEW badge)")
    ap.add_argument("--no-discover", action="store_true", help="skip local /proc/net/arp discovery")
    ap.add_argument("--print-asus-command", action="store_true", help="print the command to run on the ASUS router")
    ap.add_argument("--key-line", metavar="PUBKEY",
                    help="print the line for the router that locks this key to nettopo's commands")
    env = os.environ.get
    ap.add_argument("--firewall", action="store_true", default=env("NETTOPO_FIREWALL") == "1",
                    help="firewall tab: this machine's iptables rules (needs root or CAP_NET_ADMIN)")
    ap.add_argument("--firewall-host", default=env("NETTOPO_FIREWALL_HOST"), metavar="USER@HOST[:PORT]",
                    help="firewall tab: rules of a remote host over ssh")
    ap.add_argument("--firewall-key", default=env("NETTOPO_FIREWALL_KEY"), metavar="PATH",
                    help="private key for --firewall-host (default: made on first start next to --state; public half is printed)")
    ap.add_argument("--firewall-known-hosts", default=env("NETTOPO_FIREWALL_KNOWN_HOSTS"), metavar="PATH",
                    help="known_hosts for --firewall-host (default: remember the host key on first contact)")
    ap.add_argument("--firewall-file", default=env("NETTOPO_FIREWALL_FILE"), metavar="PATH",
                    help="firewall tab: read the snapshot written by --firewall-dump")
    ap.add_argument("--firewall-dump", metavar="PATH", help="only write the firewall snapshot to PATH every --interval s")
    args = ap.parse_args()
    if args.firewall_dump:
        return firewall_dump(args.firewall_dump, args.interval)
    if args.print_asus_command:
        return print(ASUS_CMD)
    if args.key_line:
        try:
            cfg = {}
            if os.path.exists(args.config):
                with open(args.config) as f:
                    cfg = json.load(f)
            with open(args.key_line) as f:
                print(key_line(f.read(), own_commands(cfg)), flush=True)
            return print("Paste that one line on the router: Administration > System > Service > Authorized Keys, then Apply.",
                         file=sys.stderr)
        except (OSError, ValueError) as e:
            raise SystemExit(f"--key-line: {e}")
    if args.demo and not os.path.exists(args.config):
        args.config = os.path.join(HERE, "topology.example.json")
    global COLLECTOR, FIREWALL
    FIREWALL = Firewall(args)
    if FIREWALL.mode == "ssh":
        print("firewall: install on the remote host\n  ~/.ssh/authorized_keys: " + FIREWALL.setup()["authorized_keys"], flush=True)
    COLLECTOR = Collector(args)
    threading.Thread(target=COLLECTOR.loop, daemon=True).start()
    print(f"nettopo on http://0.0.0.0:{args.port}  config={args.config} demo={args.demo}")
    ThreadingHTTPServer(("0.0.0.0", args.port), Handler).serve_forever()


if __name__ == "__main__":
    main()
