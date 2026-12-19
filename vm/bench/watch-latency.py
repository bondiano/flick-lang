#!/usr/bin/env python3
"""Save-to-result latency of project watches in `flick repl --watch`.

Runs the REPL in a real terminal (a PTY), pins `App.Cart.quote i` for one or
twenty `i`, saves project files and times each save until the updated value
is on the screen. The trace that `FLICK_REPL_WATCH_TRACE` writes splits each
sample into detection, debounce, checking, lowering, VM preparation,
execution and delivery. Each session ends by comparing the shown values and
revision with a fresh `flick repl`. Raw samples go to CSV; no threshold is
applied. Method and results: watch-latency.md.

  python3 vm/bench/watch-latency.py target/release/flick [--samples 20] [--out DIR]
"""

import argparse
import codecs
import csv
import fcntl
import json
import os
import platform
import pty
import random
import re
import select
import shutil
import struct
import subprocess
import tempfile
import termios
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ANSI = re.compile(r"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07\x1b]*(?:\x07|\x1b\\)|[@-Z\\-_])")
CALC = """module App.Calc exposing (price)

helper : Int -> Int
let helper x = x * x + {k}

price : Int -> Int
let price x = helper x * 2
"""
CART = """module App.Cart exposing (quote)

import App.Calc

quote : Int -> Int
let quote n = App.Calc.price n + 1
"""
SHOP = """module App.Shop exposing (fee)

fee : Int -> Int
let fee x = x * 3 + {k}
"""
PHASES = ["debounce", "check", "lower", "prepare", "watch-plan", "watch-check",
          "watch-lower", "watch-prepare", "watch-run", "watch-finish"]


def quote(i, k):
    return (i * i + k) * 2 + 1


def ms(ns):
    return round(ns / 1e6, 3)


class Session:
    """`flick repl --watch` in a PTY; `text` is everything shown, without escapes."""

    def __init__(self, flick, cwd, env):
        self.spawned = time.time_ns()
        self.pid, self.fd = pty.fork()
        if self.pid == 0:
            os.chdir(cwd)
            os.execve(flick, [flick, "repl", "--watch", "--color", "never"], env)
        fcntl.ioctl(self.fd, termios.TIOCSWINSZ, struct.pack("HHHH", 50, 200, 0, 0))
        self.text, self.hold = "", ""
        self.utf8 = codecs.getincrementaldecoder("utf-8")("replace")

    def pump(self, timeout):
        """Reads what arrives within `timeout` s; returns when the last read happened."""
        ready, _, _ = select.select([self.fd], [], [], timeout)
        if not ready:
            return None
        try:
            chunk = os.read(self.fd, 65536)
        except OSError:  # the REPL exited and closed the terminal
            return None
        at = time.time_ns()
        if b"\x1b[6n" in chunk:  # reedline asks where the cursor is
            os.write(self.fd, b"\x1b[1;1R")
        s = self.hold + self.utf8.decode(chunk)
        cut = s.rfind("\x1b")
        if cut >= 0 and not ANSI.match(s, cut) and len(s) - cut < 64:
            s, self.hold = s[:cut], s[cut:]
        else:
            self.hold = ""
        self.text += ANSI.sub("", s)
        return at

    def wait_for(self, pattern, since, timeout=120.0):
        """Waits for `pattern` after `since`; returns (match, the time it arrived)."""
        end = time.monotonic() + timeout
        rx = re.compile(pattern)
        while time.monotonic() < end:
            at = self.pump(0.05)
            found = rx.search(self.text, since)
            if found and at is not None:
                return found, at
            if found:  # already on screen before this call
                return found, time.time_ns()
        raise TimeoutError(f"no {pattern!r} after {since}:\n{self.text[since:][-3000:]}")

    def send(self, line):
        os.write(self.fd, (line + "\r").encode())

    def rss_kb(self):
        status = Path(f"/proc/{self.pid}/status").read_text()
        return int(re.search(r"VmRSS:\s+(\d+)", status).group(1))

    def close(self):
        self.send(":quit")
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            if os.waitpid(self.pid, os.WNOHANG)[0]:
                return
            self.pump(0.05)
        os.kill(self.pid, 9)
        os.waitpid(self.pid, 0)


def write(path, body):
    path.write_text(body, encoding="utf-8")


def trace_lines(path):
    return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []


def split(lines, sample):
    """The trace of one sample: phase sums, counts and superseded rounds."""
    t0, t1 = sample["first"] // 1000, sample["next"] // 1000
    mine = [l for l in lines if t0 <= l["t"] < t1]
    rounds, cur = [], None
    for l in mine:
        if l["ev"] == "detected":
            cur = []
            rounds.append(cur)
        if cur is not None:
            cur.append(l)
    row = {p: 0.0 for p in PHASES}
    for l in mine:
        if l["ev"] == "phase" and l["name"] in row:
            row[l["name"]] += l["us"] / 1000
    printed = [l["t"] for l in mine if l["ev"] == "printed"]
    detected = [l["t"] for l in mine if l["ev"] == "detected"]
    quiet = [l for l in mine if l["ev"] == "quiescent"]
    old = [l for r in rounds[:-1] for l in r]
    row.update(
        detect=(detected[0] - t0) / 1000 if detected else None,
        deliver=(sample["seen"] // 1000 - printed[-1]) / 1000 if printed else None,
        reloads=sum(l["ev"] == "reloaded" for l in mine),
        accepted=sum(l["ev"] == "reloaded" and l["outcome"] == "hot-swapped" for l in mine),
        checks=sum(l["ev"] == "phase" and l["name"] in ("check", "watch-check") for l in mine),
        runs=sum(l["ev"] == "phase" and l["name"] == "watch-run" for l in mine),
        carried=sum(l["ev"] == "watch" and l["refresh"] == "carry" for l in mine),
        tiers="|".join(sorted({l["tier"] for l in mine if l.get("name") == "watch-run"})),
        superseded_reloads=max(len(rounds) - 1, 0),
        superseded_ms=sum(l["us"] for l in old if l["ev"] == "phase") / 1000,
        superseded_runs=sum(l.get("name") == "watch-run" for l in old),
    )
    for key in ("live_heap_slots", "live_heap_bytes", "functions", "retired_functions"):
        row[key] = quiet[-1][key] if quiet else None
    return {k: round(v, 3) if isinstance(v, float) else v for k, v in row.items()}


def run_session(flick, watches, cache, args, std_version):
    proj = Path(tempfile.mkdtemp(prefix="flick-watch-latency-"))
    try:
        src = proj / "src/App"
        src.mkdir(parents=True)
        manifest = f'schema-version = 1\n\n[project]\nkind = "lib"\nsource-dir = "src"\n\n[dependencies]\nstd = "{std_version}"\n'
        write(proj / "flick.toml", manifest)
        k, fee = 1, 5
        write(src / "Calc.fl", CALC.format(k=k))
        write(src / "Cart.fl", CART)
        write(src / "Shop.fl", SHOP.format(k=fee))
        trace = proj / "trace.jsonl"
        env = dict(os.environ, TERM="xterm-256color", XDG_CACHE_HOME=str(cache),
                   FLICK_DATA_DIR=str(proj / ".data"), FLICK_CONFIG_DIR=str(proj / ".config"),
                   FLICK_STD_PATH=str(ROOT / "packages/std"), FLICK_REPL_WATCH_TRACE=str(trace))
        s = Session(flick, proj, env)
        found, ready = s.wait_for(r"flick>", 0)
        setup = {"startup_ms": ms(ready - s.spawned)}
        mark, started = found.end(), time.time_ns()
        for i in range(1, watches + 1):
            s.send(f":watch App.Cart.quote {i}")
            found, at = s.wait_for(rf"#{i} App\.Cart\.quote {i} = {quote(i, k)} : Int \(rev 1\)", mark)
            mark = found.end()
        setup["watch_setup_ms"] = ms(at - started)
        rev, samples = 1, []

        rng = random.Random(args.seed + watches)

        def save(path, body, gap=None):
            # a random pause spans 400 ms, a whole period of both the watcher's
            # 80 ms poll and the editor's 100 ms redraw, so saves do not phase-lock
            time.sleep(rng.uniform(0.3, 0.7) if gap is None else gap)
            started = time.time_ns()  # the watcher can poll mid-write, so time from its start
            write(path, body)
            return started

        def settle_and_record(kind, n, saved, needle, first=None):
            nonlocal mark, rev
            found, seen = s.wait_for(needle, mark)
            mark = found.end()
            rev = int(found.group("rev"))
            time.sleep(0.15)  # let the watcher finish its trace before the next save
            s.pump(0)
            samples.append(dict(scenario=kind, n=n, first=first or saved, saved=saved, seen=seen,
                                rev=rev, total=ms(seen - saved), rss_kb=s.rss_kb()))

        last = rf"#{watches} App\.Cart\.quote {watches} = {{v}} : Int \(rev (?P<rev>\d+)"
        for n in range(args.samples):
            k += 1
            saved = save(src / "Calc.fl", CALC.format(k=k))
            settle_and_record("dependent", n, saved, last.format(v=quote(watches, k)))
        for n in range(args.samples):
            fee += 1
            saved = save(src / "Shop.fl", SHOP.format(k=fee))
            settle_and_record("unrelated", n, saved, last.format(v=quote(watches, k)) + ", carried")
        for gap in (0.04, 0.3):
            for n in range(args.bursts):
                # timed from the last save of the burst
                for i in range(args.burst_saves):
                    k += 1
                    saved = save(src / "Calc.fl", CALC.format(k=k), gap if i else None)
                    first = saved if i == 0 else first
                settle_and_record(f"burst-{int(gap * 1000)}ms", n, saved,
                                  last.format(v=quote(watches, k)), first)
        # which tier each measuring command ran: Engine counters mean the Engine ran
        tiers = {}
        for cmd, pat in ((":time", r"wall: [^\n]*"), (":alloc", r"allocations: [^\n]*"),
                         (":profile", r"profile: [^\n]*")):
            s.send(f"{cmd} App.Cart.quote 3")
            found, _ = s.wait_for(pat, mark)
            mark, tiers[cmd] = found.end(), found.group(0).strip()
        shown = [re.findall(rf"#{i} App\.Cart\.quote {i} = (\d+ : Int) \(rev (\d+)", s.text)[-1]
                 for i in range(1, watches + 1)]
        s.close()
        lines = trace_lines(trace)
        for a, b in zip(samples, samples[1:] + [{"first": time.time_ns()}]):
            a["next"] = b["first"]
        hidden = ("first", "saved", "seen", "next")
        rows = [{**{key: v for key, v in x.items() if key not in hidden}, **split(lines, x)}
                for x in samples]
        evals = [a for i in range(1, watches + 1) for a in ("--eval", f"App.Cart.quote {i}")]
        del env["FLICK_REPL_WATCH_TRACE"]
        out = subprocess.run([flick, "repl", "--color", "never", *evals], cwd=proj, env=env,
                             capture_output=True, text=True, timeout=300).stdout
        fresh = re.findall(r"^(-?\d+ : Int)$", out, re.M)
        accepted = sum(l["ev"] == "reloaded" and l["outcome"] == "hot-swapped" for l in lines)
        setup.update(
            fresh_values_match=[v for v, _ in shown] == fresh,
            revision_matches=all(int(r) == 1 + accepted for _, r in shown) and rev == 1 + accepted,
            final_revision=rev, accepted_reloads=accepted, **tiers)
        return setup, rows
    finally:
        shutil.rmtree(proj, ignore_errors=True)


def pct(xs, p):
    """Nearest-rank percentile."""
    xs = sorted(x for x in xs if x is not None)
    return xs[max(0, -(-len(xs) * p // 100) - 1)] if xs else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("flick")
    ap.add_argument("--samples", type=int, default=20)
    ap.add_argument("--bursts", type=int, default=5)
    ap.add_argument("--burst-saves", type=int, default=5)
    ap.add_argument("--watches", default="1,20")
    ap.add_argument("--seed", type=int, default=1534)
    ap.add_argument("--out", default=str(ROOT / "target/watch-latency"))
    args = ap.parse_args()
    flick = str(Path(args.flick).resolve())
    version = subprocess.run([flick, "--version"], capture_output=True, text=True).stdout.split()[-1]
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    caches = Path(tempfile.mkdtemp(prefix="flick-watch-cache-"))
    cpu = re.search(r"model name\s*: (.*)", Path("/proc/cpuinfo").read_text())
    host = {"os": platform.platform(), "cpu": cpu and cpu.group(1), "machine": platform.machine(),
            "cpus": os.cpu_count(), "loadavg_start": os.getloadavg(), "flick": version,
            "commit": subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT,
                                     capture_output=True, text=True).stdout.strip(),
            "profile": "release" if "/release/" in flick else "debug", "seed": args.seed,
            "sessions": []}
    try:
        for watches in map(int, args.watches.split(",")):
            for cache in ("cold", "warm"):
                # cold: an empty cache; warm: the one the cold session filled
                setup, rows = run_session(flick, watches, caches / f"w{watches}", args, version)
                host["sessions"].append({"watches": watches, "cache": cache, **setup})
                name = out / f"w{watches}-{cache}.csv"
                with name.open("w", newline="") as f:
                    w = csv.DictWriter(f, fieldnames=list(rows[0]))
                    w.writeheader()
                    w.writerows(rows)
                print(f"\n{watches} watch(es), {cache} cache: {json.dumps(setup)}")
                for kind in dict.fromkeys(r["scenario"] for r in rows):
                    sel = [r for r in rows if r["scenario"] == kind]
                    cols = ["total", "detect", "debounce", "check", "lower", "prepare", "watch-check",
                            "watch-lower", "watch-run", "deliver", "runs", "superseded_reloads",
                            "superseded_ms"]
                    print(f"  {kind:14} n={len(sel):3} " + "  ".join(
                        f"{c} {pct([r[c] for r in sel], 50)}/{pct([r[c] for r in sel], 95)}"
                        for c in cols))
    finally:
        shutil.rmtree(caches, ignore_errors=True)
    host["loadavg_end"] = os.getloadavg()
    (out / "sessions.json").write_text(json.dumps(host, indent=2) + "\n")
    print(f"\nwrote {out}")


if __name__ == "__main__":
    main()
