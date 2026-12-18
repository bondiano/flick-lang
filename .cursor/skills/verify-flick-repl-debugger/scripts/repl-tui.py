#!/usr/bin/env python3
"""PTY + VT100 screen-buffer verification harness for Flick REPL TUI & debugger.

Drives interactive full-screen views (`:tui`, `:bc`, `:debug <expr>`, `:tui <expr>`)
and CLI breakpoint stepping (`:break`, `:step`, `:next`, `:finish`, `:stack`, `:frame`,
`:locals`, `:abort`) over a real Linux PTY while maintaining a primary + alternate
VT100 screen grid so every frame can be asserted and saved as proof.
"""

from __future__ import annotations

import argparse
import fcntl
import json
import os
import pty
import re
import select
import shutil
import signal
import struct
import subprocess
import tempfile
import termios
import time
from pathlib import Path
from typing import Any

SCRATCH_PREFIX = "verify-flick-repl-dbg-"

KEY_MAP: dict[str, bytes] = {
    "enter": b"\r",
    "tab": b"\t",
    "shift-tab": b"\x1b[Z",
    "backtab": b"\x1b[Z",
    "esc": b"\x1b",
    "backspace": b"\x7f",
    "space": b" ",
    "up": b"\x1b[A",
    "down": b"\x1b[B",
    "right": b"\x1b[C",
    "left": b"\x1b[D",
    "home": b"\x1b[H",
    "end": b"\x1b[F",
    "pgup": b"\x1b[5~",
    "pgdn": b"\x1b[6~",
    "ctrl-c": b"\x03",
    "ctrl-d": b"\x04",
    "ctrl-l": b"\x0c",
    "ctrl-r": b"\x12",
    "alt-enter": b"\x1b\r",
}


class ScreenBuffer:
    """Minimal VT100/xterm screen grid tracking primary and alternate buffers."""

    def __init__(self, cols: int, rows: int) -> None:
        self.cols = max(1, cols)
        self.rows = max(1, rows)
        self.primary = self._blank()
        self.alternate = self._blank()
        self.in_alt = False
        self.row = 0
        self.col = 0
        self.saved_pos = (0, 0)
        self._buf = ""

    def _blank(self) -> list[list[str]]:
        return [[" "] * self.cols for _ in range(self.rows)]

    @property
    def grid(self) -> list[list[str]]:
        return self.alternate if self.in_alt else self.primary

    def resize(self, cols: int, rows: int) -> None:
        cols = max(1, cols)
        rows = max(1, rows)
        for name in ("primary", "alternate"):
            old = getattr(self, name)
            new_grid = [[" "] * cols for _ in range(rows)]
            for r in range(min(rows, len(old))):
                for c in range(min(cols, len(old[r]))):
                    new_grid[r][c] = old[r][c]
            setattr(self, name, new_grid)
        self.cols = cols
        self.rows = rows
        self.row = min(self.row, rows - 1)
        self.col = min(self.col, cols - 1)

    def _scroll_up(self) -> None:
        g = self.grid
        g.pop(0)
        g.append([" "] * self.cols)

    def _put_char(self, ch: str) -> None:
        if self.col >= self.cols:
            self.col = 0
            self.row += 1
            if self.row >= self.rows:
                self.row = self.rows - 1
                self._scroll_up()
        self.grid[self.row][self.col] = ch
        self.col += 1

    def feed(self, text: str) -> list[bytes]:
        """Feed decoded UTF-8 terminal output; returns any DSR replies to send back."""
        replies: list[bytes] = []
        s = self._buf + text
        self._buf = ""
        i = 0
        n = len(s)
        while i < n:
            ch = s[i]
            if ch == "\x1b":
                if i + 1 >= n:
                    self._buf = s[i:]
                    break
                nxt = s[i + 1]
                if nxt == "[":
                    # CSI sequence
                    j = i + 2
                    while j < n and not (0x40 <= ord(s[j]) <= 0x7E):
                        j += 1
                    if j >= n:
                        self._buf = s[i:]
                        break
                    params_str = s[i + 2 : j]
                    final = s[j]
                    self._handle_csi(params_str, final, replies)
                    i = j + 1
                    continue
                if nxt == "]":
                    # OSC sequence terminated by BEL or ST
                    bel = s.find("\x07", i + 2)
                    st = s.find("\x1b\\", i + 2)
                    end = -1
                    step = 1
                    if bel != -1 and (st == -1 or bel < st):
                        end = bel
                        step = 1
                    elif st != -1:
                        end = st
                        step = 2
                    if end == -1:
                        self._buf = s[i:]
                        break
                    i = end + step
                    continue
                if nxt in ("(", ")", "*", "+"):
                    if i + 2 >= n:
                        self._buf = s[i:]
                        break
                    i += 3
                    continue
                if nxt == "7":
                    self.saved_pos = (self.row, self.col)
                    i += 2
                    continue
                if nxt == "8":
                    self.row, self.col = self.saved_pos
                    i += 2
                    continue
                # Other 2-byte ESC
                i += 2
                continue
            if ch == "\r":
                self.col = 0
            elif ch == "\n":
                self.row += 1
                if self.row >= self.rows:
                    self.row = self.rows - 1
                    self._scroll_up()
            elif ch == "\b":
                self.col = max(0, self.col - 1)
            elif ch == "\t":
                nxt_tab = ((self.col // 8) + 1) * 8
                self.col = min(self.cols - 1, nxt_tab)
            elif ord(ch) >= 32:
                self._put_char(ch)
            i += 1
        return replies

    def _parse_nums(self, params: str) -> list[int]:
        clean = params.lstrip("?>=!")
        if not clean:
            return []
        out: list[int] = []
        for part in clean.split(";"):
            try:
                out.append(int(part) if part else 0)
            except ValueError:
                out.append(0)
        return out

    def _handle_csi(self, params: str, final: str, replies: list[bytes]) -> None:
        private = params.startswith("?")
        nums = self._parse_nums(params)
        p0 = nums[0] if nums else 0
        p1 = nums[1] if len(nums) > 1 else 0

        if private and final in ("h", "l"):
            enable = final == "h"
            for code in nums:
                if code in (1049, 1047, 47):
                    if enable and not self.in_alt:
                        self.in_alt = True
                        self.alternate = self._blank()
                        self.row = 0
                        self.col = 0
                    elif not enable and self.in_alt:
                        self.in_alt = False
            return

        if final in ("H", "f"):
            self.row = max(0, min(self.rows - 1, (p0 or 1) - 1))
            self.col = max(0, min(self.cols - 1, (p1 or 1) - 1))
        elif final == "A":
            self.row = max(0, self.row - max(1, p0))
        elif final == "B":
            self.row = min(self.rows - 1, self.row + max(1, p0))
        elif final == "C":
            self.col = min(self.cols - 1, self.col + max(1, p0))
        elif final == "D":
            self.col = max(0, self.col - max(1, p0))
        elif final == "G":
            self.col = max(0, min(self.cols - 1, (p0 or 1) - 1))
        elif final == "d":
            self.row = max(0, min(self.rows - 1, (p0 or 1) - 1))
        elif final == "J":
            g = self.grid
            if p0 == 0:
                for c in range(self.col, self.cols):
                    g[self.row][c] = " "
                for r in range(self.row + 1, self.rows):
                    g[r] = [" "] * self.cols
            elif p0 == 1:
                for r in range(0, self.row):
                    g[r] = [" "] * self.cols
                for c in range(0, self.col + 1):
                    g[self.row][c] = " "
            elif p0 in (2, 3):
                for r in range(self.rows):
                    g[r] = [" "] * self.cols
        elif final == "K":
            g = self.grid
            if p0 == 0:
                for c in range(self.col, self.cols):
                    g[self.row][c] = " "
            elif p0 == 1:
                for c in range(0, self.col + 1):
                    g[self.row][c] = " "
            elif p0 == 2:
                g[self.row] = [" "] * self.cols
        elif final == "n" and p0 == 6:
            replies.append(f"\x1b[{self.row + 1};{self.col + 1}R".encode("ascii"))
        elif final == "s":
            self.saved_pos = (self.row, self.col)
        elif final == "u":
            self.row, self.col = self.saved_pos

    def render(self) -> str:
        return "\n".join("".join(line).rstrip() for line in self.grid)


def find_repo_root() -> Path:
    here = Path(__file__).resolve()
    for candidate in [Path.cwd(), *here.parents]:
        if (candidate / "Cargo.toml").is_file() and (candidate / "packages" / "std").is_dir():
            return candidate
    raise SystemExit("error: could not locate flick-lang repository root")


def resolve_flick_bin(repo: Path, explicit: str | None = None) -> Path:
    candidates: list[Path] = []
    if explicit:
        candidates.append(Path(explicit))
    if env_bin := os.environ.get("FLICK_BIN"):
        candidates.append(Path(env_bin))
    candidates.extend(
        [
            repo / "target" / "e2e" / "flick",
            repo / "target" / "release" / "flick",
            repo / "target" / "debug" / "flick",
        ]
    )
    for path in candidates:
        if path.is_file() and os.access(path, os.X_OK):
            return path.resolve()
    raise SystemExit("error: no executable flick binary found")


def set_winsize(fd: int, cols: int, rows: int) -> None:
    fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack("HHHH", rows, cols, 0, 0))


def build_env(repo: Path, tmp: Path, *, no_color: bool, term: str) -> dict[str, str]:
    env = os.environ.copy()
    env.setdefault("FLICK_STD_PATH", str(repo / "packages" / "std"))
    env["FLICK_DATA_DIR"] = str(tmp / "data")
    env["XDG_CONFIG_HOME"] = str(tmp / "config")
    env["TERM"] = term
    if no_color:
        env["NO_COLOR"] = "1"
    else:
        env.pop("NO_COLOR", None)
    return env


def run_session(
    *,
    flick_bin: Path,
    repo: Path,
    actions: list[dict[str, Any]],
    cols: int,
    rows: int,
    term: str,
    no_color: bool,
    step_timeout: float,
    target: str | None = None,
    project: str | None = None,
    cwd: str | None = None,
    extra_args: list[str] | None = None,
) -> dict[str, Any]:
    tmp_dir = Path(tempfile.mkdtemp(prefix=SCRATCH_PREFIX))
    master_fd: int | None = None
    proc: subprocess.Popen[bytes] | None = None
    try:
        env = build_env(repo, tmp_dir, no_color=no_color, term=term)
        cmd = [str(flick_bin), "repl"]
        if target:
            cmd.extend(["--target", target])
        if project:
            cmd.extend(["--project", project])
        if extra_args:
            cmd.extend(extra_args)

        master_fd, slave_fd = pty.openpty()
        set_winsize(slave_fd, cols, rows)

        def preexec() -> None:
            os.setsid()
            fcntl.ioctl(slave_fd, termios.TIOCSCTTY, 0)

        proc = subprocess.Popen(
            cmd,
            cwd=cwd or str(repo),
            env=env,
            stdin=slave_fd,
            stdout=slave_fd,
            stderr=slave_fd,
            preexec_fn=preexec,
            close_fds=True,
        )
        os.close(slave_fd)

        screen = ScreenBuffer(cols, rows)
        frames: list[dict[str, Any]] = []
        steps: list[dict[str, Any]] = []

        def pump(duration_s: float, wait_regex: re.Pattern[str] | None = None) -> bool:
            deadline = time.monotonic() + duration_s
            while True:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    return wait_regex is None or bool(wait_regex.search(screen.render()))
                rlist, _, _ = select.select([master_fd], [], [], min(remaining, 0.04))
                if rlist:
                    try:
                        chunk = os.read(master_fd, 65536)
                    except OSError:
                        chunk = b""
                    if chunk:
                        text = chunk.decode("utf-8", errors="replace")
                        for reply in screen.feed(text):
                            try:
                                os.write(master_fd, reply)
                            except OSError:
                                pass
                if wait_regex is not None and wait_regex.search(screen.render()):
                    # Give ratatui a bounded 80ms beat to finish flushing the frame
                    # (bounded because tachyonfx animations emit frames every ~16ms).
                    drain_end = time.monotonic() + 0.08
                    while time.monotonic() < drain_end:
                        rem = drain_end - time.monotonic()
                        if not select.select([master_fd], [], [], min(0.02, max(0.001, rem)))[0]:
                            break
                        try:
                            chunk = os.read(master_fd, 65536)
                        except OSError:
                            break
                        if not chunk:
                            break
                        for reply in screen.feed(chunk.decode("utf-8", errors="replace")):
                            try:
                                os.write(master_fd, reply)
                            except OSError:
                                pass
                    return True
                if proc.poll() is not None and not rlist:
                    return wait_regex is None or bool(wait_regex.search(screen.render()))

        t0 = time.monotonic()
        for idx, act in enumerate(actions):
            op = act["op"]
            if op == "wait_screen":
                pat = act["pattern"]
                to = float(act.get("timeout", step_timeout))
                matched = pump(to, re.compile(pat, re.DOTALL))
                steps.append({"step": idx, "op": op, "pattern": pat, "matched": matched, "in_alt": screen.in_alt})
                if not matched and act.get("fatal", False):
                    break
            elif op == "type":
                os.write(master_fd, act["text"].encode("utf-8"))
                steps.append({"step": idx, "op": op, "text": act["text"]})
            elif op == "line":
                os.write(master_fd, (act["text"] + "\r").encode("utf-8"))
                steps.append({"step": idx, "op": op, "text": act["text"]})
            elif op == "key":
                name = act["key"].lower()
                raw = KEY_MAP.get(name, act["key"].encode("utf-8"))
                os.write(master_fd, raw)
                steps.append({"step": idx, "op": op, "key": act["key"]})
            elif op == "mouse_click":
                # SGR mouse press + release (1-indexed col, row)
                c = int(act["col"])
                r = int(act["row"])
                btn = int(act.get("button", 0))
                os.write(master_fd, f"\x1b[<{btn};{c};{r}M\x1b[<{btn};{c};{r}m".encode("ascii"))
                steps.append({"step": idx, "op": op, "col": c, "row": r})
            elif op == "sleep":
                pump(float(act.get("ms", 150)) / 1000.0)
                steps.append({"step": idx, "op": op, "ms": act.get("ms", 150)})
            elif op == "resize":
                nc, nr = int(act["cols"]), int(act["rows"])
                screen.resize(nc, nr)
                set_winsize(master_fd, nc, nr)
                os.killpg(proc.pid, signal.SIGWINCH)
                pump(0.15)
                steps.append({"step": idx, "op": op, "cols": nc, "rows": nr})
            elif op == "screen":
                pump(float(act.get("settle_ms", 100)) / 1000.0)
                frames.append(
                    {
                        "label": act.get("label", f"frame-{idx}"),
                        "in_alt": screen.in_alt,
                        "cols": screen.cols,
                        "rows": screen.rows,
                        "cursor": [screen.row, screen.col],
                        "screen": screen.render(),
                    }
                )
                steps.append({"step": idx, "op": op, "label": act.get("label", f"frame-{idx}"), "in_alt": screen.in_alt})
            else:
                raise SystemExit(f"error: unknown op {op!r}")

        pump(0.2)
        if proc.poll() is None:
            try:
                if screen.in_alt:
                    os.write(master_fd, b"q")
                    pump(0.2)
                os.write(master_fd, b"\x03\r:q\r")
            except OSError:
                pass
            deadline = time.monotonic() + 3.0
            while proc.poll() is None and time.monotonic() < deadline:
                pump(0.1)
        if proc.poll() is None:
            try:
                os.killpg(proc.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                proc.wait(timeout=2.0)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                proc.wait(timeout=2.0)

        return {
            "command": cmd,
            "returncode": proc.returncode,
            "elapsed_ms": round((time.monotonic() - t0) * 1000, 1),
            "ended_in_alt": screen.in_alt,
            "steps": steps,
            "frames": frames,
            "final_screen": screen.render(),
        }
    finally:
        if master_fd is not None:
            try:
                os.close(master_fd)
            except OSError:
                pass
        if proc is not None and proc.poll() is None:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        shutil.rmtree(tmp_dir, ignore_errors=True)


def write_evidence(path_str: str | None, payload: dict[str, Any]) -> None:
    if not path_str:
        return
    path = Path(path_str)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.suffix == ".json":
        path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    else:
        parts = [f"returncode={payload.get('returncode')} ended_in_alt={payload.get('ended_in_alt')}"]
        for fr in payload.get("frames", []):
            parts.append(
                f"\n=== FRAME: {fr['label']} (alt={fr['in_alt']}, {fr['cols']}x{fr['rows']}) ===\n{fr['screen']}"
            )
        path.write_text("\n".join(parts) + "\n", encoding="utf-8")


def cmd_doctor(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    flick_bin = resolve_flick_bin(repo, args.flick_bin)
    result = run_session(
        flick_bin=flick_bin,
        repo=repo,
        actions=[
            {"op": "wait_screen", "pattern": r"flick>", "timeout": 15, "fatal": True},
            {"op": "line", "text": ":tui"},
            {"op": "wait_screen", "pattern": r"Inspector", "timeout": 8, "fatal": True},
            {"op": "screen", "label": "doctor_tui"},
            {"op": "key", "key": "q"},
            {"op": "wait_screen", "pattern": r"flick>", "timeout": 5},
            {"op": "screen", "label": "doctor_restored"},
        ],
        cols=100,
        rows=28,
        term="xterm-256color",
        no_color=False,
        step_timeout=10.0,
    )
    ok = (
        result["returncode"] == 0
        and not result["ended_in_alt"]
        and len(result["frames"]) == 2
        and result["frames"][0]["in_alt"] is True
        and "Inspector" in result["frames"][0]["screen"]
        and result["frames"][1]["in_alt"] is False
    )
    out = {"ok": ok, "flick_bin": str(flick_bin), "session": result}
    write_evidence(args.evidence, out)
    print(json.dumps(out, indent=2, ensure_ascii=False))
    return 0 if ok else 1


def cmd_run(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    flick_bin = resolve_flick_bin(repo, args.flick_bin)
    if args.script_file:
        actions = json.loads(Path(args.script_file).read_text(encoding="utf-8"))
    elif args.script_json:
        actions = json.loads(args.script_json)
    else:
        raise SystemExit("error: run requires --script-file or --script-json")
    result = run_session(
        flick_bin=flick_bin,
        repo=repo,
        actions=actions,
        cols=args.cols,
        rows=args.rows,
        term=args.term,
        no_color=args.no_color,
        step_timeout=args.step_timeout,
        target=args.target,
        project=args.project,
        cwd=args.cwd,
        extra_args=args.extra_args,
    )
    write_evidence(args.evidence, result)
    print(json.dumps(result, indent=2, ensure_ascii=False))
    return 0


def cmd_cleanup(_args: argparse.Namespace) -> int:
    removed: list[str] = []
    for entry in Path(tempfile.gettempdir()).glob(f"{SCRATCH_PREFIX}*"):
        if entry.is_dir():
            shutil.rmtree(entry, ignore_errors=True)
            removed.append(str(entry))
    print(json.dumps({"removed_temp_dirs": removed}, indent=2))
    return 0


def main() -> int:
    p = argparse.ArgumentParser(description="Flick REPL TUI & debugger verification harness")
    sub = p.add_subparsers(dest="subcmd", required=True)

    p_doc = sub.add_parser("doctor")
    p_doc.add_argument("--flick-bin", default=None)
    p_doc.add_argument("--evidence", default=None)
    p_doc.set_defaults(func=cmd_doctor)

    p_run = sub.add_parser("run")
    p_run.add_argument("--flick-bin", default=None)
    p_run.add_argument("--target", default=None)
    p_run.add_argument("--project", default=None)
    p_run.add_argument("--cwd", default=None)
    p_run.add_argument("--cols", type=int, default=100)
    p_run.add_argument("--rows", type=int, default=30)
    p_run.add_argument("--term", default="xterm-256color")
    p_run.add_argument("--no-color", action="store_true")
    p_run.add_argument("--step-timeout", type=float, default=15.0)
    p_run.add_argument("--script-file", default=None)
    p_run.add_argument("--script-json", default=None)
    p_run.add_argument("--evidence", default=None)
    p_run.add_argument("--extra-arg", dest="extra_args", action="append", default=[])
    p_run.set_defaults(func=cmd_run)

    p_clean = sub.add_parser("cleanup")
    p_clean.set_defaults(func=cmd_cleanup)

    args = p.parse_args()
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
