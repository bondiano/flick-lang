#!/usr/bin/env python3
"""CLI and PTY verification harness for the Flick native REPL (`flick repl`).

Zero external dependencies (Python 3 stdlib only). Supports:
  - doctor: verify binary, stdlib, Node/Go runtimes, backend components, and basic eval
  - eval:   run `flick repl --eval ...` non-interactively with isolated config/data dirs
  - pipe:   feed a multi-line script over stdin (non-TTY)
  - pty:    drive an interactive reedline TTY session via a real PTY with scripted actions
  - cleanup: remove temporary scratch directories created by this harness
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
import sys
import tempfile
import termios
import time
from pathlib import Path
from typing import Any

ANSI_RE = re.compile(
    r"\x1b(?:"
    r"\[[0-?]*[ -/]*[@-~]"  # CSI
    r"|\][^\x07\x1b]*(?:\x07|\x1b\\)"  # OSC
    r"|[PX^_][^\x1b]*\x1b\\"  # DCS/SOS/PM/APC
    r"|[@-Z\\-_]"  # 2-byte ESC
    r")"
)

SCRATCH_PREFIX = "verify-flick-repl-cli-"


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
    env_bin = os.environ.get("FLICK_BIN")
    if env_bin:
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
    searched = ", ".join(str(p) for p in candidates)
    raise SystemExit(
        f"error: no executable `flick` binary found (checked: {searched}). "
        "Build with: FLICK_STD_PATH=$PWD/packages/std cargo build -p flick --profile e2e --bin flick"
    )


def strip_ansi(text: str) -> str:
    cleaned = ANSI_RE.sub("", text)
    cleaned = cleaned.replace("\r\n", "\n").replace("\r", "\n")
    return cleaned


def decode_escapes(text: str) -> bytes:
    """Decode common escape sequences like \\r, \\n, \\t, \\x03, \\x1b."""
    out = bytearray()
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "\\" and i + 1 < n:
            nxt = text[i + 1]
            if nxt == "r":
                out.append(0x0D)
                i += 2
                continue
            if nxt == "n":
                out.append(0x0A)
                i += 2
                continue
            if nxt == "t":
                out.append(0x09)
                i += 2
                continue
            if nxt == "e":
                out.append(0x1B)
                i += 2
                continue
            if nxt == "\\":
                out.append(ord("\\"))
                i += 2
                continue
            if nxt == "x" and i + 3 < n:
                hex_part = text[i + 2 : i + 4]
                if all(c in "0123456789abcdefABCDEF" for c in hex_part):
                    out.append(int(hex_part, 16))
                    i += 4
                    continue
        out.extend(ch.encode("utf-8"))
        i += 1
    return bytes(out)


def build_env(
    repo: Path,
    *,
    data_dir: Path,
    config_dir: Path,
    no_color: bool = False,
    term: str | None = None,
    extra_env: list[str] | None = None,
) -> dict[str, str]:
    env = os.environ.copy()
    env.setdefault("FLICK_STD_PATH", str(repo / "packages" / "std"))
    env["FLICK_DATA_DIR"] = str(data_dir)
    env["XDG_CONFIG_HOME"] = str(config_dir)
    if no_color:
        env["NO_COLOR"] = "1"
    else:
        env.pop("NO_COLOR", None)
    if term is not None:
        env["TERM"] = term
    for item in extra_env or []:
        if "=" not in item:
            raise SystemExit(f"error: --env expects KEY=VALUE, got {item!r}")
        k, v = item.split("=", 1)
        env[k] = v
    return env


def set_winsize(fd: int, cols: int, rows: int) -> None:
    packed = struct.pack("HHHH", rows, cols, 0, 0)
    fcntl.ioctl(fd, termios.TIOCSWINSZ, packed)


def write_evidence(path_str: str | None, payload: dict[str, Any]) -> None:
    if not path_str:
        return
    path = Path(path_str)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.suffix == ".json":
        path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    else:
        lines: list[str] = []
        for k, v in payload.items():
            if isinstance(v, str):
                lines.append(f"=== {k} ===\n{v}\n")
            else:
                lines.append(f"=== {k} ===\n{json.dumps(v, indent=2, ensure_ascii=False)}\n")
        path.write_text("\n".join(lines), encoding="utf-8")


def build_common_repl_args(args: argparse.Namespace) -> list[str]:
    cmd: list[str] = []
    if getattr(args, "diagnostics", None):
        cmd.extend(["--diagnostics", args.diagnostics])
    cmd.append("repl")
    if getattr(args, "target", None):
        cmd.extend(["--target", args.target])
    if getattr(args, "project", None):
        cmd.extend(["--project", args.project])
    if getattr(args, "timeout_ms", None) is not None:
        cmd.extend(["--timeout", str(args.timeout_ms)])
    if getattr(args, "keep_going", False):
        cmd.append("--keep-going")
    if getattr(args, "vm_tier", None):
        cmd.extend(["--vm-tier", args.vm_tier])
    if getattr(args, "extra_args", None):
        cmd.extend(args.extra_args)
    return cmd


def cmd_doctor(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    checks: list[dict[str, Any]] = []
    failed = False

    def record(name: str, ok: bool, detail: str) -> None:
        nonlocal failed
        checks.append({"check": name, "ok": ok, "detail": detail})
        if not ok:
            failed = True

    try:
        flick_bin = resolve_flick_bin(repo, args.flick_bin)
        record("flick_bin", True, str(flick_bin))
    except SystemExit as exc:
        record("flick_bin", False, str(exc))
        flick_bin = None

    std_path = Path(os.environ.get("FLICK_STD_PATH", str(repo / "packages" / "std")))
    record("std_path", std_path.is_dir(), str(std_path))

    for tool in ("node", "go"):
        found = shutil.which(tool)
        record(f"tool_{tool}", found is not None, found or "not found on PATH")

    for backend in ("js", "go"):
        wasm = repo / "backends" / backend / "package" / "component.wasm"
        record(f"backend_{backend}_wasm", wasm.is_file(), str(wasm))

    if flick_bin is not None:
        with tempfile.TemporaryDirectory(prefix=SCRATCH_PREFIX) as tmp:
            tmp_path = Path(tmp)
            env = build_env(repo, data_dir=tmp_path / "data", config_dir=tmp_path / "cfg", no_color=True)
            t0 = time.monotonic()
            proc = subprocess.run(
                [str(flick_bin), "repl", "--eval", "1 + 2"],
                cwd=str(repo),
                env=env,
                capture_output=True,
                text=True,
                timeout=30,
            )
            dt_ms = round((time.monotonic() - t0) * 1000, 1)
            ok = proc.returncode == 0 and "3 : Int" in proc.stdout
            record(
                "smoke_vm_eval",
                ok,
                f"rc={proc.returncode} ({dt_ms}ms) stdout={proc.stdout.strip()!r} stderr={proc.stderr.strip()!r}",
            )

            # Check PTY allocation works in this environment.
            try:
                master, slave = pty.openpty()
                os.close(master)
                os.close(slave)
                record("pty_support", True, "pty.openpty() succeeded")
            except OSError as exc:
                record("pty_support", False, str(exc))

    result = {"ok": not failed, "repo": str(repo), "checks": checks}
    write_evidence(args.evidence, result)
    print(json.dumps(result, indent=2, ensure_ascii=False))
    return 0 if not failed else 1


def cmd_eval(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    flick_bin = resolve_flick_bin(repo, args.flick_bin)
    owns_tmp = args.data_dir is None
    tmp_dir = Path(tempfile.mkdtemp(prefix=SCRATCH_PREFIX)) if owns_tmp else None
    try:
        data_dir = Path(args.data_dir) if args.data_dir else (tmp_dir / "data")
        config_dir = Path(args.config_dir) if args.config_dir else (data_dir / "config")
        data_dir.mkdir(parents=True, exist_ok=True)
        config_dir.mkdir(parents=True, exist_ok=True)
        env = build_env(
            repo,
            data_dir=data_dir,
            config_dir=config_dir,
            no_color=args.no_color,
            extra_env=args.env,
        )
        cmd = [str(flick_bin), *build_common_repl_args(args)]
        for phrase in args.phrases:
            cmd.extend(["--eval", phrase])
        cwd = args.cwd or str(repo)
        t0 = time.monotonic()
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            timeout=args.wall_timeout,
        )
        dt_ms = round((time.monotonic() - t0) * 1000, 1)
        payload = {
            "command": cmd,
            "cwd": cwd,
            "returncode": proc.returncode,
            "elapsed_ms": dt_ms,
            "stdout": proc.stdout,
            "stderr": proc.stderr,
        }
        write_evidence(args.evidence, payload)
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0
    finally:
        if owns_tmp and tmp_dir and not args.keep_tmp:
            shutil.rmtree(tmp_dir, ignore_errors=True)


def cmd_pipe(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    flick_bin = resolve_flick_bin(repo, args.flick_bin)
    owns_tmp = args.data_dir is None
    tmp_dir = Path(tempfile.mkdtemp(prefix=SCRATCH_PREFIX)) if owns_tmp else None
    try:
        data_dir = Path(args.data_dir) if args.data_dir else (tmp_dir / "data")
        config_dir = Path(args.config_dir) if args.config_dir else (data_dir / "config")
        data_dir.mkdir(parents=True, exist_ok=True)
        config_dir.mkdir(parents=True, exist_ok=True)
        env = build_env(
            repo,
            data_dir=data_dir,
            config_dir=config_dir,
            no_color=args.no_color,
            extra_env=args.env,
        )
        if args.input_file:
            stdin_text = Path(args.input_file).read_text(encoding="utf-8")
        elif args.input is not None:
            stdin_text = args.input
        else:
            stdin_text = sys.stdin.read()
        cmd = [str(flick_bin), *build_common_repl_args(args)]
        cwd = args.cwd or str(repo)
        t0 = time.monotonic()
        proc = subprocess.run(
            cmd,
            input=stdin_text,
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            timeout=args.wall_timeout,
        )
        dt_ms = round((time.monotonic() - t0) * 1000, 1)
        payload = {
            "command": cmd,
            "cwd": cwd,
            "stdin": stdin_text,
            "returncode": proc.returncode,
            "elapsed_ms": dt_ms,
            "stdout": proc.stdout,
            "stderr": proc.stderr,
        }
        write_evidence(args.evidence, payload)
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0
    finally:
        if owns_tmp and tmp_dir and not args.keep_tmp:
            shutil.rmtree(tmp_dir, ignore_errors=True)


def read_pty_available(master_fd: int, timeout_s: float) -> bytes:
    chunks: list[bytes] = []
    deadline = time.monotonic() + timeout_s
    while True:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            break
        rlist, _, _ = select.select([master_fd], [], [], min(remaining, 0.05))
        if not rlist:
            if chunks:
                break
            continue
        try:
            data = os.read(master_fd, 65536)
        except OSError:
            break
        if not data:
            break
        chunks.append(data)
        # Drain immediately available follow-up bytes without long delay.
        deadline = min(deadline, time.monotonic() + 0.03)
    return b"".join(chunks)


def cmd_pty(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    flick_bin = resolve_flick_bin(repo, args.flick_bin)
    if args.script_file:
        actions: list[dict[str, Any]] = json.loads(Path(args.script_file).read_text(encoding="utf-8"))
    elif args.script_json:
        actions = json.loads(args.script_json)
    else:
        raise SystemExit("error: pty requires --script-file or --script-json")

    owns_tmp = args.data_dir is None
    tmp_dir = Path(tempfile.mkdtemp(prefix=SCRATCH_PREFIX)) if owns_tmp else None
    master_fd: int | None = None
    proc: subprocess.Popen[bytes] | None = None
    try:
        data_dir = Path(args.data_dir) if args.data_dir else (tmp_dir / "data")
        config_dir = Path(args.config_dir) if args.config_dir else (data_dir / "config")
        data_dir.mkdir(parents=True, exist_ok=True)
        config_dir.mkdir(parents=True, exist_ok=True)
        env = build_env(
            repo,
            data_dir=data_dir,
            config_dir=config_dir,
            no_color=args.no_color,
            term=args.term,
            extra_env=args.env,
        )
        cmd = [str(flick_bin), *build_common_repl_args(args)]
        cwd = args.cwd or str(repo)

        master_fd, slave_fd = pty.openpty()
        set_winsize(slave_fd, args.cols, args.rows)

        def preexec() -> None:
            os.setsid()
            fcntl.ioctl(slave_fd, termios.TIOCSCTTY, 0)

        proc = subprocess.Popen(
            cmd,
            cwd=cwd,
            env=env,
            stdin=slave_fd,
            stdout=slave_fd,
            stderr=slave_fd,
            preexec_fn=preexec,
            close_fds=True,
        )
        os.close(slave_fd)

        raw_log = bytearray()
        cursor = 0
        snapshots: list[dict[str, Any]] = []
        step_results: list[dict[str, Any]] = []

        def pump_until(pattern: str | None, timeout_s: float, from_cursor: bool = True) -> bool:
            regex = re.compile(pattern, re.DOTALL) if pattern else None
            deadline = time.monotonic() + timeout_s
            while time.monotonic() < deadline:
                chunk = read_pty_available(master_fd, min(0.1, max(0.01, deadline - time.monotonic())))
                if chunk:
                    raw_log.extend(chunk)
                    # Answer cursor-position query (DSR ESC[6n) so crossterm/reedline never stalls.
                    if b"\x1b[6n" in chunk:
                        try:
                            os.write(master_fd, b"\x1b[1;1R")
                        except OSError:
                            pass
                text = strip_ansi(raw_log[cursor if from_cursor else 0 :].decode("utf-8", errors="replace"))
                if regex is not None and regex.search(text):
                    return True
                if proc.poll() is not None and not chunk:
                    return regex is None or bool(regex.search(text))
            text = strip_ansi(raw_log[cursor if from_cursor else 0 :].decode("utf-8", errors="replace"))
            return regex is None or bool(regex.search(text))

        t0 = time.monotonic()
        for idx, act in enumerate(actions):
            op = act.get("op")
            if op == "wait":
                pat = act["pattern"]
                to = float(act.get("timeout", args.step_timeout))
                from_cur = bool(act.get("from_cursor", True))
                matched = pump_until(pat, to, from_cursor=from_cur)
                step_results.append({"step": idx, "op": op, "pattern": pat, "matched": matched})
                if not matched and act.get("fatal", False):
                    break
            elif op == "mark":
                cursor = len(raw_log)
                step_results.append({"step": idx, "op": op, "offset": cursor})
            elif op == "send":
                raw = decode_escapes(act["text"])
                if act.get("mark", True):
                    cursor = len(raw_log)
                os.write(master_fd, raw)
                step_results.append({"step": idx, "op": op, "bytes": len(raw)})
            elif op == "send_raw":
                raw = act["text"].encode("utf-8")
                if act.get("mark", True):
                    cursor = len(raw_log)
                os.write(master_fd, raw)
                step_results.append({"step": idx, "op": op, "bytes": len(raw)})
            elif op == "sleep":
                ms = float(act.get("ms", 100))
                pump_until(None, ms / 1000.0)
                step_results.append({"step": idx, "op": op, "ms": ms})
            elif op == "resize":
                cols = int(act["cols"])
                rows = int(act["rows"])
                set_winsize(master_fd, cols, rows)
                os.killpg(proc.pid, signal.SIGWINCH)
                step_results.append({"step": idx, "op": op, "cols": cols, "rows": rows})
            elif op == "signal":
                sig_name = act.get("name", "INT").upper()
                sig = getattr(signal, f"SIG{sig_name}")
                os.killpg(proc.pid, sig)
                step_results.append({"step": idx, "op": op, "signal": sig_name})
            elif op == "snapshot":
                label = act.get("label", f"snap-{idx}")
                delta = strip_ansi(raw_log[cursor:].decode("utf-8", errors="replace"))
                snapshots.append({"label": label, "delta": delta})
                step_results.append({"step": idx, "op": op, "label": label})
            else:
                raise SystemExit(f"error: unknown pty action op {op!r}")

        # Drain briefly and close cleanly if still running.
        pump_until(None, 0.25)
        if proc.poll() is None:
            try:
                os.write(master_fd, b"\x03\r:q\r")
            except OSError:
                pass
            deadline = time.monotonic() + 3.0
            while proc.poll() is None and time.monotonic() < deadline:
                pump_until(None, 0.1)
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

        dt_ms = round((time.monotonic() - t0) * 1000, 1)
        raw_text = raw_log.decode("utf-8", errors="replace")
        clean_text = strip_ansi(raw_text)
        payload = {
            "command": cmd,
            "cwd": cwd,
            "cols": args.cols,
            "rows": args.rows,
            "returncode": proc.returncode,
            "elapsed_ms": dt_ms,
            "steps": step_results,
            "snapshots": snapshots,
            "clean_output": clean_text,
            "raw_ansi_len": len(raw_text),
        }
        write_evidence(args.evidence, payload)
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0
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
        if owns_tmp and tmp_dir and not args.keep_tmp:
            shutil.rmtree(tmp_dir, ignore_errors=True)


def cmd_cleanup(_args: argparse.Namespace) -> int:
    tmp_root = Path(tempfile.gettempdir())
    removed: list[str] = []
    for entry in tmp_root.glob(f"{SCRATCH_PREFIX}*"):
        if entry.is_dir():
            shutil.rmtree(entry, ignore_errors=True)
            removed.append(str(entry))
    print(json.dumps({"removed_temp_dirs": removed}, indent=2))
    return 0


def add_common_flags(p: argparse.ArgumentParser) -> None:
    p.add_argument("--flick-bin", default=None, help="Path to flick binary")
    p.add_argument("--target", default=None, help="REPL target backend (vm, js, go)")
    p.add_argument("--project", default=None, help="Explicit --project path")
    p.add_argument("--timeout-ms", type=int, default=None, help="REPL --timeout value in ms")
    p.add_argument("--keep-going", action="store_true", help="Pass --keep-going")
    p.add_argument("--vm-tier", default=None, help="Pass --vm-tier")
    p.add_argument("--diagnostics", default=None, help="Global --diagnostics (human|json)")
    p.add_argument("--cwd", default=None, help="Working directory for flick")
    p.add_argument("--data-dir", default=None, help="Persistent FLICK_DATA_DIR (reuse across runs)")
    p.add_argument("--config-dir", default=None, help="Persistent XDG_CONFIG_HOME")
    p.add_argument("--no-color", action="store_true", help="Set NO_COLOR=1")
    p.add_argument("--env", action="append", default=[], help="Extra KEY=VALUE env var")
    p.add_argument("--keep-tmp", action="store_true", help="Do not delete auto-created temp dir")
    p.add_argument("--evidence", default=None, help="Write JSON or text proof artifact to path")
    p.add_argument("--extra-arg", dest="extra_args", action="append", default=[], help="Extra CLI arg")


def main() -> int:
    parser = argparse.ArgumentParser(description="Flick CLI/PTY REPL verification harness")
    sub = parser.add_subparsers(dest="subcmd", required=True)

    p_doc = sub.add_parser("doctor", help="Run REPL CLI readiness health checks")
    p_doc.add_argument("--flick-bin", default=None)
    p_doc.add_argument("--evidence", default=None)
    p_doc.set_defaults(func=cmd_doctor)

    p_eval = sub.add_parser("eval", help="Run `flick repl --eval ...`")
    add_common_flags(p_eval)
    p_eval.add_argument("--wall-timeout", type=float, default=60.0)
    p_eval.add_argument("phrases", nargs="+", help="Phrases passed via repeated --eval")
    p_eval.set_defaults(func=cmd_eval)

    p_pipe = sub.add_parser("pipe", help="Run `flick repl` with piped stdin")
    add_common_flags(p_pipe)
    p_pipe.add_argument("--wall-timeout", type=float, default=60.0)
    p_pipe.add_argument("--input", default=None, help="Inline stdin text")
    p_pipe.add_argument("--input-file", default=None, help="Read stdin from file")
    p_pipe.set_defaults(func=cmd_pipe)

    p_pty = sub.add_parser("pty", help="Drive interactive TTY `flick repl` over a real PTY")
    add_common_flags(p_pty)
    p_pty.add_argument("--cols", type=int, default=100)
    p_pty.add_argument("--rows", type=int, default=30)
    p_pty.add_argument("--term", default="xterm-256color")
    p_pty.add_argument("--step-timeout", type=float, default=15.0)
    p_pty.add_argument("--script-file", default=None, help="JSON file of PTY actions")
    p_pty.add_argument("--script-json", default=None, help="Inline JSON array of PTY actions")
    p_pty.set_defaults(func=cmd_pty)

    p_clean = sub.add_parser("cleanup", help="Remove temporary scratch directories")
    p_clean.set_defaults(func=cmd_cleanup)

    args = parser.parse_args()
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
