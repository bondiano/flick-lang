#!/usr/bin/env python3
"""JSON-RPC, project/reload/watch, persistence, and live-attach harness for Flick REPL.

Zero external dependencies (Python 3 stdlib only). Speaks the exact
`Content-Length: <bytes>\r\n\r\n<json>` framing used by `flick repl --listen`
and `flick run --target vm --attach`.
"""

from __future__ import annotations

import argparse
import json
import os
import select
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

SCRATCH_PREFIX = "verify-flick-repl-sess-"
PID_REGISTRY = Path(tempfile.gettempdir()) / "verify-flick-repl-sess-pids.json"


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


def build_env(repo: Path, data_dir: Path, extra_env: list[str] | None = None) -> dict[str, str]:
    env = os.environ.copy()
    env.setdefault("FLICK_STD_PATH", str(repo / "packages" / "std"))
    env["FLICK_DATA_DIR"] = str(data_dir)
    env["XDG_CONFIG_HOME"] = str(data_dir / "config")
    env["NO_COLOR"] = "1"
    for item in extra_env or []:
        k, v = item.split("=", 1)
        env[k] = v
    return env


def encode_frame(obj: Any) -> bytes:
    body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body


def read_frame_fd(fd: int, buf: bytearray, timeout_s: float) -> dict[str, Any] | None:
    deadline = time.monotonic() + timeout_s
    while True:
        sep = buf.find(b"\r\n\r\n")
        sep_len = 4
        if sep == -1:
            sep = buf.find(b"\n\n")
            sep_len = 2
        if sep != -1:
            hdr_text = buf[:sep].decode("ascii", errors="replace")
            content_length = 0
            for line in hdr_text.splitlines():
                if ":" in line:
                    k, v = line.split(":", 1)
                    if k.strip().lower() == "content-length":
                        content_length = int(v.strip())
            total = sep + sep_len + content_length
            if len(buf) >= total:
                body = bytes(buf[sep + sep_len : total])
                del buf[:total]
                return json.loads(body.decode("utf-8"))
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return None
        rlist, _, _ = select.select([fd], [], [], min(remaining, 0.2))
        if not rlist:
            continue
        chunk = os.read(fd, 65536)
        if not chunk:
            return None
        buf.extend(chunk)


def read_frame_socket(sock: socket.socket, buf: bytearray, timeout_s: float) -> dict[str, Any] | None:
    deadline = time.monotonic() + timeout_s
    while True:
        sep = buf.find(b"\r\n\r\n")
        sep_len = 4
        if sep == -1:
            sep = buf.find(b"\n\n")
            sep_len = 2
        if sep != -1:
            hdr_text = buf[:sep].decode("ascii", errors="replace")
            content_length = 0
            for line in hdr_text.splitlines():
                if ":" in line:
                    k, v = line.split(":", 1)
                    if k.strip().lower() == "content-length":
                        content_length = int(v.strip())
            total = sep + sep_len + content_length
            if len(buf) >= total:
                body = bytes(buf[sep + sep_len : total])
                del buf[:total]
                return json.loads(body.decode("utf-8"))
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return None
        sock.settimeout(min(remaining, 0.2))
        try:
            chunk = sock.recv(65536)
        except socket.timeout:
            continue
        except OSError:
            return None
        if not chunk:
            return None
        buf.extend(chunk)


def write_evidence(path_str: str | None, payload: Any) -> None:
    if not path_str:
        return
    path = Path(path_str)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def record_pid(pid: int, label: str, extra: dict[str, Any] | None = None) -> None:
    items: list[dict[str, Any]] = []
    if PID_REGISTRY.is_file():
        try:
            items = json.loads(PID_REGISTRY.read_text(encoding="utf-8"))
        except Exception:
            items = []
    items.append({"pid": pid, "label": label, **(extra or {})})
    PID_REGISTRY.write_text(json.dumps(items, indent=2), encoding="utf-8")


def cmd_doctor(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    flick_bin = resolve_flick_bin(repo, args.flick_bin)
    tmp = Path(tempfile.mkdtemp(prefix=SCRATCH_PREFIX))
    proc: subprocess.Popen[bytes] | None = None
    try:
        env = build_env(repo, tmp / "data")
        proc = subprocess.Popen(
            [str(flick_bin), "repl", "--listen", "stdio"],
            cwd=str(repo),
            env=env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        assert proc.stdin and proc.stdout
        proc.stdin.write(encode_frame({"jsonrpc": "2.0", "id": 1, "method": "describe", "params": {}}))
        proc.stdin.write(
            encode_frame({"jsonrpc": "2.0", "id": 2, "method": "eval", "params": {"text": "2 + 3"}})
        )
        proc.stdin.flush()
        frames: list[dict[str, Any]] = []
        buf = bytearray()
        out_fd = proc.stdout.fileno()
        deadline = time.monotonic() + 15.0
        seen_ids: set[Any] = set()
        while time.monotonic() < deadline and not ({1, 2} <= seen_ids):
            fr = read_frame_fd(out_fd, buf, timeout_s=max(0.1, deadline - time.monotonic()))
            if fr is None:
                break
            frames.append(fr)
            if "id" in fr:
                seen_ids.add(fr["id"])
        proc.stdin.close()
        proc.wait(timeout=5)
        ok = {1, 2} <= seen_ids and any(
            fr.get("id") == 1 and "flick-repl/0.1" in json.dumps(fr) for fr in frames
        ) and any(
            fr.get("id") == 2 and '"5"' in json.dumps(fr) for fr in frames
        )
        out = {
            "ok": ok,
            "flick_bin": str(flick_bin),
            "frames": frames,
            "stderr": proc.stderr.read().decode("utf-8", errors="replace") if proc.stderr else "",
        }
        write_evidence(args.evidence, out)
        print(json.dumps(out, indent=2, ensure_ascii=False))
        return 0 if ok else 1
    finally:
        if proc and proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                proc.kill()
        shutil.rmtree(tmp, ignore_errors=True)


def cmd_rpc_stdio(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    flick_bin = resolve_flick_bin(repo, args.flick_bin)
    if args.requests_file:
        requests = json.loads(Path(args.requests_file).read_text(encoding="utf-8"))
    else:
        requests = json.loads(args.requests_json)
    tmp = Path(tempfile.mkdtemp(prefix=SCRATCH_PREFIX))
    proc: subprocess.Popen[bytes] | None = None
    try:
        env = build_env(repo, tmp / "data", args.env)
        cmd = [str(flick_bin), "repl", "--listen", "stdio"]
        if args.target:
            cmd.extend(["--target", args.target])
        if args.project:
            cmd.extend(["--project", args.project])
        proc = subprocess.Popen(
            cmd,
            cwd=args.cwd or str(repo),
            env=env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        assert proc.stdin and proc.stdout
        frames: list[dict[str, Any]] = []
        buf = bytearray()
        out_fd = proc.stdout.fileno()
        expected_ids: set[Any] = set()
        next_id = 1
        for raw_req in requests:
            req = dict(raw_req)
            req.setdefault("jsonrpc", "2.0")
            if "id" not in req and not req.get("notification"):
                req["id"] = next_id
                next_id += 1
            if "id" in req:
                expected_ids.add(req["id"])
            proc.stdin.write(encode_frame(req))
            proc.stdin.flush()
            if args.sequential and "id" in req:
                deadline = time.monotonic() + args.timeout
                while time.monotonic() < deadline:
                    fr = read_frame_fd(out_fd, buf, timeout_s=max(0.1, deadline - time.monotonic()))
                    if fr is None:
                        break
                    frames.append(fr)
                    if fr.get("id") == req["id"]:
                        break
        if not args.sequential:
            seen: set[Any] = set()
            deadline = time.monotonic() + args.timeout
            while time.monotonic() < deadline and not (expected_ids <= seen):
                fr = read_frame_fd(out_fd, buf, timeout_s=max(0.1, deadline - time.monotonic()))
                if fr is None:
                    break
                frames.append(fr)
                if "id" in fr:
                    seen.add(fr["id"])
        proc.stdin.close()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=2)
        stderr_text = proc.stderr.read().decode("utf-8", errors="replace") if proc.stderr else ""
        out = {
            "command": cmd,
            "returncode": proc.returncode,
            "frames": frames,
            "stderr": stderr_text,
        }
        write_evidence(args.evidence, out)
        print(json.dumps(out, indent=2, ensure_ascii=False))
        return 0
    finally:
        if proc and proc.poll() is None:
            proc.kill()
        shutil.rmtree(tmp, ignore_errors=True)


def connect_endpoint(endpoint: str) -> socket.socket:
    if endpoint.startswith("tcp://"):
        host_port = endpoint[len("tcp://") :]
        host, port_str = host_port.rsplit(":", 1)
        sock = socket.create_connection((host, int(port_str)), timeout=5.0)
        return sock
    if endpoint.startswith("tcp:"):
        host_port = endpoint[len("tcp:") :]
        host, port_str = host_port.rsplit(":", 1)
        sock = socket.create_connection((host, int(port_str)), timeout=5.0)
        return sock
    if endpoint.startswith("unix://"):
        path = endpoint[len("unix://") :]
    else:
        path = endpoint
    sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    sock.settimeout(5.0)
    sock.connect(path)
    return sock


def cmd_rpc_call(args: argparse.Namespace) -> int:
    requests = (
        json.loads(Path(args.requests_file).read_text(encoding="utf-8"))
        if args.requests_file
        else (json.loads(args.requests_json) if args.requests_json else [])
    )
    sock = connect_endpoint(args.endpoint)
    buf = bytearray()
    frames: list[dict[str, Any]] = []
    try:
        if args.token:
            sock.sendall(
                encode_frame(
                    {
                        "jsonrpc": "2.0",
                        "id": "__auth__",
                        "method": "auth",
                        "params": {"token": args.token},
                    }
                )
            )
            auth_reply = read_frame_socket(sock, buf, timeout_s=5.0)
            if auth_reply is not None:
                frames.append(auth_reply)

        expected_ids: set[Any] = set()
        for req in requests:
            if "id" in req:
                expected_ids.add(req["id"])
            sock.sendall(encode_frame(req))

        seen: set[Any] = set()
        deadline = time.monotonic() + args.timeout
        while expected_ids and not (expected_ids <= seen) and time.monotonic() < deadline:
            fr = read_frame_socket(sock, buf, timeout_s=max(0.05, deadline - time.monotonic()))
            if fr is None:
                break
            frames.append(fr)
            if "id" in fr:
                seen.add(fr["id"])

        if args.passive_ms > 0:
            p_deadline = time.monotonic() + (args.passive_ms / 1000.0)
            while time.monotonic() < p_deadline:
                fr = read_frame_socket(sock, buf, timeout_s=max(0.05, p_deadline - time.monotonic()))
                if fr is None:
                    break
                frames.append(fr)

        out = {"endpoint": args.endpoint, "frames": frames}
        write_evidence(args.evidence, out)
        print(json.dumps(out, indent=2, ensure_ascii=False))
        return 0
    finally:
        sock.close()


def cmd_cleanup(_args: argparse.Namespace) -> int:
    killed: list[int] = []
    if PID_REGISTRY.is_file():
        try:
            items = json.loads(PID_REGISTRY.read_text(encoding="utf-8"))
        except Exception:
            items = []
        for item in items:
            pid = int(item["pid"])
            try:
                os.kill(pid, signal.SIGTERM)
                killed.append(pid)
            except ProcessLookupError:
                pass
            except PermissionError:
                pass
        PID_REGISTRY.unlink(missing_ok=True)
    removed: list[str] = []
    for entry in Path(tempfile.gettempdir()).glob(f"{SCRATCH_PREFIX}*"):
        if entry.is_dir():
            shutil.rmtree(entry, ignore_errors=True)
            removed.append(str(entry))
    print(json.dumps({"killed_pids": killed, "removed_temp_dirs": removed}, indent=2))
    return 0


def main() -> int:
    p = argparse.ArgumentParser(description="Flick REPL RPC, project, and attach harness")
    sub = p.add_subparsers(dest="subcmd", required=True)

    p_doc = sub.add_parser("doctor")
    p_doc.add_argument("--flick-bin", default=None)
    p_doc.add_argument("--evidence", default=None)
    p_doc.set_defaults(func=cmd_doctor)

    p_stdio = sub.add_parser("rpc-stdio")
    p_stdio.add_argument("--flick-bin", default=None)
    p_stdio.add_argument("--target", default=None)
    p_stdio.add_argument("--project", default=None)
    p_stdio.add_argument("--cwd", default=None)
    p_stdio.add_argument("--env", action="append", default=[])
    p_stdio.add_argument("--timeout", type=float, default=15.0)
    p_stdio.add_argument("--sequential", action="store_true")
    p_stdio.add_argument("--requests-file", default=None)
    p_stdio.add_argument("--requests-json", default=None)
    p_stdio.add_argument("--evidence", default=None)
    p_stdio.set_defaults(func=cmd_rpc_stdio)

    p_call = sub.add_parser("rpc-call")
    p_call.add_argument("--endpoint", required=True, help="unix:///path, /path, or tcp://host:port")
    p_call.add_argument("--token", default=None, help="Optional bearer token for TCP auth")
    p_call.add_argument("--timeout", type=float, default=10.0)
    p_call.add_argument("--passive-ms", type=int, default=0, help="Passively wait for broadcast frames")
    p_call.add_argument("--requests-file", default=None)
    p_call.add_argument("--requests-json", default=None)
    p_call.add_argument("--evidence", default=None)
    p_call.set_defaults(func=cmd_rpc_call)

    p_clean = sub.add_parser("cleanup")
    p_clean.set_defaults(func=cmd_cleanup)

    args = p.parse_args()
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
