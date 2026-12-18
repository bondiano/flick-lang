#!/usr/bin/env python3
"""Verification harness for Flick REPL editor clients (VS Code, Emacs), 3-way phrase
extractor parity (Rust `phraseAt` vs JS vs Elisp), and Browser Web REPL unit checks.

Zero external Python dependencies (stdlib only). Requires `node`, `emacs`, and a
built `flick` binary (`target/e2e/flick` or `$FLICK_BIN`).
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

SCRATCH_PREFIX = "verify-flick-repl-ed-"


def find_repo_root() -> Path:
    here = Path(__file__).resolve()
    for candidate in [Path.cwd(), *here.parents]:
        if (candidate / "Cargo.toml").is_file() and (candidate / "editors").is_dir():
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


def build_env(repo: Path, flick_bin: Path) -> dict[str, str]:
    env = os.environ.copy()
    env["FLICK_BIN"] = str(flick_bin)
    env.setdefault("FLICK_STD_PATH", str(repo / "packages" / "std"))
    env.setdefault("XDG_CACHE_HOME", str(Path.home() / ".cache"))
    return env


def write_evidence(path_str: str | None, payload: Any) -> None:
    if not path_str:
        return
    p = Path(path_str)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str], timeout: int = 60) -> dict[str, Any]:
    p = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, timeout=timeout)
    return {
        "command": cmd,
        "returncode": p.returncode,
        "stdout": p.stdout,
        "stderr": p.stderr,
    }


def cmd_doctor(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    flick_bin = resolve_flick_bin(repo, args.flick_bin)
    env = build_env(repo, flick_bin)
    node_path = shutil.which("node")
    emacs_path = shutil.which("emacs")
    checks: dict[str, Any] = {
        "flick_bin": str(flick_bin),
        "node": node_path,
        "emacs": emacs_path,
    }
    if node_path:
        checks["node_version"] = subprocess.run([node_path, "--version"], capture_output=True, text=True).stdout.strip()
        checks["vscode_smoke"] = run_cmd(
            [node_path, "--test", "editors/vscode/scripts/repl.test.mjs", "editors/vscode/scripts/repl-integration.test.mjs"],
            repo,
            env,
            timeout=30,
        )
    if emacs_path:
        checks["emacs_version"] = subprocess.run([emacs_path, "--version"], capture_output=True, text=True).stdout.splitlines()[0]
        checks["emacs_smoke"] = run_cmd(
            [emacs_path, "--batch", "-L", "editors/emacs", "-l", "flick-repl-test.el", "-f", "ert-run-tests-batch-and-exit"],
            repo,
            env,
            timeout=30,
        )
    if node_path:
        checks["web_commands_smoke"] = run_cmd(
            [node_path, "--test", "docs/test/repl-commands.test.ts"],
            repo,
            env,
            timeout=30,
        )
    ok = (
        bool(node_path)
        and bool(emacs_path)
        and checks["vscode_smoke"]["returncode"] == 0
        and checks["emacs_smoke"]["returncode"] == 0
        and checks["web_commands_smoke"]["returncode"] == 0
    )
    out = {"ok": ok, "checks": checks}
    write_evidence(args.evidence, out)
    print(json.dumps(out, indent=2, ensure_ascii=False))
    return 0 if ok else 1


def cmd_vscode(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    flick_bin = resolve_flick_bin(repo, args.flick_bin)
    env = build_env(repo, flick_bin)
    res = run_cmd(
        ["node", "--test", "editors/vscode/scripts/repl.test.mjs", "editors/vscode/scripts/repl-integration.test.mjs"],
        repo,
        env,
        timeout=60,
    )
    write_evidence(args.evidence, res)
    print(json.dumps(res, indent=2, ensure_ascii=False))
    return 0 if res["returncode"] == 0 else 1


def cmd_emacs(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    flick_bin = resolve_flick_bin(repo, args.flick_bin)
    env = build_env(repo, flick_bin)
    res = run_cmd(
        ["emacs", "--batch", "-L", "editors/emacs", "-l", "flick-repl-test.el", "-f", "ert-run-tests-batch-and-exit"],
        repo,
        env,
        timeout=60,
    )
    write_evidence(args.evidence, res)
    print(json.dumps(res, indent=2, ensure_ascii=False))
    return 0 if res["returncode"] == 0 else 1


def cmd_phrase_parity(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    flick_bin = resolve_flick_bin(repo, args.flick_bin)
    env = build_env(repo, flick_bin)
    cases = [
        ("effect_decl", "effect Ask =\n  ask : Unit ->{} Int\n\nlet x = 1\n", 0),
        ("service_decl", "service Cfg =\n  port : Unit ->{} Int\n\nlet y = 2\n", 0),
        ("let_bang", "let! x = task {\n  1 + 2\n}\n\nx + 1\n", 1),
        ("sig_and_let", "/// docs\n@inline\nadd : Int -> Int -> Int\nlet add x y =\n  x + y\n", 3),
        ("emoji_utf16", 'let s = "🚀 привет"\ns\n', 0),
        ("multiline_str_col0", 'let s = """\nlet fake = 1\n"""\nlet real = 2\n', 1),
        ("nested_block_comment", "let x = /* outer /* inner\nlet fake = 99\n*/ end */\n  42\n", 1),
        ("interp_nested_quote", 'let msg = "hi \\{show "ok"}"\nlet next = 1\n', 0),
        ("pipe_multiline", "let res = [1, 2, 3]\n  |> List.map (+ 1)\n  |> List.length\n", 1),
        ("raw_string_col0", 'let r = r#"\nlet fake = 1\n"#\nlet z = 3\n', 1),
        ("crlf_lines", "let a = 1\r\nlet b = 2\r\n", 1),
    ]

    def frame(msg: dict[str, Any]) -> bytes:
        b = json.dumps(msg).encode("utf-8")
        return f"Content-Length: {len(b)}\r\n\r\n".encode("ascii") + b

    reqs = [
        {"jsonrpc": "2.0", "id": idx, "method": "phraseAt", "params": {"text": text, "line": line}}
        for idx, (_, text, line) in enumerate(cases, 1)
    ]
    reqs.append({"jsonrpc": "2.0", "id": 999, "method": "shutdown", "params": {}})
    p_rust = subprocess.run(
        [str(flick_bin), "repl", "--listen", "stdio"],
        input=b"".join(frame(r) for r in reqs),
        capture_output=True,
        env=env,
        timeout=30,
    )
    rust_res: dict[str, Any] = {}
    raw = p_rust.stdout
    while b"\r\n\r\n" in raw:
        hdr, rest = raw.split(b"\r\n\r\n", 1)
        clen = int(hdr.decode().split(":", 1)[1].strip())
        msg = json.loads(rest[:clen].decode())
        raw = rest[clen:]
        if "id" in msg and 1 <= msg["id"] <= len(cases):
            rust_res[cases[msg["id"] - 1][0]] = msg.get("result")

    node_code = (
        f"const {{ phraseAtLine }} = require({json.dumps(str(repo / 'editors/vscode/repl-phrase.js'))});\n"
        f"const cases = {json.dumps(cases)};\n"
        "const out = {};\n"
        "for (const [name, text, line] of cases) {\n"
        "  const f = phraseAtLine(text, line);\n"
        "  out[name] = f ? { found: true, text: f.text, range: f.range } : { found: false };\n"
        "}\n"
        "process.stdout.write(JSON.stringify(out));\n"
    )
    p_vs = subprocess.run(["node", "-e", node_code], capture_output=True, text=True, timeout=15)
    vs_res = json.loads(p_vs.stdout)

    with tempfile.TemporaryDirectory(prefix=SCRATCH_PREFIX) as td:
        cases_file = Path(td) / "cases.json"
        out_file = Path(td) / "out.json"
        el_file = Path(td) / "run.el"
        cases_file.write_text(json.dumps(cases, ensure_ascii=False), encoding="utf-8")
        el_file.write_text(
            f"(require 'json)\n(require 'flick-repl-phrase)\n"
            f"(let* ((raw (with-temp-buffer (insert-file-contents \"{cases_file}\") (buffer-string)))\n"
            f"       (cases (json-parse-string raw :array-type 'list))\n"
            f"       (out (make-hash-table :test 'equal)))\n"
            f"  (dolist (c cases)\n"
            f"    (let* ((name (nth 0 c)) (text (nth 1 c)) (line (nth 2 c))\n"
            f"           (res (with-temp-buffer (insert text) (goto-char (point-min)) (forward-line line) (flick-repl-phrase-at-point)))\n"
            f"           (ht (make-hash-table :test 'equal)))\n"
            f"      (if res (progn (puthash \"found\" t ht) (puthash \"text\" (plist-get res :text) ht) (puthash \"range\" (plist-get res :range) ht))\n"
            f"        (puthash \"found\" :false ht))\n"
            f"      (puthash name ht out)))\n"
            f"  (with-temp-file \"{out_file}\" (insert (json-serialize out :null-object nil :false-object :false))))\n",
            encoding="utf-8",
        )
        subprocess.run(
            ["emacs", "--batch", "-L", str(repo / "editors/emacs"), "-l", str(el_file)],
            capture_output=True,
            text=True,
            timeout=15,
            check=True,
        )
        em_res = json.loads(out_file.read_text(encoding="utf-8"))

    diffs: dict[str, Any] = {}
    for name, _, _ in cases:
        r = {k: rust_res[name].get(k) for k in ("found", "text", "range")}
        v = {k: vs_res[name].get(k) for k in ("found", "text", "range")}
        e = {k: em_res[name].get(k) for k in ("found", "text", "range")}
        if not (r == v == e):
            diffs[name] = {"rust": r, "vscode": v, "emacs": e}

    out = {"ok": len(diffs) == 0, "total_cases": len(cases), "discrepancies": diffs}
    write_evidence(args.evidence, out)
    print(json.dumps(out, indent=2, ensure_ascii=False))
    return 0 if out["ok"] else 1


def cmd_web_unit(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    flick_bin = resolve_flick_bin(repo, args.flick_bin)
    env = build_env(repo, flick_bin)
    res = run_cmd(["node", "--test", "docs/test/repl-commands.test.ts"], repo, env, timeout=30)
    write_evidence(args.evidence, res)
    print(json.dumps(res, indent=2, ensure_ascii=False))
    return 0 if res["returncode"] == 0 else 1


def cmd_cleanup(_: argparse.Namespace) -> int:
    removed = 0
    tmp = Path(tempfile.gettempdir())
    for entry in tmp.iterdir():
        if entry.name.startswith(SCRATCH_PREFIX):
            shutil.rmtree(entry, ignore_errors=True)
            removed += 1
    print(json.dumps({"ok": True, "removed_scratch_dirs": removed}))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Flick REPL editor clients & Web REPL unit harness")
    ap.add_argument("--flick-bin", default=None)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("doctor", "vscode", "emacs", "phrase-parity", "web-unit"):
        p = sub.add_parser(name)
        p.add_argument("--evidence", default=None)
    sub.add_parser("cleanup")
    args = ap.parse_args()
    handlers = {
        "doctor": cmd_doctor,
        "vscode": cmd_vscode,
        "emacs": cmd_emacs,
        "phrase-parity": cmd_phrase_parity,
        "web-unit": cmd_web_unit,
        "cleanup": cmd_cleanup,
    }
    return handlers[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())
