"""Run the four ownership microbenchmarks and the compiled Go program sequentially."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
VM_EXAMPLE = "ownership_projection_bench"
GO_BENCH = re.compile(r"^BenchmarkOwnership/([\w-]+?)(?:-\d+)?\s+\d+\s+([\d.]+) ns/op\s+(\d+) B/op\s+(\d+) allocs/op$", re.MULTILINE)


def output(args, **kwargs):
    return subprocess.check_output(args, cwd=kwargs.pop("cwd", ROOT), text=True, **kwargs).strip()


def ordered(variants, pair):
    return variants if pair % 2 else variants[::-1]


def vm_executable():
    lines = output(["cargo", "build", "--locked", "--release", "-p", "flick-vm",
                    "--no-default-features", "--features", "record-shapes",
                    "--example", VM_EXAMPLE, "--message-format=json"])
    for line in lines.splitlines():
        message = json.loads(line)
        if message.get("target", {}).get("name") == VM_EXAMPLE and message.get("executable"):
            return message["executable"]
    raise RuntimeError("Cargo did not report the VM benchmark executable")


def javascript(node, pairs):
    rows = []
    variants = ["overlay", "shape-copy", "owned", "shared-copy", "shared-owned"]
    for pair in range(1, pairs + 1):
        for mode in ordered(variants, pair):
            result = json.loads(output([node, HERE / "js.mjs", mode, "20000", "8"]))
            rows.append({"pair": pair, **result})
    return rows


def go_maps(binary, pairs):
    rows = []
    env = {**os.environ, "GOGC": "400"}
    output([binary, "-test.run=^TestOwnershipRetainedVersion$"], env=env)
    variants = ["persistent", "owned", "shared-persistent", "shared-owned"]
    for pair in range(1, pairs + 1):
        for mode in ordered(variants, pair):
            log = output([binary, "-test.run=^$", f"-test.bench=^BenchmarkOwnership$/^{mode}$",
                          "-test.cpu=1", "-test.benchmem", "-test.benchtime=12x"], env=env)
            match = GO_BENCH.search(log)
            if not match or match[1] != mode:
                raise RuntimeError(f"unrecognized Go benchmark output\n{log}")
            rows.append(dict(pair=pair, mode=mode, inserts=10_000, nsPerMap=float(match[2]),
                             bytesPerMap=int(match[3]), allocsPerMap=int(match[4])))
    return rows


def wasm_records(node, flick, pairs):
    rows = []
    measurement = None
    for process in range(1, pairs + 1):
        block = json.loads(output([node, HERE / "wasm/bench.mjs", "--flick", flick,
                                   "--samples", "3", "--iterations", "200000"]))
        rows.extend({"process": process, **row} for row in block.pop("rows"))
        if measurement is None:
            measurement = block
        elif measurement != block:
            raise RuntimeError("Wasm module, runtime or control changed between processes")
    return {**measurement, "processes": pairs, "rows": rows}


def projections(binary, pairs):
    rows = []
    for pair in range(1, pairs + 1):
        for scope, iterations in [("local", 1_000_000), ("shared", 20_000)]:
            for mode in ordered(["baseline", "candidate"], pair):
                row = json.loads(output([binary, mode, scope, str(iterations)]))
                rows.append({"pair": pair, **row})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--flick", required=True, help="Flick CLI built for the pinned backend components")
    parser.add_argument("--node", default="node", help="Node executable (see .tool-versions)")
    parser.add_argument("--pairs", type=int, default=9)
    args = parser.parse_args()
    if args.pairs < 1:
        parser.error("--pairs must be positive")
    flick = Path(shutil.which(args.flick) or args.flick).resolve(strict=True)
    node = Path(shutil.which(args.node) or args.node).resolve(strict=True)
    metadata = dict(revision=output(["git", "rev-parse", "HEAD"]), platform=platform.platform(),
                    node=output([node, "--version"]), go=output(["go", "version"]),
                    rust=output(["rustc", "--version"]), flick=output([flick, "--version"]),
                    compilerSha256=hashlib.sha256(flick.read_bytes()).hexdigest(),
                    backendSha256={name: json.loads((ROOT / "backends" / name / "package/backend.json").read_text())["sha256"]
                                   for name in ["go", "wasm"]},
                    pairs=args.pairs, collectedAt=datetime.now(timezone.utc).isoformat())
    if sys.platform == "darwin":
        metadata["processor"] = output(["sysctl", "-n", "machdep.cpu.brand_string"])
        metadata["memoryBytes"] = int(output(["sysctl", "-n", "hw.memsize"]))
    vm = vm_executable()
    with tempfile.TemporaryDirectory(prefix="flick-ownership-") as tmp:
        binary = Path(tmp).resolve() / "go-map-bench"
        output(["go", "test", "-c", "-o", binary, HERE / "go/hashmap_test.go"], cwd=ROOT / "runtime-go")
        js = javascript(node, args.pairs)
        go = go_maps(binary, args.pairs)
        go_program = json.loads(output([sys.executable, HERE / "go_program.py", flick, "--pairs", str(args.pairs)]))
        wasm = wasm_records(node, flick, args.pairs)
        vm_runs = projections(vm, args.pairs)
    print(json.dumps(dict(metadata=metadata, js=js, go=go, goProgram=go_program, wasm=wasm, vm=vm_runs), indent=2))


if __name__ == "__main__":
    main()
