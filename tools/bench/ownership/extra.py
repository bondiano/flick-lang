"""Measure Go append growth and the incremental cost of the VM's record-update check."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ROW = re.compile(r"^BenchmarkAppend/(\d+)/([\w-]+?)\s+\d+\s+([\d.]+) ns/op\s+(\d+) B/op\s+(\d+) allocs/op$", re.MULTILINE)


def run(args, cwd=ROOT, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vm", required=True, type=Path, help="binary produced by vm/bench/ownership/reuse_build.py")
    parser.add_argument("--pairs", type=int, default=9)
    args = parser.parse_args()
    if args.pairs < 1:
        parser.error("--pairs must be positive")
    vm = args.vm.resolve(strict=True)
    env = {**os.environ, "GOGC": "400"}
    result = dict(revision=run(["git", "rev-parse", "HEAD"]), go=run(["go", "version"]), gogc=400,
                  rust=run(["rustc", "--version"]), vmSha256=hashlib.sha256(vm.read_bytes()).hexdigest(),
                  collectedAt=datetime.now(timezone.utc).isoformat(), pairs=args.pairs, append=[], reuse=[])
    with tempfile.TemporaryDirectory(prefix="flick-append-") as tmp:
        binary = Path(tmp).resolve() / "append-test"
        run(["go", "test", "-c", "-o", binary, HERE / "go/append_test.go"], ROOT / "runtime-go")
        run([binary, "-test.run=^TestAppendOverlappingTail$"], env=env)
        for pair in range(1, args.pairs + 1):
            order = ["persistent", "owned", "shared-persistent", "shared-owned"]
            for mode in order if pair % 2 else reversed(order):
                log = run([binary, "-test.run=^$", f"-test.bench=^BenchmarkAppend$/.*/^{mode}$",
                           "-test.cpu=1", "-test.benchmem", "-test.benchtime=12x"], env=env)
                matches = ROW.findall(log)
                if {(size, name) for size, name, *_ in matches} != {(str(n), mode) for n in (256, 1024, 4096)}:
                    raise RuntimeError(f"unrecognized Go append output\n{log}")
                for size, _, ns, nbytes, allocs in matches:
                    result["append"].append(dict(pair=pair, mode=mode, size=int(size), nsPerBuild=float(ns),
                                                 bytesPerBuild=int(nbytes), allocsPerBuild=int(allocs)))
    for pair in range(1, args.pairs + 1):
        for scope, iterations in [("local", 1_000_000), ("shared", 100_000)]:
            order = ["baseline", "candidate"] if pair % 2 else ["candidate", "baseline"]
            for mode in order:
                row = json.loads(run([vm, mode, scope, str(iterations)]))
                result["reuse"].append({"pair": pair, **row})
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
