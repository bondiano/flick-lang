"""Measure one manually specialized call site in the release Go output of hashmap.fl."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
from time import perf_counter_ns


ROOT = Path(__file__).resolve().parents[3]
FIXTURE = ROOT / "tools/bench/hashmap.fl"
FOLD = "List.fold_left (fun m i -> HashMap.insert (key i) i m) HashMap.empty (List.range 0 size)"
CALL = "F_HashMap__insert(fb, F_App_Main__key(fb, l_i), l_i, l_m)"
FRESH = """package flickrt

// The benchmark calls this only from the fold starting at a fresh empty map.
func OwnershipBenchInsertFresh(fb *Fiber, key, value, root Value) Value {
    t := hmap(root)
    t.putMut(fb, key, value, t.w.of(fb, key), false)
    return root
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("flick", type=Path)
    parser.add_argument("--pairs", type=int, default=9)
    args = parser.parse_args()
    if args.pairs < 1:
        parser.error("--pairs must be positive")
    compiler = args.flick.resolve(strict=True)
    env = {**os.environ, "GOWORK": "off", "GOGC": "400", "FLICK_BACKENDS_PATH": str(ROOT / "backends"),
           "FLICK_STD_PATH": str(ROOT / "packages/std")}
    if FIXTURE.read_text().count(FOLD) != 1:
        raise ValueError("the fresh, unaliased fold fixture has changed")
    size = 10_000
    expected = [sum(range(0, size, 3)), size // 2,
                sum(2 * i if i < size // 2 else i for i in range(1, size, 2))]
    with tempfile.TemporaryDirectory(prefix="flick-ownership-go-") as tmp:
        work = Path(tmp).resolve()
        output = work / "out"
        subprocess.run([compiler, "build", FIXTURE, "--target", "go", "--allow-tool", "go",
                        "--profile", "release", "--out-dir", output], cwd=ROOT, env=env, check=True,
                       stdout=subprocess.DEVNULL)
        module = output / "go/main"
        source = module / "m_App_Main.go"
        generated = source.read_text()
        if generated.count(CALL) != 1 or generated.count("flickrt.HashMapEmptyDirect(") != 1:
            raise ValueError("the expected release call site changed; inspect the emitted Go")
        binaries = {}
        for variant in ["persistent", "fresh"]:
            if variant == "fresh":
                source.write_text(generated.replace(CALL, CALL.replace("F_HashMap__insert", "flickrt.OwnershipBenchInsertFresh")))
                (module / "flickrt/ownership_benchmark.go").write_text(FRESH)
            binaries[variant] = work / variant
            subprocess.run(["go", "build", "-trimpath", "-o", binaries[variant], "."],
                           cwd=module, env=env, check=True)

        def run(variant):
            start = perf_counter_ns()
            result = subprocess.run([binaries[variant]], env=env, capture_output=True, check=True)
            elapsed = perf_counter_ns() - start
            if json.loads(result.stdout) != expected:
                raise ValueError(f"{variant} produced {result.stdout!r}, expected {expected}")
            return elapsed

        for variant in binaries:
            run(variant)
        rows = []
        for pair in range(args.pairs):
            order = list(binaries) if pair % 2 == 0 else list(reversed(binaries))
            for variant in order:
                rows.append(dict(pair=pair + 1, mode=variant, wallNs=run(variant)))
        print(json.dumps(dict(output=expected, gogc=env["GOGC"],
                              compilerSha256=hashlib.sha256(compiler.read_bytes()).hexdigest(),
                              samples=rows)))


if __name__ == "__main__":
    main()
