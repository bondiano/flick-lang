"""Summarize matched samples collected by run.py."""

from collections import defaultdict
import json
from pathlib import Path
from statistics import median, quantiles
import sys


def describe(values):
    samples = list(values)
    q1, _, q3 = quantiles(samples, n=4, method="inclusive") if len(samples) > 1 else samples * 3
    return f"{median(samples):.3f} [{q1:.3f}, {q3:.3f}]"


def comparisons(label, rows, variants, pairs):
    groups = defaultdict(dict)
    for mode, pair, value in rows:
        if pair in groups[mode] or value <= 0:
            raise ValueError(f"{label} has an invalid or repeated sample for {mode}, pair {pair}")
        groups[mode][pair] = value
    expected = set(range(1, pairs + 1))
    for before, after in variants:
        a, b = groups[before], groups[after]
        if a.keys() != expected or b.keys() != expected:
            raise ValueError(f"{label} has incomplete pairs")
        ratios = [a[i] / b[i] for i in sorted(expected)]
        wins = sum(r > 1 for r in ratios)
        print(f"| {label} | {before} → {after} | {describe(a.values())} | {describe(b.values())} "
              f"| {median(ratios):.3f}× | {wins}/{pairs} |")


def main():
    data = json.loads(Path(sys.argv[1]).read_text())
    pairs = data["metadata"]["pairs"]
    wasm = data["wasm"]
    by_process = defaultdict(list)
    for row in wasm["rows"]:
        by_process[row["variant"], row["process"]].append(row["ns"] / wasm["iterations"])
    if any(len(block) != wasm["samples"] for block in by_process.values()):
        raise ValueError("incomplete Wasm process block")
    print("| Workload and unit | Matched comparison | Baseline median [Q1, Q3] | Candidate median [Q1, Q3] | Paired speedup | Faster pairs |")
    print("| --- | --- | ---: | ---: | ---: | ---: |")
    comparisons("JS ns/update", ((x["mode"], x["pair"], x["nsPerUpdate"]) for x in data["js"]),
                [("overlay", "shape-copy"), ("shape-copy", "owned"), ("shared-copy", "shared-owned")], pairs)
    comparisons("Go ms/map", ((x["mode"], x["pair"], x["nsPerMap"] / 1e6) for x in data["go"]),
                [("persistent", "owned"), ("shared-persistent", "shared-owned")], pairs)
    comparisons("Go program ms/run", ((x["mode"], x["pair"], x["wallNs"] / 1e6) for x in data["goProgram"]["samples"]),
                [("persistent", "fresh")], pairs)
    comparisons("Wasm ns/update", ((m, p, median(block)) for (m, p), block in by_process.items()),
                [("current", "copy"), ("copy", "owned"), ("current", "owned")], pairs)
    comparisons("VM ns/op", ((x["scope"] + "-" + x["mode"], x["pair"], x["elapsedNs"] / x["iterations"]) for x in data["vm"]),
                [("local-baseline", "local-candidate"), ("shared-baseline", "shared-candidate")], pairs)


    if len(sys.argv) > 2:
        extra = json.loads(Path(sys.argv[2]).read_text())
        for size in (256, 1024, 4096):
            rows = ((x["mode"], x["pair"], x["nsPerBuild"] / 1e3)
                    for x in extra["append"] if x["size"] == size)
            comparisons(f"Go append {size}, µs/build", rows,
                        [("persistent", "owned"), ("shared-persistent", "shared-owned")], extra["pairs"])
        rows = ((x["scope"] + "-" + x["mode"], x["pair"], x["elapsedNs"] / x["iterations"])
                for x in extra["reuse"])
        comparisons("VM update ns/op", rows, [("local-baseline", "local-candidate"),
                    ("shared-baseline", "shared-candidate")], extra["pairs"])


if __name__ == "__main__":
    main()
