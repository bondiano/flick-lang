import assert from "node:assert/strict";
import { test } from "node:test";
import { aggregate } from "./flick-bench.mjs";

const row = (lang, variant, task, cpu, extra = {}) => ({
  lang, variant, task, level: "fast", scale: "small", threads: null, status: "ok", min_cpu_ms: cpu, ...extra,
});

test("aggregate takes geometric means of ratios to Rust at small scale", () => {
  const doc = {
    rows: [
      row("rust", "default", "a", 10),
      row("rust", "default", "b", 20),
      row("flick", "vm-interp", "a", 1000, { vm_stats: { instructions_dispatched: 5 } }),
      row("flick", "vm-interp", "b", 8000, { vm_stats: { instructions_dispatched: 7 } }),
      row("flick", "go", "a", 20),
      row("flick", "go", "b", 20, { status: "wrong" }),
      row("flick", "js", "a", 30, { scale: "small2" }),
      row("flick", "vm-native", "a", 50, { threads: 1 }),
    ],
    vm_ns_per_instr: { "a/fast@small": 40, "b/fast@small": 90, "a/fast@bench": 1 },
  };
  assert.deepEqual(aggregate(doc), {
    "bench.vm.interp.ratio": 200,
    "bench.go.ratio": 2,
    "bench.vm.ns_per_instr": 60,
    "bench.vm.dispatches": 12,
  });
});
