import assert from "node:assert/strict";
import { test } from "node:test";

import { checkNativeCoverage, evaluateRow, formatReport } from "../bench/index.mjs";
import { peakRss } from "./index.mjs";
import { benchBudgets, compare, wasmBudget, wasmBudgets } from "./ratchet.mjs";

const time = (budget, extra = {}) => ({ x: { better: "lower", unit: "ms", budget, tolerance: 0.25, ...extra } });
const rate = (budget, extra = {}) => ({ x: { better: "higher", unit: "req/s", budget, tolerance: 0.25, ...extra } });
const errors = (base, head) => compare(base, head).flatMap((c) => (c.error ? [c.error] : []));

test("a tighter budget, or a first one, passes", () => {
  assert.deepEqual(compare(time(100), time(90)), [{ line: "x: 100 ms ±25% -> 90 ms ±25%, tighter" }]);
  assert.deepEqual(errors(time(null), time(90)), []);
  assert.deepEqual(errors(rate(100), rate(120)), []);
  assert.deepEqual(errors(time(100), time(100, { reason: "noted" })), []);
});

test("a looser budget needs a reason the base did not have", () => {
  for (const [base, head] of [
    [time(100), time(110)],
    [time(100), time(null)],
    [time(100), time(100, { tolerance: 0.5 })],
    [rate(100), rate(90)],
    [time(100), time(110, { reason: " " })],
    [time(100, { reason: "old" }), time(110, { reason: "old" })],
    [time(100, { reason: "old" }), time(110, { reason: "old " })],
  ]) {
    assert.deepEqual(errors(base, head), ["x has a looser budget without a new `reason` beside it"]);
  }
  assert.deepEqual(compare(time(100), time(110, { reason: "a bigger corpus" })), [
    { line: "x: 100 ms ±25% -> 110 ms ±25%, looser: a bigger corpus" },
  ]);
});

test("a budget added or removed is printed", () => {
  assert.deepEqual(compare({}, time(100)), [{ line: "x: new, 100 ms ±25%" }]);
  assert.deepEqual(compare(time(100), {}), [{ line: "x: removed" }]);
  assert.deepEqual(compare(time(100), time(100)), []);
});

test("the peak is read from what both tools print", () => {
  assert.equal(peakRss("x\nRSS, MiB: peak 89.4\ny"), 89.4);
  assert.equal(peakRss("RSS, MiB: before soak 26.6, peak 371.4, after 0 s idle 26.6"), 371.4);
});

test("all four compiler and VM WASM budgets are ratcheted and cannot disappear", () => {
  const gate = (n, reason) =>
    `test $(wc -c < $wasm) -le ${n}${reason === undefined ? "" : ` # reason: ${reason}`}`;
  assert.deepEqual(wasmBudget(gate(4850000)), { budget: 4850000, reason: undefined });
  assert.equal(wasmBudget(gate(4300000, "Meta growth")).reason, "Meta growth");
  assert.throws(() => wasmBudget(""), /missing compiler WASM budget/);

  const justfileText = ({
    cRaw = 10000000,
    cGz = 2850000,
    vmRaw = 6800000,
    vmGz = 2065000,
    reasons = {},
  } = {}) =>
    [
      cRaw === null ? "" : `test $(wc -c < $wasm) -le ${cRaw}${reasons.cRaw ? ` # reason: ${reasons.cRaw}` : ""}`,
      cGz === null
        ? ""
        : `test $(gzip -6c "$wasm" | wc -c) -le ${cGz}${reasons.cGz ? ` # reason: ${reasons.cGz}` : ""}`,
      vmRaw === null
        ? ""
        : `test $(wc -c < "$vm_wasm") -le ${vmRaw}${reasons.vmRaw ? ` # reason: ${reasons.vmRaw}` : ""}`,
      vmGz === null ? "" : `test "$vm_gz" -le ${vmGz}${reasons.vmGz ? ` # reason: ${reasons.vmGz}` : ""}`,
    ]
      .filter(Boolean)
      .join("\n");

  const full = wasmBudgets(justfileText());
  assert.deepEqual(Object.keys(full), [
    "wasm.compiler.raw",
    "wasm.compiler.gzip",
    "wasm.vm.raw",
    "wasm.vm.gzip",
  ]);

  // Removing any of the four gates in HEAD throws immediately.
  assert.throws(() => wasmBudgets(justfileText({ cRaw: null })), /missing compiler WASM budget/);
  assert.throws(() => wasmBudgets(justfileText({ cGz: null })), /missing compiler gzipped WASM budget/);
  assert.throws(() => wasmBudgets(justfileText({ vmRaw: null })), /missing VM raw WASM budget/);
  assert.throws(() => wasmBudgets(justfileText({ vmGz: null })), /missing VM gzipped WASM budget/);

  // Historical base refs without the newer gates still parse in non-strict mode and report `new`.
  const legacyBase = wasmBudgets(justfileText({ cGz: null, vmRaw: null }), { strict: false });
  assert.deepEqual(compare(legacyBase, full), [
    { line: "wasm.compiler.gzip: new, 2850000 bytes" },
    { line: "wasm.vm.raw: new, 6800000 bytes" },
  ]);

  // Tightening passes; loosening any of the four without a new reason fails; with a new reason passes.
  assert.deepEqual(errors(full, wasmBudgets(justfileText({ vmRaw: 6750000, cGz: 2810000 }))), []);
  assert.deepEqual(errors(full, wasmBudgets(justfileText({ vmRaw: 6900000 }))), [
    "wasm.vm.raw has a looser budget without a new `reason` beside it",
  ]);
  assert.deepEqual(errors(full, wasmBudgets(justfileText({ cGz: 2900000 }))), [
    "wasm.compiler.gzip has a looser budget without a new `reason` beside it",
  ]);
  assert.deepEqual(errors(full, wasmBudgets(justfileText({ vmGz: 2100000 }))), [
    "wasm.vm.gzip has a looser budget without a new `reason` beside it",
  ]);
  assert.deepEqual(
    errors(
      full,
      wasmBudgets(
        justfileText({
          vmRaw: 6900000,
          cGz: 2900000,
          reasons: { vmRaw: "new VM opcodes", cGz: "new stdlib module" },
        }),
      ),
    ),
    [],
  );
});

test("a runner's own budget is held to its metric's budget in the base", () => {
  const runners = (own) => ({ x: { better: "higher", unit: "req/s", budget: 5200, tolerance: 0.25, runners: own } });
  const flat = (perf) =>
    Object.fromEntries(
      Object.entries(perf).flatMap(([metric, { runners: own = {}, ...b }]) => [
        [metric, b],
        ...Object.entries(own).map(([cpu, r]) => [`${metric} on ${cpu}`, { ...b, reason: undefined, ...r }]),
      ]),
    );
  const base = flat(runners({}));
  assert.deepEqual(errors(base, flat(runners({ Slow: { budget: 3300 } }))), [
    "x on Slow has a looser budget without a new `reason` beside it",
  ]);
  assert.deepEqual(errors(base, flat(runners({ Slow: { budget: 3300, reason: "a slower CPU" } }))), []);
  assert.deepEqual(errors(base, flat(runners({ Fast: { budget: 6000 } }))), []);
});

test("Go / native bench budgets only go down without a reason", () => {
  const base = benchBudgets({ calls: 1.25, option: 26 });
  assert.deepEqual(compare(base, benchBudgets({ calls: 1.1, option: 26 })), [
    { line: "bench.calls: 1.25 x -> 1.1 x, tighter" },
  ]);
  assert.deepEqual(errors(base, benchBudgets({ calls: 1.4, option: 26 })), [
    "bench.calls has a looser budget without a new `reason` beside it",
  ]);
  assert.deepEqual(errors(base, benchBudgets({ calls: null, option: 26 })), [
    "bench.calls has a looser budget without a new `reason` beside it",
  ]);
  assert.deepEqual(
    errors(base, benchBudgets({ calls: { budget: 1.4, reason: "extra runtime check" }, option: 26 })),
    [],
  );
});

test("bench evaluation enforces stdout parity, budgets and separate mutated-in-place reporting", () => {
  assert.deepEqual(checkNativeCoverage(["calls", "hashmap"], ["calls"], { calls: 1.25 }), [
    "hashmap: missing native Go program tools/bench/native/hashmap/main.go",
    "hashmap: missing positive budget in tools/bench/budgets.json",
  ]);

  assert.throws(
    () =>
      evaluateRow(
        {
          name: "calls",
          jsMs: 200,
          jsOutput: "1\n",
          goStdout: "1\n",
          goWallMs: 20,
          goCpuMs: 20,
          hasNative: true,
          nativeStdout: "2\n",
          nativeWallMs: 18,
          nativeCpuMs: 18,
        },
        { calls: 1.25 },
      ),
    /calls: go printed "1\\n", native printed "2\\n"/,
  );

  const ok = evaluateRow(
    {
      name: "calls",
      jsMs: 200,
      jsOutput: "ok\n",
      goStdout: "ok\n",
      goWallMs: 20,
      goCpuMs: 19.5,
      hasNative: true,
      nativeStdout: "ok\n",
      nativeWallMs: 18,
      nativeCpuMs: 18,
    },
    { calls: 1.25 },
  );
  assert.equal(ok.error, null);
  assert.equal(ok.ratio, 1.08);

  const over = evaluateRow(
    {
      name: "hashmap",
      jsMs: 230,
      jsOutput: "ok\n",
      goStdout: "ok\n",
      goWallMs: 20,
      goCpuMs: 20,
      hasNative: true,
      nativeStdout: "ok\n",
      nativeWallMs: 1,
      nativeCpuMs: 1,
    },
    { hashmap: 15 },
  );
  assert.equal(over.mutated, true);
  assert.equal(over.failed, true);
  assert.match(over.error, /hashmap Go \/ native is 20\.00x, past its budget of 15x/);

  const table = formatReport([ok, over], {
    cpu: "Test CPU",
    node: "v24.22.3",
    go: "go1.27.3 linux/amd64",
    gogc: "400",
    jsRuns: 5,
    goRuns: 11,
    loadBefore: "0.10 0.10 0.10",
    loadAfter: "0.20 0.15 0.10",
  });
  assert.match(table, /Test CPU, Node v24\.22\.3, go1\.27\.3 linux\/amd64, GOGC=400/);
  assert.match(table, /\| calls \|/);
  assert.match(table, /Mutated in place in native Go[\s\S]*\| hashmap\* \|.*15 \(failed\) \|/);
});

test("VM workload wall-time, HTTP, binary and counter budgets cannot loosen without a reason", () => {
  const vmBase = {
    "vm.runtime.binary": { better: "lower", unit: "bytes", budget: 28_000_000, tolerance: 0.05 },
    "vm.bench.numeric": { better: "lower", unit: "ms", budget: 20, tolerance: 0.5 },
    "vm.bench.numeric.dispatches": { better: "lower", unit: "count", budget: 100, tolerance: 0 },
    "vm.bench.numeric.native_calls": { better: "higher", unit: "count", budget: 1, tolerance: 0 },
    "load.json.vm.rps": { better: "higher", unit: "req/s", budget: 5000, tolerance: 0.25 },
  };

  // Tightening every VM budget passes without a reason.
  assert.deepEqual(
    errors(vmBase, {
      ...vmBase,
      "vm.runtime.binary": { ...vmBase["vm.runtime.binary"], budget: 27_000_000 },
      "vm.bench.numeric": { ...vmBase["vm.bench.numeric"], budget: 15 },
      "vm.bench.numeric.dispatches": { ...vmBase["vm.bench.numeric.dispatches"], budget: 90 },
      "vm.bench.numeric.native_calls": { ...vmBase["vm.bench.numeric.native_calls"], budget: 2 },
      "load.json.vm.rps": { ...vmBase["load.json.vm.rps"], budget: 6000 },
    }),
    [],
  );

  // Loosening any VM budget without a new reason fails.
  for (const [metric, loosened] of [
    ["vm.runtime.binary", { ...vmBase["vm.runtime.binary"], budget: 29_000_000 }],
    ["vm.bench.numeric", { ...vmBase["vm.bench.numeric"], budget: 25 }],
    ["vm.bench.numeric.dispatches", { ...vmBase["vm.bench.numeric.dispatches"], budget: 101 }],
    ["vm.bench.numeric.dispatches", { ...vmBase["vm.bench.numeric.dispatches"], tolerance: 0.05 }],
    ["vm.bench.numeric.native_calls", { ...vmBase["vm.bench.numeric.native_calls"], budget: 0 }],
    ["load.json.vm.rps", { ...vmBase["load.json.vm.rps"], budget: 4000 }],
  ]) {
    assert.deepEqual(errors(vmBase, { ...vmBase, [metric]: loosened }), [
      `${metric} has a looser budget without a new \`reason\` beside it`,
    ]);
    assert.deepEqual(
      errors(vmBase, { ...vmBase, [metric]: { ...loosened, reason: "measured after intentional IR change" } }),
      [],
    );
  }
});
