import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { performance } from "node:perf_hooks";

const [modulePath, iterationArg = "200000"] = process.argv.slice(2);
const iterations = Number(iterationArg);
assert.ok(modulePath && Number.isSafeInteger(iterations) && iterations >= 2 && iterations <= 10000000,
  "usage: node measure.mjs program.wasm [iterations: 2..10000000]");

const bytes = await readFile(modulePath);
const module = await WebAssembly.compile(bytes);
const warm = await WebAssembly.instantiate(module);
const checksum = (n) => 2 * n + 2 * (n - Math.floor(n / 2) + 1) + 42;
for (let i = 0; i < 10; i++) {
  assert.equal(warm.exports["Bench.churn"](2000), checksum(2000));
}

// A fresh instance starts every measurement with identical linear memory.
const { exports: guest } = await WebAssembly.instantiate(module);
const before = guest.memory.buffer.byteLength;
const markBefore = guest.flick_arena_mark();
function heapCounters(exports) {
  if (!exports.flick_heap_live_objects) return undefined;
  return {
    liveObjects: exports.flick_heap_live_objects(),
    liveBytes: exports.flick_heap_live_bytes(),
    peakLiveBytes: exports.flick_heap_peak_live_bytes(),
    allocations: exports.flick_heap_allocations(),
    poolReuses: exports.flick_heap_reuses(),
    inPlaceReuses: exports.flick_heap_in_place_reuses(),
  };
}

const heapBefore = heapCounters(guest);
const start = performance.now();
const result = guest["Bench.churn"](iterations);
const elapsedMs = performance.now() - start;
assert.equal(result, checksum(iterations), "final accumulator and retained midpoint");
const heapAfter = heapCounters(guest);
if (heapAfter) {
  assert.equal(heapAfter.liveObjects, heapBefore.liveObjects, "scalar result releases every guest object");
  assert.equal(heapAfter.liveBytes, heapBefore.liveBytes, "all owned payload bytes released");
}
console.log(JSON.stringify({
  iterations, checksum: result, elapsedMs, beforeBytes: before,
  afterBytes: guest.memory.buffer.byteLength, heapBefore, heapAfter, boundaryMarkBefore: markBefore,
  boundaryMarkAfter: guest.flick_arena_mark(), moduleBytes: bytes.length,
}));
