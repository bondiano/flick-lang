// One fresh Node process per mode/sample. Node 24 imports the actual TS runtime.
import assert from "node:assert/strict";
import { recordOverlay } from "../../../runtime/src/core/data.ts";

const [mode, steps = "20000", repetitions = "8"] = process.argv.slice(2);
const count = Number(steps);
const rounds = Number(repetitions);
const retained = mode === "shared-copy" || mode === "shared-owned";

function overlay(record, a, b) {
  return recordOverlay(record, { a, b });
}

function copy(record, a, b) {
  return { a, b, c: record.c, d: record.d, e: record.e, f: record.f, g: record.g, h: record.h };
}

function mutate(record, a, b) {
  record.a = a;
  record.b = b;
  return record;
}

const update = new Map([
  ["overlay", overlay], ["shape-copy", copy], ["owned", mutate],
  ["shared-copy", copy], ["shared-owned", mutate],
]).get(mode);
if (!update || !Number.isSafeInteger(count) || count < 2 ||
    !Number.isSafeInteger(rounds) || rounds < 1) {
  throw new Error("Usage: node js.mjs {overlay|shape-copy|owned|shared-copy|shared-owned} [steps>=2] [rounds>=1]");
}

const deltas = Int32Array.from({ length: count }, (_, i) => Math.imul(i + 11, 2654435761));
const checkpoint = Math.floor(count / 2);

function initial(seed) {
  return { a: seed, b: -1, c: 2, d: 3, e: 4, f: 5, g: 6, h: 7 };
}

function run(seed) {
  let record = initial(seed);
  let snapshot;
  for (let i = 0; i < count; i++) {
    const a = (record.b + deltas[i]) | 0;
    const b = record.a ^ deltas[i];
    if (retained && i === checkpoint) {
      snapshot = record;
      // Saving the old root ends the exclusive chain. Fork one new root.
      record = copy(record, a, b);
    } else {
      record = update(record, a, b);
    }
  }
  return { record, snapshot };
}

// Scalar oracle with no records or sharing in the update loop.
function expected(seed, limit) {
  let a = seed;
  let b = -1;
  for (let i = 0; i < limit; i++) {
    const oldA = a;
    a = (b + deltas[i]) | 0;
    b = oldA ^ deltas[i];
  }
  return { ...initial(seed), a, b };
}

for (let seed = 0; seed < 4; seed++) run(seed);
let nanoseconds = 0;
for (let seed = 0; seed < rounds; seed++) {
  const start = process.hrtime.bigint();
  const { record, snapshot } = run(seed);
  nanoseconds += Number(process.hrtime.bigint() - start);
  assert.deepEqual(record, expected(seed, count));
  assert.deepEqual(snapshot, retained ? expected(seed, checkpoint) : undefined);
}
console.log(JSON.stringify({
  mode, node: process.version, steps: count, rounds, nsPerUpdate: nanoseconds / (count * rounds),
}));
