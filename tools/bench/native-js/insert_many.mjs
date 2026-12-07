// Hand-written JavaScript counterpart of tools/bench/insert_many.fl.
// Algorithm differences: clones a JS `Map` with `new Map(base)` and mutates the
// clone with `set` on each round instead of updating a persistent HAMT via transient sessions.
const baseSize = 10000;
const batchSize = 10000;
const rounds = 25;

const base = new Map();
for (let i = 0; i < baseSize; i++) {
  base.set(i, (Math.imul(i, 3) + 1) | 0);
}

const batch = new Array(batchSize);
for (let i = 0; i < batchSize; i++) {
  batch[i] = [(i + 5000) | 0, (Math.imul(i, 7) + 2) | 0];
}

let total = 0;
for (let r = 0; r < rounds; r++) {
  const updated = new Map(base);
  for (let i = 0; i < batchSize; i++) {
    const entry = batch[i];
    updated.set(entry[0], entry[1]);
  }
  const s = updated.size | 0;
  const v1 = updated.get(Math.imul(r, 137)) ?? 0;
  const v2 = updated.get((5000 + Math.imul(r, 251)) | 0) ?? 0;
  total = (total + s + v1 + v2) | 0;
}

const baseCheck = ((base.size | 0) + (base.get(5000) ?? 0)) | 0;
process.stdout.write(`[${total}, ${baseCheck}]\n`);
