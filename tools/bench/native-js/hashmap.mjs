// Hand-written JavaScript counterpart of tools/bench/hashmap.fl.
// Algorithm differences: mutates a single JavaScript `Map` in place (`set` and `delete`)
// instead of building persistent HAMT versions (`filled`, `updated`, `removed`).
const size = 10000;
const key = (i) => `key-${i}`;

const m = new Map();
for (let i = 0; i < size; i++) {
  m.set(key(i), i);
}

let found = 0;
for (let i = 0; i < size; i++) {
  const v = m.get(key(Math.imul(i, 3)));
  found = (found + (v === undefined ? 0 : v)) | 0;
}

const half = (size / 2) | 0;
for (let i = 0; i < half; i++) {
  const k = key(i);
  const v = m.get(k);
  if (v !== undefined) {
    m.set(k, Math.imul(v, 2));
  }
}

for (let i = 0; i < size; i++) {
  m.delete(key(Math.imul(i, 2)));
}

let total = 0;
for (const v of m.values()) {
  total = (total + v) | 0;
}

process.stdout.write(`[${found}, ${m.size | 0}, ${total}]\n`);
