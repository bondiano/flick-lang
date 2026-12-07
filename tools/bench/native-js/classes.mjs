// Hand-written JavaScript counterpart of tools/bench/classes.fl.
// Algorithm differences: represents `Option Int` as `number | null`, compares records and
// arrays by their fields/elements directly, and mutates a JavaScript `Map` keyed by a string
// key for `keyed` (20 000 entries) instead of runtime class dictionaries and a persistent HAMT.
const size = 200000;

const point = (i) => ({
  x: i % 97 | 0,
  y: i % 31 | 0,
  label: (i % 2 | 0) === 0 ? "even" : "odd",
});

const option = (i) => ((i % 3 | 0) === 0 ? null : i % 1000 | 0);

const showOpt = (o) => (o === null ? "None" : `Some ${o}`);

const cmpOpt = (a, b) => {
  if (a === null && b === null) return 0;
  if (a === null) return -1;
  if (b === null) return 1;
  return a < b ? -1 : a > b ? 1 : 0;
};

const eqListOpt = (xs, ys) => {
  if (xs.length !== ys.length) return false;
  for (let i = 0; i < xs.length; i++) {
    if (xs[i] !== ys[i]) return false;
  }
  return true;
};

const cmpListOpt = (xs, ys) => {
  const n = Math.min(xs.length, ys.length);
  for (let i = 0; i < n; i++) {
    const c = cmpOpt(xs[i], ys[i]);
    if (c !== 0) return c;
  }
  return xs.length < ys.length ? -1 : xs.length > ys.length ? 1 : 0;
};

const countBy = (pred, xs) => {
  let n = 0;
  for (let i = 0; i < xs.length; i++) {
    if (pred(xs[i])) n = (n + 1) | 0;
  }
  return n;
};

const numbers = Array.from({ length: size }, (_, i) => i | 0);
const options = numbers.map(option);
const points = numbers.map(point);

const shown = options.reduce((acc, o) => (acc + (showOpt(o).length | 0)) | 0, 0);
const third = point(3);
const equal = countBy((p) => p.x === third.x && p.y === third.y && p.label === third.label, points);
const below = countBy((o) => cmpOpt(o, 500) < 0, options);
const lists = countBy((i) => eqListOpt([option(i), null], [option((i + 1500) | 0), null]), numbers);
const ordered = countBy((i) => cmpListOpt([option(i)], [option((i + 1) | 0)]) > 0, numbers);

const keyed = new Map();
const limit = (size / 10) | 0;
for (let i = 0; i < limit; i++) {
  const o = option(i);
  keyed.set(`${i % 500 | 0}:${o === null ? "N" : o}`, i);
}

process.stdout.write(`[${shown}, ${equal}, ${below}, ${lists}, ${ordered}, ${keyed.size | 0}]\n`);
