// Hand-written JavaScript counterpart of tools/bench/option.fl.
// Algorithm differences: uses `null` for `None` and the value itself for `Some`
// (and `{ ok, value, error }` for `Result`), with `for` / `while` loops for the
// folds and tail-recursive `rounds`.
const size = 300000;

const options = (seed) => {
  const out = new Array(size);
  for (let i = 0; i < size; i++) {
    const x = ((Math.imul(i, 1103515245) + seed) | 0) % 1000003 | 0;
    out[i] = (x % 3 | 0) === 0 ? null : x;
  }
  return out;
};

const halve = (x) => ((x % 2 | 0) === 0 ? { ok: true, value: (x / 2) | 0 } : { ok: false, error: "odd" });

const one = (value) => {
  const kept = value !== null && (value % 5 | 0) !== 0 && value > 10 ? value : null;
  const summed = kept !== null ? 7 : null;
  const paired = value !== null ? 11 : 13;
  const h = value !== null ? halve(value) : null;
  const halved = h !== null && h.ok ? (h.value - 1) | 0 : null;
  const evens = h !== null && h.ok ? h.value : null;
  const odds = h !== null && !h.ok ? h.error : null;
  const nested = value !== null ? { ok: false, error: value } : { ok: true, value: 5 };
  const chained = (21 % 7 | 0) !== 0 ? 22 : null;
  const found = value !== null && (value % 2 | 0) === 1 && summed === 17 ? 1 : 0;
  return (
    (summed ?? 0) +
    paired +
    (halved ?? 0) +
    (evens !== null ? evens % 3 | 0 : 1) +
    (odds !== null ? odds.length | 0 : 2) +
    (nested !== null ? 3 : 4) +
    (chained ?? 0) +
    (value !== null ? 1 : 0) +
    found
  ) | 0;
};

const all = (xs) => {
  const out = new Array(xs.length);
  for (let i = 0; i < xs.length; i++) {
    const v = xs[i];
    if (v === null) return null;
    out[i] = v;
  }
  return out;
};

const round = (seed) => {
  const xs = options(seed);
  let each = 0;
  for (let i = 0; i < xs.length; i++) {
    each = (each + one(xs[i])) | 0;
  }
  let total = 0;
  for (let i = 0; i < xs.length; i++) {
    const v = xs[i];
    if (v !== null) total = (total + v) | 0;
  }
  let first = 0;
  for (let i = 0; i < xs.length; i++) {
    if (xs[i] !== null) {
      first = xs[i];
      break;
    }
  }
  const filled = new Array(xs.length);
  for (let i = 0; i < xs.length; i++) {
    filled[i] = xs[i] ?? 1;
  }
  const whole = all(filled);
  const count = whole !== null ? whole.length | 0 : 0;
  return (each + total + first + count + (all(xs) === null ? 1 : 0)) | 0;
};

const rounds = (left0, acc0) => {
  let left = left0 | 0;
  let acc = acc0 | 0;
  while (left !== 0) {
    acc = (acc + round(left)) | 0;
    left = (left - 1) | 0;
  }
  return acc;
};

process.stdout.write(`${rounds(3, 0)}\n`);
