// Hand-written JavaScript counterpart of tools/bench/projection_depth3.fl.
// Algorithm differences: uses JavaScript `Array.prototype.map` and `reduce`, and a `while`
// loop for tail-recursive `rounds`.
const total = 4000000;

const sum = (xs) => xs.reduce((acc, x) => ((acc + x) | 0) % 1000003 | 0, 0);

const rounds = (rows, left0, acc0) => {
  let left = left0 | 0;
  let acc = acc0 | 0;
  while (left !== 0) {
    acc = ((Math.imul(acc, 31) + sum(rows.map((r) => r.a.b.c))) | 0) % 1000003 | 0;
    left = (left - 1) | 0;
  }
  return acc;
};

const arg = process.argv[2];
const parsed = arg !== undefined && /^-?\d+$/.test(arg) ? Number.parseInt(arg, 10) : Number.NaN;
const size = Number.isInteger(parsed) ? parsed | 0 : 100000;
const rows = Array.from({ length: size }, (_, i) => ({ a: { b: { c: i | 0 } } }));
process.stdout.write(`${rounds(rows, (total / size) | 0, 0)}\n`);
