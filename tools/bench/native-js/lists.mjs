// Hand-written JavaScript counterpart of tools/bench/lists.fl.
// Algorithm differences: uses JavaScript `Array` (`toSorted`, `filter`, `toReversed`)
// and `for` / `while` loops for the folds, `zip` + `map`, and tail-recursive `rounds`.
const size = 200000;

const numbers = (seed) => {
  const out = new Array(size);
  for (let i = 0; i < size; i++) {
    out[i] = ((Math.imul(i, 1103515245) + seed) | 0) % 1000003 | 0;
  }
  return out;
};

const round = (seed) => {
  const xs = numbers(seed);
  const sorted = xs.toSorted((a, b) => a - b);
  const evens = sorted.filter((x) => (x % 2 | 0) === 0);
  let total = 0;
  for (let i = 0; i < evens.length; i++) {
    total = (total + evens[i]) | 0;
  }
  const rev = xs.toReversed();
  let gapSum = 0;
  for (let i = 0; i < xs.length; i++) {
    gapSum = (gapSum + ((xs[i] - rev[i]) | 0)) | 0;
  }
  return (total + gapSum + (evens.length | 0)) | 0;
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
