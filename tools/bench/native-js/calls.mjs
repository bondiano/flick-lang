// Hand-written JavaScript counterpart of tools/bench/calls.fl.
// Algorithm differences: the tail-recursive `sum` function is written as a `while` loop
// because JavaScript engines do not eliminate tail calls.
const fib = (n) => (n < 2 ? n : (fib((n - 1) | 0) + fib((n - 2) | 0)) | 0);

const mix = (x, y) => (x * x + y) / (x + 1.0);

const sum = (left0, acc0) => {
  let left = left0 | 0;
  let acc = acc0;
  while (left !== 0) {
    acc = mix(left % 100 | 0, acc) % 1000.0;
    left = (left - 1) | 0;
  }
  return acc;
};

process.stdout.write(`(${fib(32)}, ${Math.floor(sum(3000000, 0.0))})\n`);
