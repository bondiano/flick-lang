// Hand-written JavaScript counterpart of tools/bench/bigint.fl.
// Algorithm differences: the tail-recursive `run` function is written as a `while` loop
// because JavaScript engines do not eliminate tail calls.
const step = (x) => (x * 6364136223846793005n + 1442695040888963407n) % 18446744073709551616n;

const run = (left0, x0, sum0) => {
  let left = left0 | 0;
  let x = x0;
  let sum = sum0;
  while (left !== 0) {
    sum += x % 1000n;
    x = step(x);
    left = (left - 1) | 0;
  }
  return sum;
};

process.stdout.write(`${run(400000, 1n, 0n)}\n`);
