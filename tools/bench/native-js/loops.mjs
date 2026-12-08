// Hand-written JavaScript counterpart of tools/bench/loops.fl.
// Algorithm differences: the tail-recursive `by_call` function is written as a `while` loop
// because JavaScript engines do not eliminate tail calls.
const turns = 50000000;

const byLoop = (n) => {
  let acc = 0;
  let i = n | 0;
  while (i > 0) {
    acc = (acc + (i % 7 | 0)) | 0;
    i = (i - 1) | 0;
  }
  return acc;
};

const byCall = (i0, acc0) => {
  let i = i0 | 0;
  let acc = acc0 | 0;
  while (i !== 0) {
    acc = (acc + (i % 7 | 0)) | 0;
    i = (i - 1) | 0;
  }
  return acc;
};

process.stdout.write(`${(byLoop(turns) + byCall(turns, 0)) | 0}\n`);
