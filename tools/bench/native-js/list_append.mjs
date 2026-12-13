// Hand-written JavaScript counterpart of tools/bench/list_append.fl.
// Algorithm differences: tail-recursive `grow`, `sum` and `loop` are written as
// `for` / `while` loops, and `grow` uses persistent `Array.prototype.concat`
// matching Flick's JS target (the JS runtime is unchanged by #1058).
const size = 10000;
const rounds = 4;

const grow = (i0, n, base, acc0) => {
  let i = i0 | 0;
  let acc = acc0;
  while (i !== n) {
    acc = acc.concat([(base + i) | 0]);
    i = (i + 1) | 0;
  }
  return acc;
};

const sum = (xs) => {
  let acc = 0;
  for (let i = 0; i < xs.length; i++) {
    acc = (acc + xs[i]) | 0;
  }
  return acc;
};

const shared = grow(0, 500, 1, []);
let total = 0;
for (let r = 0; r < rounds; r++) {
  const built = grow(0, size, Math.imul(r, 13), []);
  const left = grow(0, 2000, (Math.imul(r, 7) + 1) | 0, shared);
  const right = grow(0, 2000, (Math.imul(r, 11) + 2) | 0, shared);
  const check = ((built.length | 0) + sum(built) + sum(left) + sum(right)) | 0;
  total = (total + check) | 0;
}
const sharedCheck = ((shared.length | 0) + sum(shared)) | 0;
process.stdout.write(`[${total}, ${sharedCheck}]\n`);
