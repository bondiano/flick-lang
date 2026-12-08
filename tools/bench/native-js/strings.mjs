// Hand-written JavaScript counterpart of tools/bench/strings.fl.
// Algorithm differences: tail-recursive `grow` is written as a `while` loop, and string
// operations use standard JavaScript `Array` and `String` methods.
const grow = (i0, n, acc0) => {
  let i = i0 | 0;
  let acc = acc0;
  while (i !== n) {
    acc = `${acc}${i};`;
    i = (i + 1) | 0;
  }
  return acc;
};

const grown = grow(0, 20000, "");
const range = Array.from({ length: 200000 }, (_, i) => i | 0);
const joined = range.map((i) => `${Math.imul(i, 7)}`).join(",");
const parts = joined.split(",");
const replaced = joined.replaceAll("7", "seven");
const upper = replaced.toUpperCase();
process.stdout.write(
  `[${grown.length | 0}, ${parts.length | 0}, ${upper.length | 0}, ${upper.trim().length | 0}]\n`,
);
