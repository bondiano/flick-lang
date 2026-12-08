// Hand-written JavaScript counterpart of tools/bench/scan.fl.
// Algorithm differences: `byChars` splits into UTF-16 code units with `text.split("")`,
// `byPlaces` reads `text.charCodeAt(at)` directly without `Option`, and tail-recursive
// `count` is a `while` loop.
const byChars = (text) => {
  if (text.length === 0) return false;
  const chars = text.split("");
  for (let i = 0; i < chars.length; i++) {
    const c = chars[i];
    if (c < "0" || c > "9") return false;
  }
  return true;
};

const byPlaces = (text) => {
  const length = text.length | 0;
  let at = 0;
  let ok = length > 0;
  while (ok && at < length) {
    const code = text.charCodeAt(at);
    ok = code >= 48 && code <= 57;
    at = (at + 1) | 0;
  }
  return ok;
};

const count = (i0, acc0) => {
  let i = i0 | 0;
  let acc = acc0 | 0;
  while (i !== 0) {
    const text = `12345678${i}`;
    acc = (acc + (byChars(text) ? 1 : 0) + (byPlaces(text) ? 1 : 0)) | 0;
    i = (i - 1) | 0;
  }
  return acc;
};

process.stdout.write(`${count(1000000, 0)}\n`);
