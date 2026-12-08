// Hand-written JavaScript counterpart of tools/bench/bytesize.fl.
// Algorithm differences: JavaScript has no built-in `ByteSize` package, so exact-byte
// arithmetic, formatting and parsing are written over `BigInt`, `Number` and `String`.
const SYMBOLS = [
  "B", "kB", "MB", "GB", "TB", "PB", "EB", "ZB", "YB", "RB", "QB",
  "KiB", "MiB", "GiB", "TiB", "PiB", "EiB", "ZiB", "YiB",
];
const WORDS = [
  "byte", "kilobyte", "megabyte", "gigabyte", "terabyte", "petabyte",
  "exabyte", "zettabyte", "yottabyte", "ronnabyte", "quettabyte",
  "kibibyte", "mebibyte", "gibibyte", "tebibyte", "pebibyte",
  "exbibyte", "zebibyte", "yobibyte",
];
const SAFE_BYTES = 9007199254740991n;
const UNIT_KIB = 11;
const UNIT_MIB = 12;

const FACTORS = Array.from({ length: 19 }, (_, at) =>
  at <= 10 ? 1000n ** BigInt(at) : 1024n ** BigInt(at - 10),
);
const TENS = Array.from({ length: 31 }, (_, n) => 10n ** BigInt(n));
const NAMED = [];
for (let at = 0; at < 19; at++) {
  const factor = FACTORS[at];
  const word = WORDS[at];
  NAMED.push(
    { name: SYMBOLS[at], factor },
    { name: word, factor },
    { name: `${word}s`, factor },
  );
}

const factorAt = (at) => (at >= 0 && at < FACTORS.length ? FACTORS[at] : 1n);
const tenTo = (n) => (n >= 0 && n < TENS.length ? TENS[n] : 10n ** BigInt(n));

const isDigits = (s) => {
  if (s.length === 0) return false;
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    if (c < 48 || c > 57) return false;
  }
  return true;
};

const scaled = (quantity, by) => {
  let mantissa = quantity;
  let power = 0;
  const eParts = quantity.split("e");
  if (eParts.length === 2) {
    mantissa = eParts[0];
    const expStr = eParts[1].startsWith("+") ? eParts[1].slice(1) : eParts[1];
    const p = Number.parseInt(expStr, 10);
    if (!Number.isInteger(p)) return null;
    power = p;
  }
  let whole = mantissa;
  let fraction = "";
  let pointed = false;
  const dParts = mantissa.split(".");
  if (dParts.length === 2) {
    whole = dParts[0];
    fraction = dParts[1];
    pointed = true;
  }
  if (!isDigits(whole) || (pointed && !isDigits(fraction))) return null;
  const num = BigInt(whole + fraction);
  const shift = power - fraction.length;
  if (shift >= 0) return tenTo(shift) * num * by;
  const prod = num * by;
  const div = tenTo(-shift);
  return prod % div === 0n ? prod / div : null;
};

const counted = (unit, n) => {
  if (!Number.isFinite(n) || n < 0) return null;
  const f = factorAt(unit);
  if (Number.isSafeInteger(n)) {
    const c = BigInt(n) * f;
    return c <= SAFE_BYTES ? c : null;
  }
  const c = scaled(String(n), f);
  return c !== null && c <= SAFE_BYTES ? c : null;
};

const kibibytes = (n) => counted(UNIT_KIB, n);

const rounded = (value, by, scale) => (2n * value * scale + by) / (2n * by);

const written = (value, at, precision, zeros) => {
  const scale = tenTo(precision);
  const amount = rounded(value, factorAt(at), scale);
  const whole = amount / scale;
  const rem = (amount % scale).toString().padStart(precision, "0");
  const fraction = zeros ? rem : rem.replace(/0+$/, "");
  if (precision === 0 || fraction.length === 0) return `${whole} ${SYMBOLS[at]}`;
  return `${whole}.${fraction} ${SYMBOLS[at]}`;
};

const reached = (value, least, at0) => {
  let at = at0;
  while (at > least && value < factorAt(at)) at--;
  return at;
};

const formatSize = (opt, value) => {
  const wanted = opt.precision === null ? 2 : opt.precision;
  const precision = Math.max(0, Math.min(20, wanted));
  const zeros = opt.trailingZeros === true;
  if (opt.unit !== null) return written(value, opt.unit, precision, zeros);
  if (value === 0n) return "0 B";
  const first = opt.binary ? 10 : 0;
  const last = opt.binary ? 18 : 10;
  const step = opt.binary ? 1024n : 1000n;
  const at = reached(value, first, last);
  const by = at === first ? 1n : factorAt(at);
  const sc = tenTo(precision);
  const shown0 = at < last && rounded(value, by, sc) >= step * sc ? at + 1 : at;
  const shown = shown0 === first ? 0 : shown0;
  return written(value, shown, precision, zeros);
};

const fromString = (text) => {
  const trimmed = text.trim();
  let qLen = 0;
  while (qLen < trimmed.length) {
    const c = trimmed.charCodeAt(qLen);
    if (c === 46 || (c >= 48 && c <= 57)) qLen++;
    else break;
  }
  const quantity = trimmed.slice(0, qLen);
  const unit = trimmed.slice(qLen).trim();
  for (let i = 0; i < NAMED.length; i++) {
    if (NAMED[i].name === unit) return scaled(quantity, NAMED[i].factor);
  }
  return null;
};

const toUnit = (unit, b) => Number(b) / Number(factorAt(unit));
const maxSize = (that, self) => (self > that ? self : that);
const sumSize = (that, self) => self + that;
const divideSize = (divisor, self) =>
  Number.isSafeInteger(divisor) && divisor >= 1 ? self / BigInt(divisor) : null;

const defaultFormat = { precision: null, trailingZeros: null, binary: true, unit: null };
const decimalFormat = { precision: 3, trailingZeros: null, binary: false, unit: null };
const size = 100000;

const number = (i) => {
  const n = ((Math.imul(i, 1103515245) + 12345) | 0) % 1000003 | 0;
  return n < 0 ? (0 - n) | 0 : n;
};

const one = (i) => {
  const n = number(i);
  const made = kibibytes(n / 8) ?? 0n;
  const text = formatSize(decimalFormat, made);
  const read = fromString(text) ?? 0n;
  const larger = sumSize(made, maxSize(read, made));
  const half = divideSize(2, larger) ?? 0n;
  return (
    (text.length | 0) +
    (formatSize(defaultFormat, half).length | 0) +
    (half < made ? 1 : 0) +
    (toUnit(UNIT_MIB, read) > 1 ? 2 : 0)
  ) | 0;
};

const range = Array.from({ length: size }, (_, i) => i | 0);
const result = range.reduce((acc, i) => (acc + one(i)) | 0, 0);
process.stdout.write(`${result}\n`);
