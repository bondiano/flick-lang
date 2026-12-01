// Writes packages/core/src/String/NormalizeData.fl: the Unicode normalization
// tables (combining-class ranks, canonical and compatibility decompositions,
// and primary composites; Hangul syllables U+AC00..U+D7A3 are algorithmic) as
// Node (whose ICU the JS target uses) computes them, for the Flick body of
// `String.normalize`.
// Run from the repository root: `node tools/unicode-normalize/gen.mjs`; it
// formats the file with `flick fmt` of FLICK_BIN, target/debug/flick by default.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { writeFileSync } from "node:fs";

const out = "packages/core/src/String/NormalizeData.fl";
const isHangul = (cp) => cp >= 0xac00 && cp <= 0xd7a3;
const cps = (s) => Array.from(s, (c) => c.codePointAt(0));

const scalars = [];
for (let cp = 0; cp <= 0x10ffff; cp++) {
  if (cp < 0xd800 || cp > 0xdfff) scalars.push(cp);
}

// 64 printable ASCII characters without `"`, `\`, `{`, `}`, or spaces:
// 0..43 -> '0'..'[' (48..91), 44..63 -> 'a'..'t' (97..116).
const encodeDigit = (d) => String.fromCharCode(d < 44 ? 48 + d : 53 + d);
const decodeDigit = (c) => (c >= 97 ? c - 53 : c - 48);

const u24 = (n) => {
  assert.ok(Number.isInteger(n) && n >= 0 && n < 0x1000000, `out of u24 range: ${n}`);
  return (
    encodeDigit((n >> 18) & 63) +
    encodeDigit((n >> 12) & 63) +
    encodeDigit((n >> 6) & 63) +
    encodeDigit(n & 63)
  );
};

const readU24 = (s, i) =>
  ((decodeDigit(s.charCodeAt(i)) * 64 + decodeDigit(s.charCodeAt(i + 1))) * 64 +
    decodeDigit(s.charCodeAt(i + 2))) *
    64 +
  decodeDigit(s.charCodeAt(i + 3));

// Combining classes as canonical ordering ranks (1..k), matching tools/go-unicode/gen.mjs.
const reorders = (a, b) => (a + b).normalize("NFD") === b + a;
const nonstarters = scalars
  .filter((cp) => String.fromCodePoint(cp).normalize("NFD") === String.fromCodePoint(cp))
  .map((cp) => String.fromCodePoint(cp))
  .filter((c) => reorders("ͅ", c) || reorders(c, "̴") || c === "ͅ" || c === "̴");
nonstarters.sort((a, b) => (reorders(a, b) ? 1 : reorders(b, a) ? -1 : 0));

let maxRank = 0;
const classItems = nonstarters.map((c, i) => {
  if (i === 0 || reorders(c, nonstarters[i - 1]) || reorders(nonstarters[i - 1], c)) maxRank++;
  return [c.codePointAt(0), maxRank];
});
assert.ok(maxRank < 256, `rank exceeds byte: ${maxRank}`);
classItems.sort((a, b) => a[0] - b[0]);
assert.ok(classItems[0][0] >= 0x300, `unexpected nonstarter below U+0300: ${classItems[0][0]}`);

const classRuns = [];
for (const [cp, rank] of classItems) {
  const prev = classRuns[classRuns.length - 1];
  if (prev && prev[1] + 1 === cp && prev[2] === rank && cp - prev[0] < 255) prev[1] = cp;
  else classRuns.push([cp, cp, rank]);
}
const classData = classRuns.map(([lo, hi, rank]) => u24(lo) + u24((hi - lo) * 256 + rank)).join("");

// Shared pool of multi-codepoint decomposition targets, deduplicated when a sequence repeats.
const targetPool = [];
const interned = new Map();
const internTarget = (seq) => {
  assert.ok(seq.length >= 2 && seq.length < 64, `bad target length: ${seq.length}`);
  const key = seq.join(",");
  const hit = interned.get(key);
  if (hit !== undefined) return hit;
  const offset = targetPool.length;
  targetPool.push(...seq);
  const packed = offset * 64 + seq.length;
  interned.set(key, packed);
  return packed;
};

// Splits `[[cp, [targetCps...]], ...]` into 1-to-1 contiguous `[lo * 15 + span, targetLo]` runs
// (`span <= 14`) and multi-codepoint `[cp, offset * 64 + len]` specials.
const packMapping = (entries) => {
  const one = [];
  const multi = [];
  for (const [cp, seq] of entries) {
    if (seq.length === 1) one.push([cp, seq[0]]);
    else multi.push([cp, internTarget(seq)]);
  }
  const runs = [];
  for (const [cp, target] of one) {
    const prev = runs[runs.length - 1];
    if (prev && prev[1] + 1 === cp && prev[2] + (cp - prev[0]) === target && cp - prev[0] < 14) {
      prev[1] = cp;
    } else {
      runs.push([cp, cp, target]);
    }
  }
  return {
    runs: runs.map(([lo, hi, targetLo]) => u24(lo * 15 + (hi - lo)) + u24(targetLo)).join(""),
    specials: multi.map(([cp, slice]) => u24(cp) + u24(slice)).join(""),
    runCount: runs.length,
    specialCount: multi.length,
  };
};

const nfdEntries = [];
const compatEntries = [];
const compositeTriples = [];

for (const cp of scalars) {
  if (isHangul(cp)) continue;
  const s = String.fromCodePoint(cp);
  const d = s.normalize("NFD");
  if (d !== s) {
    const seq = cps(d);
    nfdEntries.push([cp, seq]);
    if (seq.length >= 2 && d.normalize("NFC") === s) {
      const last = seq[seq.length - 1];
      const prefix = cps(String.fromCodePoint(...seq.slice(0, -1)).normalize("NFC"));
      if (prefix.length === 1) compositeTriples.push([prefix[0], last, cp]);
    }
  } else {
    const kd = s.normalize("NFKD");
    if (kd !== s) compatEntries.push([cp, cps(kd)]);
  }
}

compositeTriples.sort((a, b) => (a[0] !== b[0] ? a[0] - b[0] : a[1] - b[1]));
const compositeData = compositeTriples.map(([a, b, comp]) => u24(a) + u24(b) + u24(comp)).join("");
const nfdPacked = packMapping(nfdEntries);
const compatPacked = packMapping(compatEntries);
const targetData = targetPool.map(u24).join("");

assert.equal(readU24(classData, 0), classRuns[0][0]);
assert.equal(readU24(compositeData, 0), compositeTriples[0][0]);

const text = `// Generated by tools/unicode-normalize/gen.mjs from Node ${process.version}: do not edit.
/// Compact Unicode ${process.versions.unicode} normalization tables as JS's \`normalize\`
/// computes them, with Hangul syllables (\`U+AC00..U+D7A3\`) handled
/// algorithmically in \`String.Normalize\`. Every integer is four base-64 ASCII
/// digits (\`0\`..\`[\` for \`0..43\`, \`a\`..\`t\` for \`44..63\`).
private module String.NormalizeData exposing (
  class_runs,
  composites,
  nfd_runs,
  nfd_specials,
  compat_runs,
  compat_specials,
  targets,
)

/// \`[lo, (hi - lo) * 256 + rank]\` pairs for non-zero canonical combining classes.
class_runs : String
let class_runs = "${classData}"

/// Sorted \`[starter, ch, composite]\` triples of primary canonical composites.
composites : String
let composites = "${compositeData}"

/// \`[lo * 15 + span, target_lo]\` runs of single-scalar canonical decompositions.
nfd_runs : String
let nfd_runs = "${nfdPacked.runs}"

/// \`[cp, offset * 64 + len]\` entries into \`targets\` for multi-scalar canonical decompositions.
nfd_specials : String
let nfd_specials = "${nfdPacked.specials}"

/// \`[lo * 15 + span, target_lo]\` runs of single-scalar compatibility decompositions on NFD-stable scalars.
compat_runs : String
let compat_runs = "${compatPacked.runs}"

/// \`[cp, offset * 64 + len]\` entries into \`targets\` for multi-scalar compatibility decompositions.
compat_specials : String
let compat_specials = "${compatPacked.specials}"

/// Concatenated scalar sequences referenced by \`nfd_specials\` and \`compat_specials\`.
targets : String
let targets = "${targetData}"
`;

writeFileSync(out, text);
const fmt = spawnSync(process.env.FLICK_BIN ?? "target/debug/flick", ["fmt", out], { stdio: "inherit" });
if (fmt.status !== 0) throw new Error(`flick fmt ${out} failed`);
console.log(
  `${out}: ${text.length} bytes (${classRuns.length} class runs, ${compositeTriples.length} composites, ` +
    `${nfdPacked.runCount}+${nfdPacked.specialCount} NFD, ${compatPacked.runCount}+${compatPacked.specialCount} compat, ` +
    `${targetPool.length} target scalars)`,
);
