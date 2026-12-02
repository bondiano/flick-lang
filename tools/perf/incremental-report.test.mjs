import assert from "node:assert/strict";
import { test } from "node:test";
import { markdown, pairedResults } from "./incremental/report.mjs";

const environment = { type: "environment", schema: 1, rounds: 3, scenarios: ["wide"] };
const sample = (round, variant, wallMs) => ({
  type: "sample", name: "wide", round, variant, steps: [{ label: "edit", target: "go", wallMs, cleanMatch: true, observation: { stdout: "2017", diagnostics: [] } }],
});
const raw = [
  environment, sample(1, "baseline", 10), sample(1, "candidate", 5),
  sample(2, "candidate", 100), sample(2, "baseline", 50),
  sample(3, "baseline", 400), sample(3, "candidate", 100),
  { type: "end", failures: 0 },
];

test("compare within each round even when the variant order alternates", () => {
  const result = pairedResults(raw);
  assert.deepEqual(result.errors, []);
  const [row] = result.rows;
  assert.equal(row.baselineMs, 50);
  assert.equal(row.candidateMs, 100);
  assert.equal(row.speedup, 2);
  assert.equal(row.minSpeedup, 0.5);
  assert.equal(row.maxSpeedup, 4);
  assert.match(markdown(result), /≥2× met/);
});

test("incomplete or duplicated evidence cannot be reported as a successful run", () => {
  assert.throws(() => pairedResults(raw.slice(0, -1)), /incomplete/);
  assert.throws(() => pairedResults(raw.filter((_, i) => i !== 2)), /missing candidate/);
  assert.throws(() => pairedResults([raw[0], raw[1], ...raw.slice(1)]), /duplicate/);
  const unsupported = { ...raw[1], steps: [], unavailable: "missing counter" };
  const partial = pairedResults([raw[0], unsupported, ...raw.slice(2, -1), { ...raw.at(-1), unavailable: 1 }]);
  assert.equal(partial.errors.length, 1);
  assert.doesNotMatch(markdown(partial), /≥2× met/);
  assert.throws(() => pairedResults([raw[0], { ...raw[1], steps: [{ ...raw[1].steps[0], cleanMatch: false }] }, ...raw.slice(2)]), /invalid observation/);
});

test("different targets or behavior cannot be paired even when both pass their own clean oracle", () => {
  const altered = (row, changes) => ({ ...row, steps: [{ ...row.steps[0], ...changes }] });
  for (const changes of [{ target: "js" }, { observation: { stdout: "wrong", diagnostics: [] } }]) {
    assert.throws(() => pairedResults([raw[0], raw[1], altered(raw[2], changes), ...raw.slice(3)]), /differ between compilers/);
    assert.throws(() => pairedResults([raw[0], altered(raw[1], changes), altered(raw[2], changes), ...raw.slice(3)]), /differs between rounds/);
  }
});
