// The reports that `revision-report.mjs` takes, and those it refuses.
//   node --test .github/scripts/revision-report.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { check } from "./revision-report.mjs";

const BASELINE = "a".repeat(40);
const CANDIDATE = "b".repeat(40);
const expected = (status) => ({
  status,
  baseline: BASELINE,
  candidate: CANDIDATE,
  compiler: "0.5.0",
});

const PROVED = { own: "proved", domain: "proved", guarantee: "proved", body: "proved" };
const PRESERVED = { module: "App.Stock", name: "take", outcome: "preserved", obligations: PROVED };
const CHANGED = {
  module: "App.Stock",
  name: "put",
  outcome: "changed",
  reason: "body",
  obligations: { ...PROVED, body: "refuted" },
  counterexample: { kind: "behavior", arguments: { n: "1" }, baseline: "0", candidate: "1" },
};
const REMOVED = { module: "App.Stock", name: "count", outcome: "changed", reason: "removed" };
const INCOMPLETE = { module: "App.Stock", name: "label", outcome: "incomplete", reason: "unproved" };

function event(functions, outcome, more = {}) {
  const count = (wanted) => functions.filter((found) => found.outcome === wanted).length;
  return {
    "schema-version": 1,
    type: "comparison",
    compiler: "0.5.0",
    domain: "PureTotalV2",
    baseline: { revision: "main", commit: BASELINE },
    candidate: { commit: CANDIDATE, dirty: false, digest: `sha256:${"0".repeat(64)}` },
    scope: { project: ".", paths: [] },
    outcome,
    selected: functions.length + 2,
    counts: {
      unchanged: 2,
      preserved: count("preserved"),
      changed: count("changed"),
      incomplete: count("incomplete"),
      added: count("added"),
    },
    functions,
    ...more,
  };
}

const line = (...events) => events.map((each) => `${JSON.stringify(each)}\n`).join("");
const good = event([PRESERVED], "preserved");

/** The one problem of a report. */
function problem(stream, status = 0, again = undefined) {
  const { problems } = check(stream, expected(status), again);
  assert.equal(problems.length, 1, JSON.stringify(problems));
  return problems[0];
}

test("a whole report is taken with the outcome it has", () => {
  for (const [functions, outcome, status] of [
    [[], "preserved", 0],
    [[PRESERVED], "preserved", 0],
    [[PRESERVED, CHANGED], "changed", 1],
    [[REMOVED, INCOMPLETE], "changed", 1],
    [[PRESERVED, INCOMPLETE], "incomplete", 1],
  ]) {
    const found = check(line(event(functions, outcome)), expected(status));
    assert.deepEqual(found.problems, [], outcome);
    assert.equal(found.event.outcome, outcome);
  }
  // a comparison comes after the diagnostics of a revision with an error
  const broken = { "schema-version": 1, type: "diagnostic", code: "FLICK-T001" };
  const incomplete = event([INCOMPLETE], "incomplete");
  assert.deepEqual(check(line(broken, incomplete), expected(1)).problems, []);
});

test("an absent, partial or repeated report is none", () => {
  assert.match(problem(""), /empty/);
  assert.match(problem("\n"), /empty/);
  assert.match(problem(line(good).slice(0, -20)), /cut off/);
  assert.match(problem(line(good, good)), /2 comparisons/);
  assert.match(problem(line({ type: "diagnostic" }), 1), /0 comparisons/);
});

test("a report of something else is stale", () => {
  const other = "c".repeat(40);
  const of = (more) => problem(line(event([PRESERVED], "preserved", more)));
  assert.match(of({ baseline: { commit: other } }), /baseline\.commit/);
  assert.match(of({ candidate: { ...good.candidate, commit: other } }), /candidate\.commit/);
  assert.match(of({ candidate: { ...good.candidate, dirty: true } }), /dirty/);
  assert.match(of({ candidate: { ...good.candidate, digest: "" } }), /digest/);
  assert.match(of({ compiler: "0.4.0" }), /compiler/);
  assert.match(of({ domain: "PureTotalV1" }), /domain/);
  assert.match(of({ "schema-version": 2 }), /schema-version/);
});

test("a report that contradicts itself or its process is refused", () => {
  assert.match(problem(line(good), 1), /exit code/);
  assert.match(problem(line(good), 143), /exit code/);
  assert.match(problem(line(event([CHANGED], "changed")), 0), /exit code/);
  assert.match(problem(line(event([INCOMPLETE], "preserved")), 1), /outcome/);
  assert.match(problem(line(event([PRESERVED], "preserved", { selected: 4 }))), /selected/);
  assert.match(problem(line(event([PRESERVED, PRESERVED], "preserved"))), /twice/);
  const counts = { ...good.counts, preserved: 0, incomplete: 1 };
  assert.equal(check(line({ ...good, counts }), expected(0)).problems.length, 2);
});

test("a function is what its obligations say", () => {
  const unproved = { ...PRESERVED, obligations: { ...PROVED, domain: "unproved" } };
  assert.match(problem(line(event([unproved], "preserved"))), /not proved/);
  const { counterexample: _, ...bare } = CHANGED;
  assert.match(problem(line(event([bare], "changed")), 1), /nothing shows it/);
  const { obligations: __, ...silent } = PRESERVED;
  assert.match(problem(line(event([silent], "preserved"))), /not proved/);
});

test("an empty selection proves nothing", () => {
  const counts = { unchanged: 0, preserved: 0, changed: 0, incomplete: 0, added: 0 };
  const none = { selected: 0, counts, reason: "empty-selection" };
  assert.deepEqual(check(line(event([], "incomplete", none)), expected(1)).problems, []);
  assert.equal(check(line(event([], "preserved", none)), expected(0)).problems.length, 2);
});

test("a second run has to say the same", () => {
  assert.deepEqual(check(line(good), expected(0), line(good)).problems, []);
  assert.match(problem(line(good), 0, line({ ...good, selected: 4 })), /something else/);
  assert.match(problem(line(good), 0, ""), /second run: the report is empty/);
});

test("the example workflow gives a pull request nothing to take", () => {
  const file = "../../examples/verified-refactoring/.github/workflows/prove.yml";
  const text = readFileSync(new URL(file, import.meta.url), "utf8");
  const steps = text.split("\n").filter((line) => !line.trimStart().startsWith("#"));
  const used = steps.flatMap((line) => line.match(/uses: (\S+)/)?.[1] ?? []);
  assert.ok(used.length > 0);
  for (const action of used) assert.match(action, /^[\w-]+\/[\w-]+@[0-9a-f]{40}$/);
  const all = steps.join("\n");
  assert.equal(all.match(/permissions:/g).length, 1);
  assert.match(all, /^permissions:\n  contents: read\n\n/m);
  assert.doesNotMatch(all, /pull_request_target|secrets|github\.token|GITHUB_TOKEN/);
  assert.match(all, /persist-credentials: false/);
  // a filter would let through what the command reads and the filter does not name
  assert.doesNotMatch(all, /paths(-ignore)?:/);
});
