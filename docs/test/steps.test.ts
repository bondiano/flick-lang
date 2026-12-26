// Project courses: every state builds from the first, and each step's check answers as recorded.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { loadExercise, projectStates } from "../exercises/load.ts";
import { isStep, stepStates, type Files, type StepLayers } from "../exercises/steps.ts";
import { manifest } from "../exercises/project-files.ts";
import { evaluateStep, type StepOperations, type StepProblem } from "../src/playground/exercise.ts";
import { flick, problems, repo } from "./helpers/verify-example.ts";

const exercises = path.join(repo, "docs/exercises");
const topics = readdirSync(exercises, { withFileTypes: true })
  .filter((entry) => entry.isDirectory() && isStep(path.join(exercises, entry.name, "01")))
  .map((entry) => entry.name);
const env = { ...process.env, FLICK_STD_PATH: path.join(repo, "packages/std") };

const write = (dir: string, files: Files): void => {
  for (const [file, text] of Object.entries(files)) {
    mkdirSync(path.dirname(path.join(dir, file)), { recursive: true });
    writeFileSync(path.join(dir, file), text);
  }
};

const native = (dir: string, files: Files): StepOperations => {
  rmSync(dir, { recursive: true, force: true });
  write(dir, { ...files, "flick.toml": manifest });
  const found = (stderr: string): ReadonlyArray<StepProblem> =>
    problems(stderr).map(({ severity, code, message, path: file }) => ({ severity, code, message, file }));
  const run = (args: ReadonlyArray<string>) => {
    const out = spawnSync(flick, [...args, "--diagnostics", "json"], { cwd: dir, env, encoding: "utf8", timeout: 60_000 });
    if (out.error) throw out.error;
    return out;
  };
  return {
    check: async () => found(run(["check"]).stderr),
    tests: async (suite) => {
      write(dir, { "test/Suite.fl": suite });
      const out = run(["test", "--target", "js", "--runtime", "rt", "--reporter", "json", "--forbid-only"]);
      return { status: "exit", detail: String(out.status), lines: [{ stream: "stdout", text: out.stdout }], problems: found(out.stderr) };
    },
  };
};

assert.ok(topics.length > 0, "no project course");
for (const topic of topics) {
  for (const { id, starter, state } of projectStates(topic)) {
    test(`${id}: the starting point, the reference and a wrong answer`, async () => {
      const { check } = loadExercise(id);
      const dir = path.join(repo, "target/tmp/docs-steps", id);
      const start = await evaluateStep(check, native(path.join(dir, "start"), state.start));
      assert.equal(start.outcome, starter, start.detail);
      const solution = await evaluateStep(check, native(path.join(dir, "solution"), state.solution));
      assert.equal(solution.outcome, "passed", solution.detail);
      assert.ok(solution.cases.length > 0);
      const broken = await evaluateStep(check, native(path.join(dir, "broken"), state.broken));
      assert.equal(broken.outcome, "tests", broken.detail);
      const failed = broken.cases.find((one) => !one.passed);
      assert.match(failed?.message ?? "", /^expected /);
    });
  }
}

const layers = (step: Partial<StepLayers>): StepLayers => ({ starter: {}, solution: {}, broken: {}, edit: [], remove: [], ...step });

test("a step starts from the answer before it, with its own files and without those it removes", () => {
  const [, second] = stepStates([
    layers({ starter: { "src/A.fl": "todo", "src/Old.fl": "old" }, solution: { "src/A.fl": "a" }, edit: ["src/A.fl"] }),
    layers({ starter: { "src/B.fl": "b" }, solution: { "src/A.fl": "a2" }, broken: { "src/A.fl": "wrong" }, edit: ["src/A.fl"], remove: ["src/Old.fl"] }),
  ]);
  assert.deepEqual(second?.start, { "src/A.fl": "a", "src/B.fl": "b" });
  assert.deepEqual(second?.solution, { "src/A.fl": "a2", "src/B.fl": "b" });
  assert.deepEqual(second?.broken, { "src/A.fl": "wrong", "src/B.fl": "b" });
  assert.deepEqual(second?.written, ["src/A.fl"]);
});

test("a step that would lose the learner's code or names a file it lacks is refused", () => {
  const first = layers({ starter: { "src/A.fl": "todo" }, edit: ["src/A.fl"] });
  assert.throws(() => stepStates([first, layers({ starter: { "src/A.fl": "new" } })]), /step 2: src\/A.fl would replace what the learner wrote/);
  assert.throws(() => stepStates([first, layers({ remove: ["src/B.fl"] })]), /step 2: no src\/B.fl to remove/);
  assert.throws(() => stepStates([first, layers({ edit: ["src/B.fl"] })]), /step 2: the learner starts without src\/B.fl/);
  assert.throws(() => stepStates([first, layers({ solution: { "src/A.fl": "a" } })]), /step 2: src\/A.fl is not one of the learner's files/);
});

test("a step's check says what stops it, and gives every case", async () => {
  const rules = { export: "", argument_types: [], return_type: "", output: "", starter_error: "FLICK-R004", suite: "suite" };
  const problem = (code: string, severity = "error"): StepProblem => ({ code, severity, message: "why", file: "src/A.fl" });
  const report = (tests: ReadonlyArray<unknown>, detail: string) => ({ status: "exit", detail, lines: [{ stream: "stdout", text: JSON.stringify({ tests }) }], problems: [] });
  const one = { name: "a", status: "passed" };
  const answer = (found: ReadonlyArray<StepProblem>, tests: StepOperations["tests"] = async () => report([one], "0")) =>
    evaluateStep(rules, { check: async () => found, tests });
  assert.deepEqual(await answer([]), { outcome: "passed", detail: "", cases: [{ name: "a", passed: true, message: "" }] });
  assert.deepEqual(await answer([problem("FLICK-R004")]), { outcome: "fix-errors", detail: "src/A.fl: why", cases: [] });
  assert.equal((await answer([problem("FLICK-R004"), problem("FLICK-T003")])).outcome, "other-errors");
  assert.deepEqual(await answer([problem("FLICK-T051", "warning"), problem("FLICK-T022", "warning")]), { outcome: "todo", detail: "src/A.fl: why", cases: [] });
  assert.equal((await answer([problem("FLICK-T051", "warning")])).outcome, "passed");
  assert.deepEqual(await answer([], async () => ({ ...report([], "1"), problems: [problem("FLICK-R004")] })), { outcome: "missing", detail: "src/A.fl: why", cases: [] });
  const failed = { name: "b", status: "failed", message: "expected 1, got 2" };
  assert.deepEqual(await answer([], async () => report([one, failed], "1")), {
    outcome: "tests", detail: "", cases: [{ name: "a", passed: true, message: "" }, { name: "b", passed: false, message: "expected 1, got 2" }],
  });
  assert.equal((await answer([], async () => report([], "0"))).outcome, "tests");
});
