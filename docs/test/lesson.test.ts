import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { loadExercise } from "../exercises/load.ts";
import { evaluateExercise, withSuite, type ExerciseOperations } from "../src/playground/exercise.ts";
import { problems } from "./helpers/verify-example.ts";
import { writeLocalProject } from "./helpers/verify-local-lesson.ts";

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.join(here, "../..");
const flick = process.env.FLICK_BIN ?? path.join(repo, "target/debug/flick");
const exerciseIds = readdirSync(path.join(repo, "docs/exercises"), { recursive: true, encoding: "utf8" }).map((name) => name.replaceAll("\\", "/")).filter((name) => name.endsWith("/check.toml")).map((name) => name.slice(0, -"/check.toml".length)).sort()
  // `steps.test.ts` checks the steps of a project
  .filter((id) => loadExercise(id).project === undefined);
const nativeOperations = (dir: string, rt = false): ExerciseOperations => ({
  check: async () => {
    const checked = spawnSync(flick, ["check", "Main.fl", "--diagnostics", "json"], { cwd: dir, encoding: "utf8" });
    if (checked.error) throw checked.error;
    const found = problems(checked.stderr);
    assert.equal(checked.status !== 0, found.some((problem) => problem.severity === "error"), checked.stderr);
    return found;
  },
  compile: async () => {
    execFileSync(flick, ["build", "Main.fl", "--declarations", "--out-dir", "build", ...(rt ? ["--runtime", "rt"] : [])], { cwd: dir });
    const output = path.join(dir, "build");
    const dts = readFileSync(path.join(output, "Main.d.ts"), "utf8");
    const names = readdirSync(output, { recursive: true, encoding: "utf8" }).map((name) => name.replaceAll("\\", "/")).filter((name) => name.endsWith(".d.ts") && name !== "Main.d.ts");
    const declarations = Object.fromEntries(names.map((name) => [name, readFileSync(path.join(output, name), "utf8")]));
    return { dts, declarations, declarationEntry: "Main.d.ts" };
  },
  run: async () => ({ status: "exit", code: 0, lines: [{ stream: "stdout", text: execFileSync("node", [path.join(here, "run-linked.ts"), path.join(dir, "build"), "flick-main.js"], { cwd: here, encoding: "utf8", timeout: 10_000 }) }] }),
  tests: async (suite) => {
    const project = path.join(dir, "suite");
    mkdirSync(path.join(project, "test"), { recursive: true });
    writeLocalProject(project);
    writeFileSync(path.join(project, "test/Main.fl"), withSuite(readFileSync(path.join(dir, "Main.fl"), "utf8"), suite));
    const tested = spawnSync(flick, ["test", "--target", "js", "--runtime", "rt", "--reporter", "json", "--forbid-only"], {
      cwd: project, encoding: "utf8", timeout: 60_000, env: { ...process.env, FLICK_STD_PATH: path.join(repo, "packages/std") },
    });
    if (tested.error) throw tested.error;
    // a suite that does not run says why here, and is not taken for one that fails
    assert.match(tested.stdout, /"tests"/, tested.stderr);
    return { status: "exit", detail: String(tested.status), lines: [{ stream: "stdout", text: tested.stdout }] };
  },
});
/** What the check answers to each file of an exercise; an exercise with a hidden suite has `overfit.fl`. */
const outcomes = { starter: "fix-errors", solution: "passed", broken: "output", overfit: "tests" } as const;
for (const id of exerciseIds) {
  test(`${id}: starter fails, solution passes, compilable wrong answers fail`, async () => {
    const exercise = loadExercise(id);
    assert.equal(existsSync(path.join(repo, "docs/exercises", id, "overfit.fl")), exercise.check.suite !== undefined, "overfit.fl comes with suite.fl");
    for (const [name, outcome] of Object.entries(outcomes)) {
      if (name === "overfit" && exercise.check.suite === undefined) continue;
      const dir = path.join(repo, "target/tmp/docs-lesson", id, name);
      rmSync(dir, { recursive: true, force: true });
      mkdirSync(dir, { recursive: true });
      writeFileSync(path.join(dir, "Main.fl"), readFileSync(path.join(repo, "docs/exercises", id, `${name}.fl`)));
      const result = await evaluateExercise(exercise.check, nativeOperations(dir));
      assert.equal(result, outcome, name);
    }
  });
}

test("native declarations resolve a primitive String re-export", async () => {
  const dir = path.join(repo, "target/tmp/docs-lesson/reexport");
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  writeFileSync(path.join(dir, "Main.fl"), 'module Main exposing (main, length)\nimport String exposing (length)\nimport Host\nimport Platform\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (length "Flick"))\n');
  assert.equal(await evaluateExercise({ export: "length", argument_types: ["string"], return_type: "number", output: "5", starter_error: "FLICK-T003" }, nativeOperations(dir)), "passed");
});

test("an export that runs is declared as an Effect by both emitters", async () => {
  // `->{State}` is the sealed row an export needs to run; no exercise's export needs one
  const source = "module Main exposing (main, letters)\nimport Host\nimport Platform\nimport Ref\nletters : String ->{State} Int\nlet letters text =\n  let seen = Ref.make 0\n  Ref.set seen (String.length text)\n  Ref.get seen\nmain : Unit ->{Host.Console, State} Unit\nlet main () = Platform.stdout_line (show (letters \"Flick\"))\n";
  const rules = { export: "letters", argument_types: ["string"], return_type: "number", output: "5", starter_error: "FLICK-T003" };
  for (const rt of [false, true]) {
    const dir = path.join(repo, "target/tmp/docs-lesson-runs", rt ? "rt" : "effect");
    rmSync(dir, { recursive: true, force: true });
    mkdirSync(dir, { recursive: true });
    writeFileSync(path.join(dir, "Main.fl"), source);
    assert.equal(await evaluateExercise({ ...rules, runs: true }, nativeOperations(dir, rt)), "passed");
    assert.equal(await evaluateExercise(rules, nativeOperations(dir, rt)), "type");
  }
});

test("exercise fixtures pass the same evaluator with the native rt emitter", async () => {
  const id = "effects/01";
  const exercise = loadExercise(id);
  for (const name of ["starter", "solution", "broken"]) {
    const dir = path.join(repo, "target/tmp/docs-lesson-rt", name);
    rmSync(dir, { recursive: true, force: true });
    mkdirSync(dir, { recursive: true });
    writeFileSync(path.join(dir, "Main.fl"), readFileSync(path.join(repo, "docs/exercises", id, `${name}.fl`)));
    assert.equal(await evaluateExercise(exercise.check, nativeOperations(dir, true)),
      name === "starter" ? "fix-errors" : name === "broken" ? "output" : "passed");
    if (name === "starter") {
      assert.equal(await evaluateExercise({ ...exercise.check, starter_error: "FLICK-T003" }, nativeOperations(dir, true)), "other-errors");
    }
  }
});
