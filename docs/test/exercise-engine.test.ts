import assert from "node:assert/strict";
import { test } from "node:test";
import { evaluateExercise, evaluateTestSuites, withSuite } from "../src/playground/exercise.ts";

const contract = { export: "length_of", argument_types: ["string"], return_type: "number", output: "5", starter_error: "FLICK-T003" };
const operations = {
  check: async () => [],
  compile: async () => ({ dts: "export declare const length_of: (text: string) => number;" }),
  run: async () => ({ status: "exit", code: 0, lines: [{ stream: "stdout", text: "5\n" }] }),
  tests: async (): Promise<never> => { throw new Error("no hidden suite to run"); },
};

test("hidden suites require actual passing cases, not compilation, skips or empty reports", async () => {
  const report = (tests: unknown, detail = "0", status = "exit") => ({
    status, detail, lines: [{ stream: "stdout", text: JSON.stringify({ tests }) + "\n" }],
  });
  assert.equal(evaluateTestSuites(report([{ name: "hidden > sum", status: "passed" }])), "passed");
  for (const execution of [
    report([]), report([{ name: "hidden > sum", status: "skipped" }]),
    report([{ name: "hidden > sum", status: "failed", kind: "setup" }], "1"),
    report([{ name: "hidden > sum", status: "passed" }], "", "stopped"),
    report([null]), report([{ status: "passed" }]),
    { status: "exit", detail: "0", lines: [] },
  ]) assert.equal(evaluateTestSuites(execution), "tests");
  const rules = { ...contract, suite: "suite" };
  const suites: Array<string> = [];
  assert.equal(await evaluateExercise(rules, { ...operations, tests: async (suite) => { suites.push(suite); return report([{ name: "hidden > sum", status: "passed" }]); } }), "passed");
  assert.deepEqual(suites, ["suite"]);
  assert.equal(await evaluateExercise(rules, { ...operations, tests: async () => report([]) }), "tests");
});

test("a hidden suite's imports join the answer's and its tests follow the code", () => {
  assert.equal(
    withSuite("module Main exposing (\n  main,\n)\n\nimport Host\n\nlet main () = ()\n", "import Test exposing (expect, to)\n\nsuite \"hidden\" {\n}\n"),
    "module Main exposing (\n  main,\n)\n\nimport Test exposing (expect, to)\nimport Host\n\nlet main () = ()\n\nsuite \"hidden\" {\n}\n",
  );
});
test("rules control signature and output, including compilable wrong answers", async () => {
  assert.equal(await evaluateExercise(contract, operations), "passed");
  assert.equal(await evaluateExercise(contract, { ...operations, run: async () => ({ status: "exit", code: 1, lines: [{ stream: "stdout", text: "5" }] }) }), "output");
  assert.equal(await evaluateExercise(contract, { ...operations, run: async () => ({ status: "exit", code: 0, lines: [{ stream: "stderr", text: "5" }] }) }), "output");
  assert.equal(await evaluateExercise({ ...contract, output: "6" }, operations), "output");
  assert.equal(await evaluateExercise({ ...contract, argument_types: ["number"] }, operations), "type");
  assert.equal(await evaluateExercise({ ...contract, export: "length.of" }, operations), "type");
  assert.equal(await evaluateExercise(contract, { ...operations, compile: async () => ({ dts: "export declare const other: { length_of: (text: string) => number; };" }) }), "type");
  assert.equal(await evaluateExercise(contract, { ...operations, check: async () => [{ severity: "error", code: "FLICK-T003" }] }), "fix-errors");
  assert.equal(await evaluateExercise(contract, { ...operations, run: async () => ({ status: "error", code: 1, lines: [{ stream: "stdout", text: "5" }] }) }), "output");
});

test("multiple arguments use Flick's curried declaration", async () => {
  assert.equal(await evaluateExercise({ ...contract, argument_types: ["string", "number"], return_type: "string" }, {
    ...operations,
    compile: async () => ({ dts: "export declare const length_of: (arg: string) => (arg: number) => string;" }),
  }), "passed");
});

test("a Unit result uses the emitted undefined type", async () => {
  assert.equal(await evaluateExercise({ ...contract, return_type: "void" }, {
    ...operations,
    compile: async () => ({ dts: "export declare const length_of: (arg: string) => undefined;" }),
  }), "passed");
});

test("reserved JavaScript export names use the compiler's dollar suffix", async () => {
  assert.equal(await evaluateExercise({ ...contract, export: "eval" }, {
    ...operations, compile: async () => ({ dts: "export declare const eval$: (arg: string) => number;" }),
  }), "passed");
});

test("re-exported signatures follow declaration files and reject cycles", async () => {
  const dts = 'export { length } from "./_flick/String.js";';
  const declarations = { "_flick/String.d.ts": "export declare const length: (arg: string) => number;" };
  const rules = { ...contract, export: "length" };
  assert.equal(await evaluateExercise(rules, { ...operations, compile: async () => ({ dts, declarations, declarationEntry: "Main.d.ts" }) }), "passed");
  assert.equal(await evaluateExercise(rules, { ...operations, compile: async () => ({ dts, declarations: { ...declarations, "_flick/String.d.ts": "export declare const length: (arg: number) => number;" }, declarationEntry: "Main.d.ts" }) }), "type");
  assert.equal(await evaluateExercise(rules, { ...operations, compile: async () => ({ dts, declarations: { ...declarations, "_flick/String.d.ts": 'export { length } from "../Main.js";' }, declarationEntry: "Main.d.ts" }) }), "type");
});

test("a running export returns its result in an Effect that needs and fails with nothing", async () => {
  const rules = { ...contract, runs: true };
  const declared = (dts: string) => ({ ...operations, compile: async () => ({ dts }) });
  assert.equal(await evaluateExercise(rules, declared("export declare const length_of: (arg: string) => $Effect.Effect<number, never, never>;")), "passed");
  assert.equal(await evaluateExercise(rules, declared("export declare const length_of: (arg: string) => $Effect<number, never, never>;")), "passed");
  assert.equal(await evaluateExercise(rules, declared("export declare const length_of: (arg: string) => $Effect<number, Invalid, never>;")), "type");
  assert.equal(await evaluateExercise(rules, declared("export declare const length_of: (arg: string) => number;")), "type");
  assert.equal(await evaluateExercise(contract, declared("export declare const length_of: (arg: string) => $Effect<number, never, never>;")), "type");
});


test("running contracts reject the wrong result, errors or requirements before executing", async () => {
  for (const effect of ["$Effect", "$Effect.Effect"]) {
    for (const result of ["string, never, never", "number, Invalid, never", "number, never, Database"]) {
      let ran = false;
      assert.equal(await evaluateExercise({ ...contract, runs: true }, {
        ...operations,
        compile: async () => ({ dts: `export declare const length_of: (arg: string) => ${effect}<${result}>;` }),
        run: async () => { ran = true; return operations.run(); },
      }), "type");
      assert.equal(ran, false);
    }
  }
});

test("running contracts require successful execution and expected stdout for both emitters", async () => {
  for (const effect of ["$Effect", "$Effect.Effect"]) {
    const compiled = { ...operations, compile: async () => ({ dts: `export declare const length_of: (arg: string) => ${effect}<number, never, never>;` }) };
    for (const execution of [
      { status: "exit", code: 0, lines: [{ stream: "stdout", text: "wrong" }] },
      { status: "exit", code: 1, lines: [{ stream: "stdout", text: "5" }] },
      { status: "error", code: 0, lines: [{ stream: "stdout", text: "5" }] },
      { status: "exit", code: 0, lines: [{ stream: "stderr", text: "5" }] },
    ]) {
      assert.equal(await evaluateExercise({ ...contract, runs: true }, { ...compiled, run: async () => execution }), "output");
    }
  }
});

test("the starter's own error, another error and a todo each have an outcome, and none is compiled", async () => {
  const expected = { severity: "error", code: "FLICK-T003" };
  const other = { severity: "error", code: "FLICK-T009" };
  const todo = { severity: "warning", code: "FLICK-T022" };
  for (const [problems, outcome] of [
    [[expected], "fix-errors"],
    [[expected, expected, todo], "fix-errors"],
    [[other], "other-errors"],
    [[expected, other], "other-errors"],
    [[todo], "todo"],
  ] as const) {
    let compiled = false;
    assert.equal(await evaluateExercise(contract, {
      ...operations,
      check: async () => problems,
      compile: async () => { compiled = true; return operations.compile(); },
    }), outcome);
    assert.equal(compiled, false);
  }
  // what the compiler's own fix for the starter of `options/02` leaves: a `match` that `Option.with_default` says shorter
  const advice = { severity: "warning", code: "FLICK-T051" };
  assert.equal(await evaluateExercise(contract, { ...operations, check: async () => [advice] }), "passed");
});
