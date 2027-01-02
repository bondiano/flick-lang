/** Shared rules over compiler results. Browser and CI supply their own compiler ports. */
import { resolve } from "./loader.ts";
import { escape } from "@flick-lang/runtime/rt/effect/RegExp";
export interface ExerciseCheck {
  readonly export: string;
  readonly argument_types: ReadonlyArray<string>;
  readonly return_type: string;
  readonly output: string;
  /** The export runs (`->{}`): its result comes in an Effect that needs and fails with nothing. */
  readonly runs?: boolean;
  /** The code of the one error the starter has, which the learner is there to fix. */
  readonly starter_error: string;
  /** Tests the page does not show (`suite.fl`), which run with the answer's own. */
  readonly suite?: string;
}
export interface ExerciseDeclarations {
  readonly dts: string;
  readonly declarations?: Readonly<Record<string, string>>;
  readonly declarationEntry?: string;
}
export interface ExerciseOperations {
  check(): Promise<ReadonlyArray<{ readonly severity: string; readonly code: string }>>;
  compile(): Promise<ExerciseDeclarations>;
  run(): Promise<{ readonly status: string; readonly code: number; readonly lines: ReadonlyArray<{ readonly stream: string; readonly text: string }> }>;
  /** Runs the tests of the answer with `suite` added, with reporter=json and forbidOnly. */
  tests(suite: string): Promise<TestExecution>;
}

export interface TestExecution {
  readonly status: string;
  readonly detail: string;
  readonly lines: ReadonlyArray<{ readonly stream: string; readonly text: string }>;
}

/** `answer` with the hidden `suite`: its imports join the answer's, its tests follow the code. */
export const withSuite = (answer: string, suite: string): string => {
  const tests = suite.search(/^(?!import |$)/m);
  return `${answer.replace(/^import /m, () => `${suite.slice(0, tests).trimEnd()}\nimport `)}\n${suite.slice(tests)}`;
};

/** One test of a hidden suite, as `--reporter json` gives it. */
export interface TestCase {
  readonly name: string;
  readonly passed: boolean;
  /** What the matcher expected and got; empty for a test that passed. */
  readonly message: string;
}

/** The tests a run reported, without the name of their module; none when it did not get to report. */
export const testCases = (execution: TestExecution): ReadonlyArray<TestCase> => {
  try {
    const output = execution.lines.filter((line) => line.stream === "stdout").map((line) => line.text).join("").trim();
    const report: unknown = JSON.parse(output.slice(output.lastIndexOf("\n") + 1));
    if (typeof report !== "object" || report === null || !("tests" in report) || !Array.isArray(report.tests)) return [];
    return report.tests.map((test: unknown) => {
      if (typeof test !== "object" || test === null || !("name" in test) || typeof test.name !== "string" || !("status" in test)) throw new Error("not a test");
      return { name: test.name.replace(/^\w+ > /, ""), passed: test.status === "passed", message: "message" in test && typeof test.message === "string" ? test.message : "" };
    });
  } catch { return []; }
};

/** A clean compile or empty/skipped suite is not evidence that an answer passes. */
export const evaluateTestSuites = (execution: TestExecution): string => {
  const cases = testCases(execution);
  return execution.status === "exit" && execution.detail === "0" && cases.length > 0 && cases.every((test) => test.passed) ? "passed" : "tests";
};

/** The outcome of diagnostics that stop a check, or `undefined`. */
const refused = (problems: ReadonlyArray<{ readonly severity: string; readonly code: string }>, starterError: string): string | undefined => {
  const errors = problems.filter((problem) => problem.severity === "error");
  if (errors.length > 0) return errors.every((error) => error.code === starterError) ? "fix-errors" : "other-errors";
  // Other warnings are advice on style, which the compiler's own fixes can leave in a right answer.
  return problems.some((problem) => problem.code === "FLICK-T022") ? "todo" : undefined;
};

export interface StepProblem {
  readonly severity: string;
  readonly code: string;
  readonly message: string;
  /** The file it is in; empty for the hidden suite, which the learner does not see. */
  readonly file: string;
}
export interface StepOperations {
  /** The diagnostics of every module of the project. */
  check(): Promise<ReadonlyArray<StepProblem>>;
  /** Runs `suite` against the project, or says why it does not compile. */
  tests(suite: string): Promise<TestExecution & { readonly problems: ReadonlyArray<StepProblem> }>;
}
export interface StepResult {
  readonly outcome: string;
  /** The first problem that stopped the check, with its file; empty without one. */
  readonly detail: string;
  readonly cases: ReadonlyArray<TestCase>;
}

/** A step of a project course passes when its modules compile, hold no `todo`, and every test of its suite passes. */
export const evaluateStep = async (rules: ExerciseCheck, operations: StepOperations): Promise<StepResult> => {
  const first = (problems: ReadonlyArray<StepProblem>): string => {
    const error = problems.find((problem) => problem.severity === "error" || problem.code === "FLICK-T022");
    if (error === undefined) return "";
    return error.file === "" ? error.message : `${error.file}: ${error.message}`;
  };
  const problems = await operations.check();
  const outcome = refused(problems, rules.starter_error);
  if (outcome !== undefined) return { outcome, detail: first(problems), cases: [] };
  const execution = await operations.tests(rules.suite ?? "");
  // the suite names what the step asks for: an error in it says what the project lacks
  if (execution.problems.some((problem) => problem.severity === "error")) return { outcome: "missing", detail: first(execution.problems), cases: [] };
  return { outcome: evaluateTestSuites(execution), detail: "", cases: testCases(execution) };
};

export const evaluateExercise = async (rules: ExerciseCheck, operations: ExerciseOperations): Promise<string> => {
  const stopped = refused(await operations.check(), rules.starter_error);
  if (stopped !== undefined) return stopped;
  const generated = await operations.compile();
  const args = rules.argument_types.map((type) => `\\(\\s*[$\\w]+:\\s*${escape(type)}\\s*\\)\\s*=>\\s*`).join("");
  const value = escape(rules.return_type === "void" ? "undefined" : rules.return_type);
  // the Effect build declares `$Effect.Effect<…>`, Flick's own runtime `$Effect<…>`
  const result = rules.runs ? `\\$Effect(?:\\.Effect)?<${value},\\s*never,\\s*never>` : value;
  const entry = generated.declarationEntry ?? "Main.d.ts";
  const declarations = { ...generated.declarations, [entry]: generated.dts };
  const seen = new Set<string>();
  const matches = (file: string, name: string): boolean => {
    const key = `${file}\0${name}`;
    if (seen.has(key)) return false;
    seen.add(key);
    const text = declarations[file] ?? "";
    const signature = new RegExp(`^export declare const ${escape(name)}:\\s*${args}${result}\\s*;`, "m");
    if (signature.test(text)) return true;
    for (const reexport of text.matchAll(/^export\s*\{([^}]+)\}\s*from\s*"([^"]+)";/gm)) {
      const specifier = reexport[2] ?? "";
      if (!specifier.startsWith("./") && !specifier.startsWith("../")) continue;
      for (const exported of (reexport[1] ?? "").split(",")) {
        const [original, alias] = exported.trim().split(/\s+as\s+/);
        if (original && (alias ?? original) === name && matches(resolve(file, specifier).replace(/\.js$/, ".d.ts"), original)) return true;
      }
    }
    return false;
  };
  // The emitter appends $ to reserved JS names; Flick identifiers cannot contain $.
  if (!matches(entry, rules.export) && !matches(entry, `${rules.export}$`)) return "type";
  const execution = await operations.run();
  const outputMatches = execution.status === "exit" && execution.code === 0 && execution.lines.filter((line) => line.stream === "stdout").map((line) => line.text).join("").trim() === rules.output;
  if (!outputMatches) return "output";
  return rules.suite === undefined ? "passed" : evaluateTestSuites(await operations.tests(rules.suite));
};
