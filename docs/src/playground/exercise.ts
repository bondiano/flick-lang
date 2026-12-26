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

/** A clean compile or empty/skipped suite is not evidence that an answer passes. */
export const evaluateTestSuites = (execution: TestExecution): string => {
  if (execution.status !== "exit" || execution.detail !== "0") return "tests";
  try {
    const output = execution.lines.filter((line) => line.stream === "stdout").map((line) => line.text).join("").trim();
    const report: unknown = JSON.parse(output.slice(output.lastIndexOf("\n") + 1));
    if (typeof report !== "object" || report === null || !("tests" in report) || !Array.isArray(report.tests)) return "tests";
    const tests: Array<unknown> = report.tests;
    if (tests.length === 0 || !tests.every((test) => typeof test === "object" && test !== null && "name" in test && typeof test.name === "string" && "status" in test && test.status === "passed")) return "tests";
    return "passed";
  } catch { return "tests"; }
};

export const evaluateExercise = async (rules: ExerciseCheck, operations: ExerciseOperations): Promise<string> => {
  const problems = await operations.check();
  const errors = problems.filter((problem) => problem.severity === "error");
  if (errors.length > 0) return errors.every((error) => error.code === rules.starter_error) ? "fix-errors" : "other-errors";
  // Other warnings are advice on style, which the compiler's own fixes can leave in a right answer.
  if (problems.some((problem) => problem.code === "FLICK-T022")) return "todo";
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
