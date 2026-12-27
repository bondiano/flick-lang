/** Exercise facts and browser checks; Flick owns the lesson UI and its state. */
import { evaluateExercise, evaluateStep, withSuite, type StepResult } from "./exercise.ts";
import { lessonData } from "./dom.ts";
import { check, checkProject, compileExercise, runBuilt, runProjectTests, runTestSuites } from "./compiler.ts";

const hidden = { reporter: "json", forbidOnly: true } as const;

let current: AbortController | undefined;

/** Stops the check of a source that has changed since. */
export const cancelLesson = (): void => current?.abort();

export const checkLesson = async (source: string, signal: AbortSignal): Promise<StepResult> => {
  cancelLesson();
  const controller = current = new AbortController();
  const stop = (): void => controller.abort();
  signal.addEventListener("abort", stop, { once: true });
  let expired = false;
  const expire = (): void => { expired = true; controller.abort(); };
  // Preparation, execution and a hidden suite each have ten seconds; none can wait indefinitely.
  let timer = setTimeout(expire, 10_000);
  const restart = (): void => {
    controller.signal.throwIfAborted();
    clearTimeout(timer);
    timer = setTimeout(expire, 10_000);
  };
  const only = (outcome: string): StepResult => ({ outcome, detail: "", cases: [] });
  let result = only("failed");
  try {
    const exercise = lessonData();
    if (!exercise) return result;
    let compilation: ReturnType<typeof compileExercise> | undefined;
    const compile = (): ReturnType<typeof compileExercise> => compilation ??= compileExercise(source, controller.signal);
    result = exercise.project !== undefined ? await evaluateStep(exercise.check, {
      check: async () => (await checkProject(controller.signal)).flatMap(({ path, diagnostics }) =>
        // a diagnostic without a place is another module's, which `at` names
        diagnostics.map((one) => ({ ...one, file: one.start < 0 && one.at !== "" ? one.at : path }))),
      tests: async (suite) => {
        restart();
        const execution = await runProjectTests(suite, hidden, controller.signal);
        return { ...execution, problems: execution.diagnostics.map((one) => ({ ...one, file: one.start < 0 ? one.at : "" })) };
      },
    }) : only(await evaluateExercise(exercise.check, {
      check: () => check(source, controller.signal),
      compile,
      run: async () => {
        const { built } = await compile();
        restart();
        const execution = await runBuilt(built, controller.signal);
        return { ...execution, code: Number(execution.detail) };
      },
      tests: (suite) => {
        restart();
        return runTestSuites(withSuite(source, suite), hidden, controller.signal);
      },
    }));
  } catch { /* the outcome says how the check ended */ } finally {
    clearTimeout(timer);
    signal.removeEventListener("abort", stop);
  }
  if (expired) return only("timeout");
  return controller.signal.aborted ? only("stopped") : result;
};
