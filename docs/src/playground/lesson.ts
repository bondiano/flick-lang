/** Exercise facts and browser checks; Flick owns the lesson UI and its state. */
import { evaluateExercise, withSuite } from "./exercise.ts";
import { lessonData } from "./dom.ts";
import { check, compileExercise, runBuilt, runTestSuites } from "./compiler.ts";

let current: AbortController | undefined;

/** Stops the check of a source that has changed since. */
export const cancelLesson = (): void => current?.abort();

export const checkLesson = async (source: string, signal: AbortSignal): Promise<string> => {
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
  let outcome = "failed";
  try {
    const exercise = lessonData();
    if (!exercise) return outcome;
    let compilation: ReturnType<typeof compileExercise> | undefined;
    const compile = (): ReturnType<typeof compileExercise> => compilation ??= compileExercise(source, controller.signal);
    outcome = await evaluateExercise(exercise.check, {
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
        return runTestSuites(withSuite(source, suite), { reporter: "json", forbidOnly: true }, controller.signal);
      },
    });
  } catch { /* the outcome says how the check ended */ } finally {
    clearTimeout(timer);
    signal.removeEventListener("abort", stop);
  }
  if (expired) return "timeout";
  return controller.signal.aborted ? "stopped" : outcome;
};
