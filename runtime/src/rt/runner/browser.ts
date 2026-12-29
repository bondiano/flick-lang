// `Runner.Browser` on Flick's own runtime: runs `main` in a browser or a
// worker, where there are no signals and no exit code; what went wrong goes
// to the console. A page that mounts a program itself passes its `main` and
// the input it takes.
import { type Exit } from "../cause.ts";
import { conclude } from "../entry.ts";
import { type Fiber, currentCtx, fork } from "../fiber.ts";
import { withServices } from "../layer.ts";
import { reportedDefects, withOwner } from "../owner.ts";
import { browserLiveServices } from "./host.ts";

/** The running program, which a module replacement in development stops. */
let current: Fiber | undefined;

export const run = async <I>(main: (input: I) => unknown, input?: I): Promise<void> => {
  const fiber = fork(
    () =>
      withOwner(
        // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- a `main` without input takes `()`, which is `undefined`
        () => withServices(browserLiveServices, () => main(input as I)),
        "main",
      ),
    currentCtx(),
  );
  current = fiber;
  const exit = await new Promise<Exit>((resolve) => {
    fiber.observe(resolve);
  });
  // a replaced program was stopped on purpose
  if (current === fiber) conclude(exit, undefined, reportedDefects());
};

/** Stop the running program when its module is replaced. */
export const hotDispose = (): void => {
  const fiber = current;
  current = undefined;
  fiber?.interrupt(-1);
};
