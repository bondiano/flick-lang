// Runs the program of the editor on the VM of the browser REPL, which stops at
// the steps of a machine: the compiled JavaScript of the Run button cannot.
import type { SaveSourceResult, SubmitResult, VmWorkerEvent, VmWorkerOperation } from "../repl/protocol.ts";
import { WorkerClient } from "../repl/worker-client.ts";
import type { Debugger } from "../statechart/statechart.ts";
import { surroundings } from "./compiler.ts";

interface Run {
  readonly worker: WorkerClient<VmWorkerOperation, VmWorkerEvent>;
  /** What the program has printed since the last answer. */
  printed: string;
}

/** One program at a time, in a worker that ends with it. */
let current: Run | undefined;

// A program that waits for its reader takes no time of its own, so only its
// work has a limit: that of the Run button.
const LIMITS = { fuel: 100_000_000, heapBytes: 32 * 1024 * 1024, wallTimeMs: Number.MAX_SAFE_INTEGER, maxStackDepth: 512 };

const spawn = (): Worker => new Worker(new URL("../repl/vm.worker.ts", import.meta.url), { type: "module" });

const running = (): Run => {
  if (current === undefined) throw new Error("the program has ended");
  return current;
};

/** Ends `run`. One that another has replaced leaves that one alone. */
const leave = (run = current): void => {
  run?.worker.terminate();
  if (current === run) current = undefined;
};

const submit = ({ worker }: Run, input: string): Promise<SubmitResult> => worker.request<SubmitResult>({ action: "submit", input });

const command = ({ worker }: Run, input: string): Promise<SubmitResult> => worker.request<SubmitResult>({ action: "debug", input });

const debug = async (run: Run, input: string): Promise<SubmitResult> => {
  const result = await command(run, input);
  if (result.outcome.kind === "fault") throw new Error(result.outcome.message);
  return result;
};

/** Why the program ended, when `main` did not return. */
const reason = (outcome: SubmitResult["outcome"]): string => {
  switch (outcome.kind) {
    case "value":
    case "declaration":
    case "let_bang":
      return "";
    case "diagnostics":
      return (outcome.diagnostics[0] as { readonly message?: string } | undefined)?.message ?? "the program does not check";
    case "typed_error":
      return outcome.rendered;
    case "unhandled_effect":
      return `nothing handles ${outcome.effect}.${outcome.op}`;
    case "capability_denied":
      return `the page does not give ${outcome.capability}`;
    case "limit_exceeded":
    case "fault":
      return outcome.message;
    case "interrupted":
      return "interrupted";
    case "debugger":
      return outcome.text;
  }
};

/** Where the program is, as the view reads it. */
const told = (run: Run, { outcome, machineStep }: SubmitResult): string => {
  const output = run.printed;
  run.printed = "";
  const stopped = outcome.kind === "debugger";
  if (!stopped) leave(run);
  return JSON.stringify({
    at: stopped ? "stopped" : "ended",
    step: machineStep ?? undefined,
    why: stopped && machineStep != null ? "" : reason(outcome),
    output,
  });
};

const start = async (run: Run, module: string, source: string): Promise<string> => {
  const { packages, alone } = surroundings();
  if (!alone) throw new Error("only a program of one file can be stopped in a page");
  const main = /^module\s+([\w.]+)/m.exec(source)?.[1] ?? "Main";
  const { worker } = run;
  await worker.request({ action: "init", config: LIMITS });
  const seen = await worker.request<{ readonly packages: ReadonlyArray<string> }>({ action: "select_packages", packages });
  const missing = packages.filter((name) => !seen.packages.includes(name));
  if (missing.length > 0) throw new Error(`the VM of a page cannot run a program with ${missing.join(", ")}`);
  const saved = await worker.request<SaveSourceResult>({ action: "save_program", module: main, text: source });
  if (!saved.ok) throw new Error(saved.diagnostics.find((one) => one.severity === "error")?.message ?? "the program does not check");
  // the VM has the code of the machine once a phrase has named `main`
  const loaded = await submit(run, `${main}.main`);
  if (loaded.outcome.kind !== "value") return told(run, loaded);
  await debug(run, `:break machine ${module}`);
  return told(run, await submit(run, `${main}.main ()`));
};

export const controlled: Debugger = {
  here: true,
  async drive({ what, module, source }) {
    switch (what) {
      case "start": {
        leave();
        const print = (text: string): void => { run.printed += text; };
        const run: Run = { worker: new WorkerClient(spawn, print, print), printed: "" };
        current = run;
        return start(run, module, source).catch((error: unknown) => {
          leave(run);
          throw error;
        });
      }
      case "finish":
      case "go": {
        const run = running();
        if (what === "finish") await debug(run, ":delete 1");
        return told(run, await command(run, ":continue"));
      }
      case "leave":
        leave();
        return "";
      case "pause":
        throw new Error("a page cannot pause a program that runs");
    }
  },
};
