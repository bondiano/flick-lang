// `Terminal.node` and `Terminal.node_quitting` on Flick's own runtime,
// structured as a layer over an operation table.
import { type Option, none } from "../../core/data.ts";
import { tag } from "../../tags.ts";
import { Raise, fail, raise } from "../cause.ts";
import { Suspend } from "../fiber.ts";
import { flushStdout } from "../host.ts";
import { type Layer, memoizable } from "../layer.ts";
import { nodeProcess, nodeReadline } from "../node/builtins.ts";
import { systemErrorFromNode } from "./PlatformError.ts";

export interface Key {
  readonly name: string;
  readonly ctrl: boolean;
  readonly meta: boolean;
  readonly shift: boolean;
}

export interface UserInput {
  readonly input: Option<string>;
  readonly key: Key;
}

export interface TerminalOps {
  readonly columns: (unit: undefined) => number;
  readonly rows: (unit: undefined) => number;
  readonly read_line: (unit: undefined) => unknown;
  readonly display: (text: string) => undefined;
}

const QUIT = /*#__PURE__*/ Object.freeze({ _tag: /*#__PURE__*/ tag("Terminal.QuitError.QuitError") });

const defaultShouldQuit = (input: UserInput): boolean =>
  input.key.ctrl && (input.key.name === "c" || input.key.name === "d");

const isTty = (stream: object): boolean => Reflect.get(stream, "isTTY") === true;

const readLineFromStdin = (
  proc: NodeJS.Process,
  shouldQuit: (input: UserInput) => boolean,
): Suspend =>
  new Suspend((resolve, reject) => {
    const stdin = proc.stdin;
    if (stdin.readableEnded || stdin.destroyed) {
      reject(new Raise(fail(QUIT)));
      return undefined;
    }
    const rl = nodeReadline().createInterface({
      input: stdin,
      terminal: isTty(stdin),
      crlfDelay: Infinity,
    });
    let settled = false;
    const cleanup = (): void => {
      rl.off("line", onLine);
      rl.off("close", onClose);
      rl.off("SIGINT", onSigint);
      rl.close();
    };
    const onLine = (line: string): void => {
      if (settled) return;
      settled = true;
      cleanup();
      resolve(line);
    };
    const onClose = (): void => {
      if (settled) return;
      settled = true;
      cleanup();
      reject(new Raise(fail(QUIT)));
    };
    const onSigint = (): void => {
      const quit = shouldQuit({
        input: none,
        key: { name: "c", ctrl: true, meta: false, shift: false },
      });
      if (quit) onClose();
    };
    rl.once("line", onLine);
    rl.once("close", onClose);
    rl.on("SIGINT", onSigint);
    return () => {
      if (settled) return;
      settled = true;
      cleanup();
    };
  });

export const makeNodeTerminalOps = (
  shouldQuit: Option<(input: UserInput) => boolean>,
): TerminalOps => {
  const proc = nodeProcess();
  const quitCheck = shouldQuit._tag === "Some" ? shouldQuit.value : defaultShouldQuit;
  return {
    columns: () => (proc.stdout.isTTY ? (proc.stdout.columns ?? 0) | 0 : 0),
    rows: () => (proc.stdout.isTTY ? (proc.stdout.rows ?? 0) | 0 : 0),
    read_line: () => readLineFromStdin(proc, quitCheck),
    display: (text: string) => {
      try {
        flushStdout();
        proc.stdout.write(text);
        return undefined;
      } catch (err) {
        return raise(fail(systemErrorFromNode(err, "Terminal", "display", 1, "write")));
      }
    },
  };
};

/** `Terminal.node` and `Terminal.node_quitting`. */
export const flickNode = (
  key: object,
  shouldQuit: Option<(input: UserInput) => boolean>,
): Layer => memoizable(() => [[key, makeNodeTerminalOps(shouldQuit)]]);
