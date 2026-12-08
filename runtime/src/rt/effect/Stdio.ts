// `Stdio.node` on Flick's own runtime, structured as a layer over an
// operation table so future host packages can reuse it directly.
import { fail, raise } from "../cause.ts";
import { args, flushStdout } from "../host.ts";
import { type Layer, memoizable } from "../layer.ts";
import { nodeProcess } from "../node/builtins.ts";
import { systemErrorFromNode } from "./PlatformError.ts";

export interface StdioOps {
  readonly args: (unit: undefined) => ReadonlyArray<string>;
  readonly stdin_is_terminal: (unit: undefined) => boolean;
  readonly stdout_is_terminal: (unit: undefined) => boolean;
  readonly stderr_is_terminal: (unit: undefined) => boolean;
  readonly write_stdout: (text: string) => undefined;
  readonly write_stderr: (text: string) => undefined;
}

const NODE_STDIO_MARK = /*#__PURE__*/ Symbol.for("flick/rt/node-stdio");

export const isNodeStdio = (impl: unknown): boolean =>
  typeof impl === "object" && impl !== null && Reflect.get(impl, NODE_STDIO_MARK) === true;

const isTty = (stream: object): boolean => Reflect.get(stream, "isTTY") === true;

export const makeNodeStdioOps = (): StdioOps => {
  const proc = nodeProcess();
  return {
    [NODE_STDIO_MARK]: true,
    args: () => args(),
    stdin_is_terminal: () => isTty(proc.stdin),
    stdout_is_terminal: () => isTty(proc.stdout),
    stderr_is_terminal: () => isTty(proc.stderr),
    write_stdout: (text: string) => {
      try {
        flushStdout();
        proc.stdout.write(text);
        return undefined;
      } catch (err) {
        return raise(fail(systemErrorFromNode(err, "Stdio", "stdout", 1, "write")));
      }
    },
    write_stderr: (text: string) => {
      try {
        flushStdout();
        proc.stderr.write(text);
        return undefined;
      } catch (err) {
        return raise(fail(systemErrorFromNode(err, "Stdio", "stderr", 2, "write")));
      }
    },
  } as StdioOps;
};

/** `Stdio.node`. */
export const flickNode = (key: object): Layer => memoizable(() => [[key, makeNodeStdioOps()]]);
