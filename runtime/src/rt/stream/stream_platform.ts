// Platform I/O streams on Flick's own runtime: `Stream.read_file` (through
// `FileSystem.open` / `read_alloc`, closing the file once when the stream's
// scope closes) and `Stream.stdin` (paused-mode `process.stdin` over
// `Stdio.node`).
import { type Option, none, some } from "../../core/data.ts";
import { fail, raise } from "../cause.ts";
import { type Run } from "../fiber.ts";
import { implementation, service } from "../handle.ts";
import { nodeProcess } from "../node/builtins.ts";
import { fromNodeReadable } from "../node/streams.ts";
import { type Owner, inside } from "../owner.ts";
import { flickReadAlloc } from "../effect/FileSystem.ts";
import { systemError, systemErrorFromNode } from "../effect/PlatformError.ts";
import { isNodeStdio } from "../effect/Stdio.ts";
import { DONE_UNIT, RtStream, asOption, fromTransform, isStep } from "./pull_core.ts";

const FILE_SYSTEM = /*#__PURE__*/ service("FileSystem.FileSystem");
const STDIO = /*#__PURE__*/ service("Stdio.Stdio");

const DEFAULT_READ_CHUNK_SIZE = 64 * 1024;

export interface ReadOptions {
  readonly offset: Option<bigint>;
  readonly bytesToRead: Option<bigint>;
  readonly chunkSize: Option<number>;
}

interface ReadFileState {
  readonly path: string;
  readonly chunkSize: number;
  readonly scope: Owner;
  pos: bigint;
  remaining: bigint;
  file: unknown;
  opened: boolean;
}

const openFileForStream = (scope: Owner, path: string): unknown => {
  const fsImpl = implementation(FILE_SYSTEM);
  if (fsImpl === undefined || typeof fsImpl !== "object" || fsImpl === null) {
    return raise(
      fail(
        systemError("NotFound", "FileSystem", "readFile", {
          description: "FileSystem service not found",
          pathOrDescriptor: path,
        }),
      ),
    );
  }
  const openFn: unknown = Reflect.get(fsImpl, "open");
  if (typeof openFn !== "function") {
    return raise(
      fail(
        systemError("NotFound", "FileSystem", "readFile", {
          description: "FileSystem service does not implement open",
          pathOrDescriptor: path,
        }),
      ),
    );
  }
  const curried: unknown = Reflect.apply(openFn, undefined, [{ flag: none, mode: none, noFollow: false }]);
  if (typeof curried !== "function") {
    throw new TypeError("FileSystem.open must return a function of path");
  }
  return inside(scope, () => Reflect.apply(curried, undefined, [path]));
};

function* pullReadFileStep(state: ReadFileState): Run {
  if (!state.opened) {
    state.opened = true;
    const raw = openFileForStream(state.scope, state.path);
    state.file = isStep(raw) ? yield raw : raw;
  }
  const want =
    state.remaining >= 0n
      ? Number(state.remaining < BigInt(state.chunkSize) ? state.remaining : BigInt(state.chunkSize))
      : state.chunkSize;
  if (want <= 0) return DONE_UNIT;
  const opt = asOption(yield flickReadAlloc(want, some(state.pos), state.file));
  if (opt._tag !== "Some") return DONE_UNIT;
  const bytes = opt.value;
  if (!Array.isArray(bytes) || bytes.length === 0) return DONE_UNIT;
  state.pos += BigInt(bytes.length);
  if (state.remaining >= 0n) state.remaining -= BigInt(bytes.length);
  return [bytes];
}

/** `Stream.read_file options path`: reads chunks through `FileSystem.open`, closed when the run's scope ends. */
export const flickReadFile = (options: ReadOptions, path: string): RtStream => {
  const offset = options.offset._tag === "Some" ? options.offset.value : 0n;
  const remaining = options.bytesToRead._tag === "Some" ? options.bytesToRead.value : -1n;
  const chunkSize = options.chunkSize._tag === "Some" ? Math.max(1, options.chunkSize.value | 0) : DEFAULT_READ_CHUNK_SIZE;
  return new RtStream(
    fromTransform((_upstream, scope) => {
      const state: ReadFileState = {
        path,
        chunkSize,
        scope,
        pos: offset,
        remaining,
        file: undefined,
        opened: false,
      };
      return () => pullReadFileStep(state);
    }),
  );
};

/** `Stream.stdin`: paused-mode chunks from `process.stdin`, requiring `Stdio.node`. */
export const flickStdin: RtStream = /*#__PURE__*/ new RtStream(
  /*#__PURE__*/ fromTransform((upstream, scope) => {
    const stdio = implementation(STDIO);
    if (!isNodeStdio(stdio)) {
      return () =>
        raise(
          fail(
            systemError("NotFound", "Stdio", "stdin", {
              description: "the implementation of the service has no native streams",
              pathOrDescriptor: "stdin",
            }),
          ),
        );
    }
    const stream = fromNodeReadable(
      () => nodeProcess().stdin,
      (err) => systemErrorFromNode(err, "Stdio", "stdin", 0, "read"),
      undefined,
      false,
    );
    return stream.ch.transform(upstream, scope);
  }),
);
