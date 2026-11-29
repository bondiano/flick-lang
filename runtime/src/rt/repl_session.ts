// Persistent Node.js REPL session runner on Flick's own `rt` runtime.
// Speaks the versioned framed CBOR stdio protocol (`flick:backend/session@0.1.0`),
// dynamically imports emitted ES module phrase chunks, runs effects/tasks under
// `Host.live` + installed `:handle`/`:provide` session context, captures per-phrase
// stdout/stderr, relays `interrupt` to the active `rt` fiber so Scope finalizers
// execute cleanly, and preserves `--enable-source-maps` `<repl:N>` stack traces.
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { type Cause, type Exit, hasInterruptsOnly, isDie, isFail } from "./cause.ts";
import { pretty } from "./entry.ts";
import { type Fiber, currentCtx, fork } from "./fiber.ts";
import { service } from "./handle.ts";
import { Layer, MemoMap, type Services, layerHooks, servicesOf, withServices } from "./layer.ts";
import { Owner, closeOwn, withOwner } from "./owner.ts";
import { FrameReader, PROTOCOL_VERSION, encodeFrame } from "./repl_cbor.ts";
import {
  type PrintLimits,
  type TypeDescriptor,
  encodeValue,
  parseValueShape,
  renderTypedError,
} from "./repl_value.ts";
import { hostLiveServices } from "./runner/host.ts";

interface HelloMessage {
  readonly op: "hello";
  readonly protocol_version: number;
  readonly mode?: string | undefined;
}
interface LoadMessage {
  readonly op: "load";
  readonly phrase_id: number;
  readonly module: string;
  readonly path: string;
}
interface EvalMessage {
  readonly op: "eval";
  readonly phrase_id: number;
  readonly module: string;
  readonly entry?: string | null | undefined;
  readonly is_task?: boolean | undefined;
  readonly show_entry?: string | null | undefined;
  readonly expected_type?: TypeDescriptor | null | undefined;
  readonly limits?: PrintLimits | null | undefined;
  readonly action?: string | null | undefined;
}
interface InterruptMessage {
  readonly op: "interrupt";
  readonly phrase_id?: number | null | undefined;
}
interface PingMessage {
  readonly op: "ping";
  readonly seq: number;
}
interface ShutdownMessage {
  readonly op: "shutdown";
}
type HostMessage =
  | HelloMessage
  | LoadMessage
  | EvalMessage
  | InterruptMessage
  | PingMessage
  | ShutdownMessage;

const isObj = (v: unknown): v is object => typeof v === "object" && v !== null;

const getStr = (o: object, k: string): string | undefined => {
  const v: unknown = Reflect.get(o, k);
  return typeof v === "string" ? v : undefined;
};

const getNum = (o: object, k: string): number | undefined => {
  const v: unknown = Reflect.get(o, k);
  return typeof v === "number" ? v : undefined;
};

const getBool = (o: object, k: string): boolean | undefined => {
  const v: unknown = Reflect.get(o, k);
  return typeof v === "boolean" ? v : undefined;
};

const callCallable = (fn: CallableFunction, args: ReadonlyArray<unknown>): unknown =>
  Reflect.apply(fn, undefined, args);

const parseLimits = (raw: unknown): PrintLimits | undefined => {
  if (!isObj(raw)) return undefined;
  const max_depth = getNum(raw, "max_depth");
  const max_list_items = getNum(raw, "max_list_items");
  const max_record_fields = getNum(raw, "max_record_fields");
  if (max_depth === undefined || max_list_items === undefined || max_record_fields === undefined) {
    return undefined;
  }
  return { max_depth, max_list_items, max_record_fields };
};

const parseHostMessage = (frame: unknown): HostMessage | undefined => {
  if (!isObj(frame)) return undefined;
  const op = getStr(frame, "op");
  switch (op) {
    case "hello": {
      const protocol_version = getNum(frame, "protocol_version");
      if (protocol_version === undefined) return undefined;
      return { op: "hello", protocol_version, mode: getStr(frame, "mode") };
    }
    case "load": {
      const phrase_id = getNum(frame, "phrase_id");
      const module = getStr(frame, "module");
      const path = getStr(frame, "path");
      if (phrase_id === undefined || module === undefined || path === undefined) return undefined;
      return { op: "load", phrase_id, module, path };
    }
    case "eval": {
      const phrase_id = getNum(frame, "phrase_id");
      const module = getStr(frame, "module");
      if (phrase_id === undefined || module === undefined) return undefined;
      const rawType: unknown = Reflect.get(frame, "expected_type");
      const expected_type: TypeDescriptor | undefined = isObj(rawType) && typeof getStr(rawType, "display") === "string"
        ? {
            display: getStr(rawType, "display") ?? "",
            opaque_name: getStr(rawType, "opaque_name"),
            is_function: getBool(rawType, "is_function"),
            error_display: getStr(rawType, "error_display"),
            shape: parseValueShape(Reflect.get(rawType, "shape")),
          }
        : undefined;
      return {
        op: "eval",
        phrase_id,
        module,
        entry: getStr(frame, "entry"),
        is_task: getBool(frame, "is_task"),
        show_entry: getStr(frame, "show_entry"),
        expected_type,
        limits: parseLimits(Reflect.get(frame, "limits")),
        action: getStr(frame, "action"),
      };
    }
    case "interrupt":
      return { op: "interrupt", phrase_id: getNum(frame, "phrase_id") };
    case "ping": {
      const seq = getNum(frame, "seq");
      if (seq === undefined) return undefined;
      return { op: "ping", seq };
    }
    case "shutdown":
      return { op: "shutdown" };
    default:
      return undefined;
  }
};

interface InstalledHandler {
  readonly fn: (body: unknown) => unknown;
  readonly returnsTask: boolean;
}

interface CaptureBuffer {
  stdout: string;
  stderr: string;
}

const HOST_CONSOLE_TAG = /*#__PURE__*/ service("Host.Console");
const UNHANDLED_RE = /^no handler of `([^`]+)` is in effect$/;
const REPL_URL_RE = /(?:file:\/\/\/[^\s()]*\/|\/[^\s()]*\/)(<repl:\d+>)/g;

const normalizeStack = (text: string): string => text.replace(REPL_URL_RE, "$1");

const formatDefect = (cause: Cause): { unhandled?: string; message: string } => {
  for (const r of cause.reasons) {
    if (isDie(r) && r.defect instanceof Error) {
      const match = UNHANDLED_RE.exec(r.defect.message);
      if (match?.[1] !== undefined) {
        return { unhandled: match[1], message: r.defect.message };
      }
    }
  }
  return { message: normalizeStack(pretty(cause)) };
};

const runFiber = (
  body: () => unknown,
  onFiber: (fiber: Fiber | undefined) => void,
): Promise<Exit> =>
  new Promise<Exit>((resolveExit) => {
    const fiber = fork(() => withOwner(body, "repl"), currentCtx());
    onFiber(fiber);
    fiber.observe((exit) => {
      onFiber(undefined);
      resolveExit(exit);
    });
  });

/** Starts the framed CBOR stdio REPL session loop in the current Node process. */
export const startReplSession = (protocolVersion = PROTOCOL_VERSION): void => {
  const protoWrite = process.stdout.write.bind(process.stdout);
  const rawStderrWrite = process.stderr.write.bind(process.stderr);
  const send = (message: unknown): void => {
    protoWrite(encodeFrame(message));
  };

  let activeCapture: CaptureBuffer | undefined;
  const captureStdout = (chunk: string | Uint8Array): boolean => {
    const text = typeof chunk === "string" ? chunk : Buffer.from(chunk).toString("utf8");
    if (activeCapture !== undefined) {
      activeCapture.stdout += text;
      return true;
    }
    return rawStderrWrite(text);
  };
  const captureStderr = (chunk: string | Uint8Array): boolean => {
    const text = typeof chunk === "string" ? chunk : Buffer.from(chunk).toString("utf8");
    if (activeCapture !== undefined) {
      activeCapture.stderr += text;
      return true;
    }
    return rawStderrWrite(text);
  };
  process.stdout.write = captureStdout;
  process.stderr.write = captureStderr;

  const baseHostServices: Services = hostLiveServices.map(([tag, impl]) =>
    tag === HOST_CONSOLE_TAG
      ? [
          HOST_CONSOLE_TAG,
          {
            stdout_line: (text: string): void => {
              captureStdout(`${text}\n`);
            },
            stderr_line: (text: string): void => {
              captureStderr(`${text}\n`);
            },
            stdout_write: (text: string): void => {
              captureStdout(text);
            },
          },
        ]
      : [tag, impl],
  );

  const loadedModules = new Map<number, object>();
  const activeHandlers: Array<InstalledHandler> = [];
  const activeServices: Array<readonly [tag: object, impl: unknown]> = [];
  const sessionDefects: Array<Cause> = [];
  const sessionOwner = new Owner(sessionDefects);
  const sessionMemo = new MemoMap(undefined);

  let activeFiber: Fiber | undefined;
  let shuttingDown = false;
  const queue: Array<HostMessage> = [];
  let processing = false;

  const wrapWithSession = (body: () => unknown): (() => unknown) => {
    let wrapped = body;
    for (let i = activeHandlers.length - 1; i >= 0; i--) {
      const h = activeHandlers[i];
      if (h === undefined) continue;
      const inner = wrapped;
      wrapped = h.returnsTask
        ? () => {
            const out = h.fn(() => inner());
            return typeof out === "function" ? callCallable(out, []) : out;
          }
        : () => h.fn(() => inner());
    }
    const allServices: Services = [...baseHostServices, ...activeServices];
    return () => withServices(allServices, wrapped);
  };

  const handleEval = async (msg: EvalMessage): Promise<void> => {
    const started = performance.now();
    const mod = loadedModules.get(msg.phrase_id);
    if (mod === undefined) {
      send({ op: "error", message: `phrase ${msg.phrase_id} was not loaded before eval` });
      return;
    }

    const capture: CaptureBuffer = { stdout: "", stderr: "" };
    activeCapture = capture;
    try {
      if (msg.entry === undefined || msg.entry === null) {
        send({
          op: "result",
          phrase_id: msg.phrase_id,
          outcome: { status: "declaration" },
          stdout: capture.stdout,
          stderr: capture.stderr,
          elapsed_ms: Math.round(performance.now() - started),
        });
        return;
      }

      const entryName = msg.entry;
      if (!Object.hasOwn(mod, entryName)) {
        send({
          op: "result",
          phrase_id: msg.phrase_id,
          outcome: { status: "fault", message: `export \`${entryName}\` not found in ${msg.module}` },
          stdout: capture.stdout,
          stderr: capture.stderr,
          elapsed_ms: Math.round(performance.now() - started),
        });
        return;
      }

      const rawExport: unknown = Reflect.get(mod, entryName);
      const action = msg.action ?? undefined;

      if (
        action === "install_handler_thunk" ||
        action === "install_handler_thunk_task" ||
        action === "install_handler_task" ||
        action === "install_handler_task_task"
      ) {
        if (typeof rawExport !== "function") {
          send({
            op: "result",
            phrase_id: msg.phrase_id,
            outcome: { status: "fault", message: "`:handle` expression did not evaluate to a function" },
            stdout: capture.stdout,
            stderr: capture.stderr,
            elapsed_ms: Math.round(performance.now() - started),
          });
          return;
        }
        const handlerFn = rawExport;
        activeHandlers.push({
          fn: (body: unknown): unknown => callCallable(handlerFn, [body]),
          returnsTask: action === "install_handler_thunk_task" || action === "install_handler_task_task",
        });
        send({
          op: "result",
          phrase_id: msg.phrase_id,
          outcome: { status: "declaration" },
          stdout: capture.stdout,
          stderr: capture.stderr,
          elapsed_ms: Math.round(performance.now() - started),
        });
        return;
      }

      if (action === "install_layer") {
        const exit = await runFiber(
          wrapWithSession(() => {
            const layer = rawExport instanceof Layer ? rawExport : layerHooks.adopt(rawExport);
            return layer.build(sessionMemo, sessionOwner);
          }),
          (f) => {
            activeFiber = f;
          },
        );
        const elapsed_ms = Math.round(performance.now() - started);
        if (exit.cause !== undefined) {
          emitExitFailure(msg.phrase_id, exit.cause, capture, elapsed_ms);
          return;
        }
        for (const entry of servicesOf(exit.value)) activeServices.push(entry);
        send({
          op: "result",
          phrase_id: msg.phrase_id,
          outcome: { status: "declaration" },
          stdout: capture.stdout,
          stderr: capture.stderr,
          elapsed_ms,
        });
        return;
      }

      const runExpr = (): unknown =>
        (msg.is_task || entryName === "__repl_eval_it") && typeof rawExport === "function"
          ? callCallable(rawExport, [])
          : rawExport;

      const exit = await runFiber(wrapWithSession(runExpr), (f) => {
        activeFiber = f;
      });
      const elapsed_ms = Math.round(performance.now() - started);
      if (exit.cause !== undefined) {
        emitExitFailure(msg.phrase_id, exit.cause, capture, elapsed_ms);
        return;
      }

      if (action === "let_bang") {
        const commit: unknown = Reflect.get(mod, "__repl_let_bang_commit");
        if (typeof commit === "function") {
          callCallable(commit, [exit.value]);
        }
        send({
          op: "result",
          phrase_id: msg.phrase_id,
          outcome: { status: "declaration" },
          stdout: capture.stdout,
          stderr: capture.stderr,
          elapsed_ms,
        });
        return;
      }

      let wireValue = encodeValue(exit.value, msg.expected_type, msg.limits);
      const rawShow: unknown = msg.show_entry ? Reflect.get(mod, msg.show_entry) : undefined;
      if (typeof rawShow === "function") {
        const showFn = rawShow;
        const showExit = await runFiber(wrapWithSession(() => callCallable(showFn, [exit.value])), (f) => {
          activeFiber = f;
        });
        if (showExit.cause === undefined && typeof showExit.value === "string") {
          wireValue = { kind: "shown", text: showExit.value };
        }
      }

      send({
        op: "result",
        phrase_id: msg.phrase_id,
        outcome: { status: "value", value: wireValue },
        stdout: capture.stdout,
        stderr: capture.stderr,
        elapsed_ms,
      });
    } finally {
      activeCapture = undefined;
    }
  };

  const emitExitFailure = (
    phrase_id: number,
    cause: Cause,
    capture: CaptureBuffer,
    elapsed_ms: number,
  ): void => {
    if (hasInterruptsOnly(cause)) {
      send({
        op: "interrupted",
        phrase_id,
        finalized: true,
        stdout: capture.stdout,
        stderr: capture.stderr,
        elapsed_ms,
      });
      return;
    }
    const failReason = cause.reasons.find(isFail);
    if (failReason !== undefined) {
      send({
        op: "result",
        phrase_id,
        outcome: { status: "typed_error", rendered: renderTypedError(failReason.error) },
        stdout: capture.stdout,
        stderr: capture.stderr,
        elapsed_ms,
      });
      return;
    }
    const defect = formatDefect(cause);
    if (defect.unhandled !== undefined) {
      send({
        op: "result",
        phrase_id,
        outcome: { status: "unhandled_effect", effect: defect.unhandled, op: "op" },
        stdout: capture.stdout,
        stderr: capture.stderr,
        elapsed_ms,
      });
      return;
    }
    send({
      op: "result",
      phrase_id,
      outcome: { status: "fault", message: defect.message },
      stdout: capture.stdout,
      stderr: capture.stderr,
      elapsed_ms,
    });
  };

  const handleMessage = async (msg: HostMessage): Promise<void> => {
    switch (msg.op) {
      case "hello":
        send({ op: "ready", protocol_version: protocolVersion });
        break;
      case "load": {
        const capture: CaptureBuffer = { stdout: "", stderr: "" };
        activeCapture = capture;
        try {
          const full = resolve(process.cwd(), msg.path);
          const imported: unknown = await import(pathToFileURL(full).href);
          if (!isObj(imported)) {
            send({ op: "error", message: `module ${msg.path} did not resolve to an object` });
            break;
          }
          loadedModules.set(msg.phrase_id, imported);
          send({ op: "loaded", phrase_id: msg.phrase_id });
        } catch (err) {
          const message = err instanceof Error ? normalizeStack(err.stack ?? err.message) : String(err);
          send({ op: "error", message });
        } finally {
          activeCapture = undefined;
        }
        break;
      }
      case "eval":
        await handleEval(msg);
        break;
      case "ping":
        send({ op: "pong", seq: msg.seq });
        break;
      case "interrupt":
        activeFiber?.interrupt(-1);
        break;
      case "shutdown": {
        shuttingDown = true;
        await runFiber(() => closeOwn(sessionOwner, { value: undefined, cause: undefined }), () => {});
        process.stdin.pause();
        process.exit(0);
      }
    }
  };

  const drainStep = (): void => {
    if (shuttingDown) {
      processing = false;
      return;
    }
    const next = queue.shift();
    if (next === undefined) {
      processing = false;
      return;
    }
    void handleMessage(next).finally(drainStep);
  };

  const drain = (): void => {
    if (processing) return;
    processing = true;
    drainStep();
  };

  const reader = new FrameReader();
  process.stdin.on("data", (chunk: Buffer) => {
    try {
      const frames = reader.push(chunk);
      for (const frame of frames) {
        const msg = parseHostMessage(frame);
        if (msg === undefined) {
          send({ op: "error", message: "invalid host protocol frame" });
          continue;
        }
        if (msg.op === "interrupt") {
          activeFiber?.interrupt(-1);
        } else {
          queue.push(msg);
        }
      }
      drain();
    } catch (err) {
      send({ op: "error", message: err instanceof Error ? err.message : String(err) });
    }
  });
  process.stdin.on("end", () => {
    if (!shuttingDown) process.exit(0);
  });
  process.stdin.resume();
};
