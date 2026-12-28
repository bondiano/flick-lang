// Persistent live `rt` JavaScript REPL evaluator (#1029).
// Reuses `docs/src/playground/loader.ts` incremental module linking and
// `@flick-lang/runtime/rt` (`repl_value.ts`, `fiber.ts`, `layer.ts`, `owner.ts`,
// `handle.ts`, `cause.ts`, `entry.ts`) — never forks the runtime.

import { type Cause, type Exit, flushStdout, hasInterruptsOnly, isDie, isFail } from "@flick-lang/runtime/rt/cause";
import { pretty } from "@flick-lang/runtime/rt/entry";
import { type Fiber, currentCtx, fork } from "@flick-lang/runtime/rt/fiber";
import { service } from "@flick-lang/runtime/rt/handle";
import { Layer, MemoMap, type Services, layerHooks, servicesOf, withServices } from "@flick-lang/runtime/rt/layer";
import { Owner, closeOwn, withOwner } from "@flick-lang/runtime/rt/owner";
import { encodeValue, renderTypedError } from "@flick-lang/runtime/rt/repl_value";
import { type LinkCache, type Namespace, createLinkCache, link, packages } from "../playground/loader.ts";
import { browserMonotonicNanos, browserRandomNext } from "./browser-host.ts";
import type {
  CompiledPhrasePayload,
  LetBangBinderValue,
  PrintLimits,
  ReplEvalOutcome,
  WireValue,
} from "./protocol.ts";
import { formatWireValue } from "./value.ts";

export interface JsReplRuntimeOptions {
  readonly loadPackage: (spec: string) => Promise<Namespace>;
  readonly toModuleUrl: (code: string) => string;
  readonly onStdout?: ((text: string) => void) | undefined;
  readonly onStderr?: ((text: string) => void) | undefined;
  readonly revokeUrl?: ((url: string) => void) | undefined;
}

export interface JsEvalOptions {
  readonly ephemeral?: boolean | undefined;
}

export interface JsReplRuntime {
  evalChunk(
    compiled: CompiledPhrasePayload,
    limits?: PrintLimits,
    evalOptions?: JsEvalOptions,
  ): Promise<ReplEvalOutcome>;
  interrupt(): void;
  reset(): Promise<void>;
}

interface InstalledHandler {
  readonly fn: (body: unknown) => unknown;
  readonly returnsTask: boolean;
}

const HOST_CONSOLE_TAG = /*#__PURE__*/ service("Host.Console");
const HOST_CLOCK_TAG = /*#__PURE__*/ service("Host.Clock");
const HOST_RANDOM_TAG = /*#__PURE__*/ service("Host.Random");
const HOST_ENVIRONMENT_TAG = /*#__PURE__*/ service("Host.Environment");
const UNHANDLED_RE = /^no handler of `([^`]+)` is in effect$/;

const callCallable = (fn: CallableFunction, args: ReadonlyArray<unknown>): unknown =>
  Reflect.apply(fn, undefined, args);

const formatDefect = (cause: Cause): { readonly unhandled?: string; readonly message: string } => {
  for (const r of cause.reasons) {
    if (isDie(r) && r.defect instanceof Error) {
      const match = UNHANDLED_RE.exec(r.defect.message);
      if (match?.[1] !== undefined) {
        return { unhandled: match[1], message: r.defect.message };
      }
    }
  }
  return { message: pretty(cause) };
};

const runFiber = (
  body: () => unknown,
  onFiber: (fiber: Fiber | undefined) => void,
): Promise<Exit> =>
  new Promise<Exit>((resolveExit) => {
    const fiber = fork(() => withOwner(body, "web-repl"), currentCtx());
    onFiber(fiber);
    fiber.observe((exit) => {
      onFiber(undefined);
      resolveExit(exit);
    });
  });

/** Creates a persistent live `rt` JavaScript REPL runtime reusing `loader.ts`. */
export const createJsReplRuntime = (options: JsReplRuntimeOptions): JsReplRuntime => {
  const pkgStore: Record<string, Namespace> = {};
  (globalThis as { __flickPackages?: Record<string, Namespace> }).__flickPackages = pkgStore;

  let files: Record<string, string> = {};
  let linkCache: LinkCache = createLinkCache();
  let activeHandlers: Array<InstalledHandler> = [];
  let activeServices: Array<readonly [tag: object, impl: unknown]> = [];
  let sessionDefects: Array<Cause> = [];
  let sessionOwner = new Owner(sessionDefects);
  let sessionMemo = new MemoMap(undefined);
  let activeFiber: Fiber | undefined;

  let captureStdout = "";
  let captureStderr = "";
  let capturing = false;

  const emitStdout = (text: string): void => {
    if (capturing) captureStdout += text;
    options.onStdout?.(text);
  };
  const emitStderr = (text: string): void => {
    if (capturing) captureStderr += text;
    options.onStderr?.(text);
  };

  // Expose minimal browser `process` streams for stdlib helpers writing directly.
  (globalThis as { process?: unknown }).process = {
    stdout: { write: (text: string): boolean => { emitStdout(text); return true; }, on: (): void => {} },
    stderr: { write: (text: string): boolean => { emitStderr(text); return true; }, on: (): void => {} },
    argv: ["flick-repl"],
    env: {},
    on: (): void => {},
    once: (): void => {},
    off: (): void => {},
  };

  const flushedStdout = (): string => {
    flushStdout();
    return captureStdout;
  };

  const baseHostServices: Services = [
    [
      HOST_CONSOLE_TAG,
      {
        stdout_line: (text: string): void => emitStdout(`${text}\n`),
        stderr_line: (text: string): void => emitStderr(`${text}\n`),
        stdout_write: (text: string): void => emitStdout(text),
      },
    ],
    [
      HOST_CLOCK_TAG,
      {
        current_time_millis: (): number => Date.now(),
        current_time_nanos: (): bigint => BigInt(Date.now()) * 1_000_000n,
        monotonic_time_nanos: (): bigint => BigInt(browserMonotonicNanos()),
      },
    ],
    [
      HOST_RANDOM_TAG,
      {
        next: (): number => browserRandomNext(),
      },
    ],
    [
      HOST_ENVIRONMENT_TAG,
      {
        env: (): { readonly _tag: "None" } => ({ _tag: "None" }),
        vars: (): ReadonlyArray<readonly [string, string]> => [],
      },
    ],
  ];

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

  const mapExitFailure = (
    cause: Cause,
    errType: string | null,
    stdout: string,
    stderr: string,
  ): ReplEvalOutcome => {
    if (hasInterruptsOnly(cause)) {
      return { kind: "interrupted", stdout, stderr };
    }
    const failReason = cause.reasons.find(isFail);
    if (failReason !== undefined) {
      return {
        kind: "typed_error",
        rendered: renderTypedError(failReason.error),
        errorType: errType,
        stdout,
        stderr,
      };
    }
    const defect = formatDefect(cause);
    if (defect.unhandled !== undefined) {
      return {
        kind: "unhandled_effect",
        effect: defect.unhandled,
        op: "op",
        stdout,
        stderr,
      };
    }
    return { kind: "fault", message: defect.message, stdout, stderr };
  };

  const ensurePackagesLoaded = async (entryPath: string): Promise<void> => {
    const specs = packages(files, entryPath);
    for (const spec of specs) {
      if (pkgStore[spec] === undefined) {
        pkgStore[spec] = await options.loadPackage(spec);
      }
    }
  };

  const evalChunk = async (
    compiled: CompiledPhrasePayload,
    limits?: PrintLimits,
    evalOptions?: JsEvalOptions,
  ): Promise<ReplEvalOutcome> => {
    const ephemeral = evalOptions?.ephemeral === true;
    captureStdout = "";
    captureStderr = "";
    capturing = true;
    try {
      for (const [bPath, bCode] of Object.entries(compiled.js.builtins)) {
        if (files[bPath] === undefined) {
          files[bPath] = bCode;
        }
      }
      files[compiled.js.path] = compiled.js.code;

      await ensurePackagesLoaded(compiled.js.path);
      const moduleUrl = link(files, compiled.js.path, options.toModuleUrl, linkCache);
      const imported = (await import(/* @vite-ignore */ moduleUrl)) as Record<string, unknown>;

      if (compiled.kind === "declaration" || compiled.js.entry_symbol === null) {
        return { kind: "declaration", stdout: flushedStdout(), stderr: captureStderr };
      }

      const entryName = compiled.js.entry_symbol;
      if (!Object.hasOwn(imported, entryName)) {
        return {
          kind: "fault",
          message: `export \`${entryName}\` not found in ${compiled.module}`,
          stdout: flushedStdout(),
          stderr: captureStderr,
        };
      }
      const rawExport = imported[entryName];

      if (compiled.kind === "handle") {
        if (typeof rawExport !== "function") {
          return {
            kind: "fault",
            message: "`:handle` expression did not evaluate to a function",
            stdout: flushedStdout(),
            stderr: captureStderr,
          };
        }
        const handlerFn = rawExport;
        activeHandlers.push({
          fn: (body: unknown): unknown => callCallable(handlerFn, [body]),
          returnsTask: compiled.handler_style?.returns_task ?? false,
        });
        const label = `handling ${(compiled.handled_effects ?? []).map((e) => e.split(".").pop() ?? e).join(", ")}`;
        return { kind: "declaration", label, stdout: flushedStdout(), stderr: captureStderr };
      }

      if (compiled.kind === "provide") {
        const exit = await runFiber(
          wrapWithSession(() => {
            const layer = rawExport instanceof Layer ? rawExport : layerHooks.adopt(rawExport);
            return layer.build(sessionMemo, sessionOwner);
          }),
          (f) => { activeFiber = f; },
        );
        if (exit.cause !== undefined) {
          return mapExitFailure(exit.cause, compiled.err_type, flushedStdout(), captureStderr);
        }
        for (const entry of servicesOf(exit.value)) activeServices.push(entry);
        const label = `provided ${(compiled.provided_services ?? []).map((s) => s.split(".").pop() ?? s).join(", ")}`;
        return { kind: "declaration", label, stdout: flushedStdout(), stderr: captureStderr };
      }

      const runExpr = (): unknown =>
        (compiled.is_task || entryName === "__repl_eval_it") && typeof rawExport === "function"
          ? callCallable(rawExport, [])
          : rawExport;

      const exit = await runFiber(wrapWithSession(runExpr), (f) => { activeFiber = f; });
      if (exit.cause !== undefined) {
        return mapExitFailure(exit.cause, compiled.err_type, flushedStdout(), captureStderr);
      }

      if (compiled.kind === "let_bang") {
        const commit = imported.__repl_let_bang_commit;
        if (typeof commit === "function") {
          callCallable(commit, [exit.value]);
        }
        const binderTypes = new Map(
          compiled.let_bang_binder_types.map((bt) => [bt.name, bt.type_descriptor]),
        );
        const binders: Array<LetBangBinderValue> = compiled.let_bang_binders.map((name) => {
          const val = Object.hasOwn(imported, name) ? imported[name] : undefined;
          const wireValue = encodeValue(val, binderTypes.get(name) ?? null, limits ?? null) as WireValue;
          return { name, wireValue };
        });
        return {
          kind: "let_bang",
          binders,
          stdout: flushedStdout(),
          stderr: captureStderr,
        };
      }

      let wireValue = encodeValue(exit.value, compiled.type_descriptor ?? null, limits ?? null) as WireValue;
      const rawShow = compiled.show_fn !== null ? imported[compiled.show_fn] : undefined;
      if (typeof rawShow === "function") {
        const showFn = rawShow;
        const showExit = await runFiber(
          wrapWithSession(() => callCallable(showFn, [exit.value])),
          (f) => { activeFiber = f; },
        );
        if (showExit.cause === undefined && typeof showExit.value === "string") {
          wireValue = { kind: "shown", text: showExit.value };
        }
      }

      return {
        kind: "value",
        wireValue,
        formatted: formatWireValue(wireValue, compiled.display_type),
        displayType: compiled.display_type,
        typeLinks: [],
        stdout: flushedStdout(),
        stderr: captureStderr,
      };
    } catch (error) {
      const message = error instanceof Error ? (error.stack ?? error.message) : String(error);
      return { kind: "fault", message, stdout: flushedStdout(), stderr: captureStderr };
    } finally {
      flushStdout();
      if (ephemeral) {
        delete files[compiled.js.path];
        const linkedUrl = linkCache.linked.get(compiled.js.path);
        if (linkedUrl !== undefined) {
          linkCache.linked.delete(compiled.js.path);
          options.revokeUrl?.(linkedUrl);
        }
      }
      capturing = false;
    }
  };

  const interrupt = (): void => {
    activeFiber?.interrupt(-1);
  };

  const reset = async (): Promise<void> => {
    activeFiber?.interrupt(-1);
    await runFiber(() => closeOwn(sessionOwner, { value: undefined, cause: undefined }), () => {});
    if (options.revokeUrl !== undefined) {
      for (const u of linkCache.linked.values()) options.revokeUrl(u);
      for (const u of linkCache.external.values()) options.revokeUrl(u);
    }
    files = {};
    linkCache = createLinkCache();
    activeHandlers = [];
    activeServices = [];
    sessionDefects = [];
    sessionOwner = new Owner(sessionDefects);
    sessionMemo = new MemoMap(undefined);
    activeFiber = undefined;
  };

  return { evalChunk, interrupt, reset };
};
