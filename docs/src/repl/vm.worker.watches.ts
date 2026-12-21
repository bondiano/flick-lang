// Source-pane saves and watch calculations for vm.worker.ts. Each watch runs
// in a fresh VM that shares nothing with the live session, as a fresh
// process on the accepted source would.

import { type ReplSession, format_repl_value } from "../playground/wasm/flick_wasm.js";
import { ReplVmSession } from "../playground/wasm/flick_vm_wasm.js";
import type {
  PrintLimits,
  ReplSandboxConfig,
  RunWatchesResult,
  SaveSourceResult,
  WatchResult,
} from "./protocol.ts";
import { SOURCE_MODULE } from "./share.ts";
import type { VmOutcomeJson } from "./vm.worker.codec.ts";

/** The module the watch expressions are checked in. */
const VIEW_MODULE = "Repl.View";

/** The wall-clock time one watch calculation gets, as on the CLI. */
export const WATCH_BUDGET_MS = 10_000;

type Run = (session: ReplVmSession, cbor: string, request: unknown) => Promise<VmOutcomeJson>;

interface PreparedWatch {
  readonly ok: boolean;
  readonly message?: string;
  readonly entry?: unknown;
  readonly signature?: string | null;
  readonly type_descriptor?: unknown;
}

interface PreparedWatches {
  readonly revision?: number;
  readonly vm?: { readonly memory_ir_cbor_b64?: string; readonly root?: unknown } | null;
  readonly watches?: ReadonlyArray<PreparedWatch>;
  readonly diagnostics?: ReadonlyArray<{ readonly message?: string }>;
}

export const handleSaveSource = (
  compiler: ReplSession,
  vm: ReplVmSession,
  text: string,
): SaveSourceResult => {
  const saved = JSON.parse(compiler.save_source(text)) as SaveSourceResult;
  if (saved.ok) {
    // the live VM never replaces a global it holds: later phrases link the new code
    try {
      vm.unload_module(SOURCE_MODULE);
    } catch {
      // no phrase has run its code yet
    }
  }
  return saved;
};

/**
 * Saves the pane's module with a full reload: the compiler session starts
 * again at the next revision and, when the save checks, so does the VM.
 */
export const handleReloadSource = (
  compiler: ReplSession,
  vm: ReplVmSession,
  text: string,
): SaveSourceResult => {
  const saved = JSON.parse(compiler.reload_source(text)) as SaveSourceResult;
  if (saved.ok) vm.reset();
  return saved;
};

export const handleRunWatches = async (
  compiler: ReplSession,
  config: ReplSandboxConfig | undefined,
  exprs: ReadonlyArray<string>,
  width: number,
  limits: PrintLimits | undefined,
  run: Run,
): Promise<RunWatchesResult> => {
  const prepared = JSON.parse(compiler.prepare_watches(JSON.stringify(exprs))) as PreparedWatches;
  if (prepared.watches === undefined) {
    const message = prepared.diagnostics?.[0]?.message ?? "the watches could not be checked";
    return { revision: prepared.revision ?? 0, watches: exprs.map(() => ({ status: "refused", message })) };
  }
  const program = prepared.vm?.memory_ir_cbor_b64;
  const watches: WatchResult[] = [];
  for (const [index, watch] of prepared.watches.entries()) {
    if (!watch.ok) {
      watches.push({ status: "refused", message: watch.message ?? "the watch does not check" });
    } else if (program === undefined) {
      watches.push({ status: "failed", message: "the watch has no lowered VM program" });
    } else {
      const request = {
        kind: "expression",
        module: VIEW_MODULE,
        entry: watch.entry,
        root: prepared.vm?.root ?? null,
        await_task: false,
        type_descriptor: watch.type_descriptor ?? null,
        limits: limits ?? null,
      };
      const outcome = await calculate(config, (session) => run(session, program, request));
      watches.push(describe(outcome, exprs[index] ?? "", watch.signature ?? "", width));
    }
  }
  return { revision: prepared.revision ?? 0, watches };
};

const calculate = async (
  config: ReplSandboxConfig | undefined,
  run: (session: ReplVmSession) => Promise<VmOutcomeJson>,
): Promise<VmOutcomeJson> => {
  // no capability, as an untrusted process gets; the session's own limits otherwise
  const fresh = new ReplVmSession(
    JSON.stringify({
      capabilities: [],
      fuel: config?.fuel,
      heapBytes: config?.heapBytes,
      maxStackDepth: config?.maxStackDepth,
      native: config?.native,
      wallTimeMs: WATCH_BUDGET_MS,
    }),
  );
  try {
    return await run(fresh);
  } finally {
    try {
      fresh.shutdown();
    } catch {
      // a leak report changes nothing about the value already shown
    }
    fresh.free();
  }
};

const describe = (outcome: VmOutcomeJson, expr: string, type: string, width: number): WatchResult => {
  switch (outcome.kind) {
    case "value": {
      // the value alone: the line shows the type after it
      const value = format_repl_value(JSON.stringify(outcome.wireValue ?? { kind: "unit" }), undefined, width);
      return { status: "current", value, type };
    }
    case "capabilityDenied":
      return {
        status: "refused",
        message: `cannot watch \`${expr}\`: it reaches \`${outcome.binding ?? ""}\`, which needs the \`${outcome.capability ?? ""}\` capability; a watch must be a pure value`,
      };
    case "limitExceeded":
      return outcome.limit === "wall_time"
        ? { status: "failed", message: `stopped after ${WATCH_BUDGET_MS} ms, the time a watch calculation gets` }
        : { status: "failed", message: outcome.message ?? "a sandbox limit stopped the watch" };
    case "interrupted":
      return { status: "interrupted", message: "interrupted" };
    default:
      return { status: "failed", message: outcome.message ?? "the watch failed" };
  }
};
