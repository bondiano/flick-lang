// Dedicated Web Worker (#1028) hosting one persistent `ReplSession` (#1027)
// and one persistent `ReplVmSession` (`flick-vm-wasm`) with `#992` browser
// sandbox defaults and cooperative interruptible stepping.

import initCompiler, {
  ReplSession,
  compiler_version,
  format_repl_value,
} from "../playground/wasm/flick_wasm.js";
import initVm, {
  ReplVmSession,
  disassemble_bytecode,
  image_compiler_hash,
  image_memory_ir_hash,
} from "../playground/wasm/flick_vm_wasm.js";
import { createBrowserVmHost } from "./browser-host.ts";
import {
  formatAllocSummary,
  formatMeasuredOutput,
  formatTimeSummary,
  shiftTypeLinksForValue,
} from "./measure.ts";
import type {
  AllocStats,
  BytecodeResult,
  CompiledMeasurePayload,
  CompiledPhrasePayload,
  DisasmView,
  DocLink,
  EnterLostLetBangResult,
  HandlerStylePayload,
  InspectResult,
  JsChunkPayload,
  LetBangBinderValue,
  LoadReplImageResult,
  MeasureResult,
  MemoryName,
  PrintLimits,
  ReplEvalOutcome,
  ReplSandboxConfig,
  RestoredLostBindingInfo,
  RestoredPhraseInfo,
  SaveReplImageResult,
  SubmitResult,
  TypeDescriptor,
  VmInitResult,
  VmWorkerEvent,
  VmWorkerRequest,
  WireValue,
} from "./protocol.ts";

const STEP_FUEL_SLICE = 50_000;

interface RawSubmitOk {
  readonly ok: true;
  readonly command?: "handle" | "provide" | "bg";
  readonly phrase: {
    readonly index: number;
    readonly module: string;
    readonly expression?: boolean;
    readonly is_task?: boolean;
    readonly display_type?: string | null;
    readonly err_type?: string | null;
    readonly type_descriptor?: TypeDescriptor | null;
    readonly type_links?: ReadonlyArray<DocLink>;
    readonly show_fn?: string | null;
    readonly global_name?: string;
    readonly meta?: {
      readonly handled_effects?: ReadonlyArray<string>;
      readonly style?: HandlerStylePayload;
      readonly provided_services?: ReadonlyArray<string>;
    };
    readonly let_bang?: {
      readonly rhs_binding: string;
      readonly val_binding: string;
      readonly binders: ReadonlyArray<string>;
      readonly binder_types?: ReadonlyArray<{
        readonly name: string;
        readonly type_descriptor: TypeDescriptor;
      }>;
    } | null;
  };
  readonly diagnostics: ReadonlyArray<unknown>;
  readonly vm: {
    readonly module: string;
    readonly entries: ReadonlyArray<MemoryName>;
    readonly entry?: MemoryName | null;
    readonly show_entry?: MemoryName | null;
    readonly root?: MemoryName | null;
    readonly memory_ir_cbor_b64?: string | null;
    readonly let_bang?: {
      readonly rhs_entry: MemoryName;
      readonly val_entry: MemoryName;
      readonly binder_entries: ReadonlyArray<MemoryName>;
    } | null;
  };
  readonly js: JsChunkPayload;
}

interface RawSubmitErr {
  readonly ok: false;
  readonly diagnostics: ReadonlyArray<unknown>;
  readonly fix?: unknown;
}

type RawSubmit = RawSubmitOk | RawSubmitErr;

interface VmOutcomeJson {
  readonly kind: string;
  readonly wireValue?: WireValue;
  readonly binders?: ReadonlyArray<LetBangBinderValue>;
  readonly rendered?: string;
  readonly effect?: string;
  readonly op?: string;
  readonly capability?: string;
  readonly binding?: string;
  readonly limit?: string;
  readonly message?: string;
  readonly stdout?: string;
  /** A debugger stop's report and where it stopped (`kind: "stopped"`). */
  readonly report?: string;
  readonly location?: string | null;
}

interface VmStepJson {
  readonly status: "yielded" | "completed" | "faulted" | "stopped";
  readonly fuelUsed?: number;
  readonly outcome?: VmOutcomeJson;
  readonly message?: string;
  readonly stdout?: string;
  readonly report?: string;
  readonly location?: string | null;
}

/** What a command that changes the session answers while a phrase is paused. */
class PhrasePaused extends Error {}

/** Actions that change the session, which the paused evaluation holds. */
const CHANGES_SESSION: ReadonlySet<string> = new Set([
  "submit_handle",
  "submit_provide",
  "measure_alloc",
  "measure_time",
  "save_image",
  "load_image",
  "enter_lost_let_bang",
]);

/** The expression phrase a debugger stop paused, until it ends. */
interface PausedPhrase {
  readonly raw: RawSubmitOk;
  readonly compiled: CompiledPhrasePayload;
}

let wasmLoaded = false;
let compiler: ReplSession | undefined;
let vm: ReplVmSession | undefined;
let interruptView: Int32Array | undefined;
let interruptRequested = false;
let paused: PausedPhrase | undefined;

const post = (event: VmWorkerEvent): void => {
  postMessage(event);
};

const yieldTurn = (): Promise<void> => new Promise((resolve) => setTimeout(resolve, 0));

const isInterruptFlagSet = (): boolean => {
  if (interruptRequested) return true;
  return interruptView !== undefined && Atomics.load(interruptView, 0) !== 0;
};

const clearInterruptFlag = (): void => {
  interruptRequested = false;
  if (interruptView !== undefined) Atomics.store(interruptView, 0, 0);
};

const ensureInit = async (
  config?: ReplSandboxConfig,
  interruptBuffer?: SharedArrayBuffer,
): Promise<void> => {
  if (!wasmLoaded) {
    await Promise.all([initCompiler(), initVm()]);
    wasmLoaded = true;
  }
  if (interruptBuffer !== undefined) {
    interruptView = new Int32Array(interruptBuffer);
  }
  if (compiler === undefined) {
    compiler = new ReplSession();
  }
  if (vm === undefined) {
    const cfgJson = config === undefined ? undefined : JSON.stringify(config);
    vm = new ReplVmSession(cfgJson);
    vm.set_host_callbacks(
      createBrowserVmHost({
        onStdout: (text) => post({ stream: "stdout", text }),
        onStderr: (text) => post({ stream: "stderr", text }),
      }),
    );
  } else if (config !== undefined) {
    vm.set_config(JSON.stringify(config));
  }
};

const buildCompiledPayload = (raw: RawSubmitOk, source: string): CompiledPhrasePayload => {
  const kind: CompiledPhrasePayload["kind"] = raw.command === "handle"
    ? "handle"
    : raw.command === "provide"
      ? "provide"
      : raw.phrase.let_bang != null
        ? "let_bang"
        : raw.phrase.expression
          ? "expression"
          : "declaration";
  return {
    kind,
    index: raw.phrase.index,
    module: raw.phrase.module,
    source,
    is_task: raw.phrase.is_task ?? false,
    display_type: raw.phrase.display_type ?? null,
    err_type: raw.phrase.err_type ?? null,
    show_fn: raw.phrase.show_fn ?? null,
    type_descriptor: raw.phrase.type_descriptor ?? null,
    let_bang_binders: raw.phrase.let_bang?.binders ?? [],
    let_bang_binder_types: raw.phrase.let_bang?.binder_types ?? [],
    handler_style: raw.phrase.meta?.style,
    handled_effects: raw.phrase.meta?.handled_effects,
    provided_services: raw.phrase.meta?.provided_services,
    js: raw.js,
  };
};

const mapVmOutcome = (
  outcome: VmOutcomeJson,
  raw: RawSubmitOk,
  width: number,
  label?: string,
): { readonly mapped: ReplEvalOutcome; readonly failed: boolean } => {
  const stdout = outcome.stdout ?? "";
  switch (outcome.kind) {
    case "value": {
      const wireValue: WireValue = outcome.wireValue ?? { kind: "unit" };
      const displayType = raw.phrase.display_type ?? null;
      const formatted = format_repl_value(JSON.stringify(wireValue), displayType ?? undefined, width);
      return {
        failed: false,
        mapped: {
          kind: "value",
          wireValue,
          formatted,
          displayType,
          typeLinks: raw.phrase.type_links ?? [],
          stdout,
          stderr: "",
        },
      };
    }
    case "declaration":
      return {
        failed: false,
        mapped: { kind: "declaration", label, stdout, stderr: "" },
      };
    case "letBang":
      return {
        failed: false,
        mapped: { kind: "let_bang", binders: outcome.binders ?? [], stdout, stderr: "" },
      };
    case "typedError":
      return {
        failed: true,
        mapped: {
          kind: "typed_error",
          rendered: outcome.rendered ?? "<error>",
          errorType: raw.phrase.err_type ?? null,
          stdout,
          stderr: "",
        },
      };
    case "unhandledEffect":
      return {
        failed: true,
        mapped: {
          kind: "unhandled_effect",
          effect: outcome.effect ?? "Effect",
          op: outcome.op ?? "op",
          stdout,
          stderr: "",
        },
      };
    case "interrupted":
      return {
        failed: true,
        mapped: { kind: "interrupted", stdout, stderr: "" },
      };
    case "capabilityDenied":
      return {
        failed: true,
        mapped: {
          kind: "capability_denied",
          capability: outcome.capability ?? "unknown",
          binding: outcome.binding ?? "",
          stdout,
          stderr: "",
        },
      };
    case "limitExceeded":
      return {
        failed: true,
        mapped: {
          kind: "limit_exceeded",
          limit: outcome.limit ?? "fuel",
          message: outcome.message ?? "sandbox limit exceeded",
          stdout,
          stderr: "",
        },
      };
    default:
      return {
        failed: true,
        mapped: {
          kind: "fault",
          message: outcome.message ?? "VM execution fault",
          stdout,
          stderr: "",
        },
      };
  }
};

const runCooperativeVm = async (
  session: ReplVmSession,
  cborB64: string,
  startRequest: unknown,
): Promise<VmOutcomeJson> => {
  clearInterruptFlag();
  const started = JSON.parse(session.start_phrase(cborB64, JSON.stringify(startRequest))) as {
    readonly ok: boolean;
    readonly outcome?: VmOutcomeJson;
  };
  if (!started.ok) {
    return started.outcome ?? { kind: "fault", message: "failed to start VM evaluation" };
  }
  return stepCooperativeVm(session);
};

/** Steps the active phrase to its outcome or, with breakpoints set, a stop. */
const stepCooperativeVm = async (session: ReplVmSession): Promise<VmOutcomeJson> => {
  while (true) {
    if (isInterruptFlagSet()) {
      clearInterruptFlag();
      return JSON.parse(session.abandon()) as VmOutcomeJson;
    }
    const stepped = JSON.parse(session.step_phrase(STEP_FUEL_SLICE)) as VmStepJson;
    if (stepped.status === "yielded") {
      await yieldTurn();
      continue;
    }
    if (stepped.status === "completed" && stepped.outcome !== undefined) {
      return stepped.outcome;
    }
    if (stepped.status === "stopped") {
      return {
        kind: "stopped",
        report: stepped.report ?? "",
        location: stepped.location ?? null,
        stdout: stepped.stdout ?? "",
      };
    }
    return {
      kind: "fault",
      message: stepped.message ?? "VM step faulted",
      stdout: stepped.stdout ?? "",
    };
  }
};

const handleSubmit = async (
  input: string,
  evaluate: boolean,
  width: number,
  limits?: PrintLimits,
): Promise<SubmitResult> => {
  if (compiler === undefined || vm === undefined) {
    throw new Error("VM worker not initialized");
  }
  if (paused !== undefined) {
    return evalInFrame(compiler, vm, input, width, limits);
  }
  const raw = JSON.parse(compiler.submit(input)) as RawSubmit;
  if (!raw.ok) {
    return {
      outcome: { kind: "diagnostics", diagnostics: raw.diagnostics, fix: raw.fix ?? null },
      warnings: [],
    };
  }
  const compiled = buildCompiledPayload(raw, input);
  if (!evaluate) {
    return {
      outcome: { kind: "declaration", stdout: "", stderr: "" },
      compiled,
      warnings: raw.diagnostics,
    };
  }
  const cbor = raw.vm.memory_ir_cbor_b64;
  if (!cbor) {
    return {
      outcome: { kind: "declaration", stdout: "", stderr: "" },
      compiled,
      warnings: raw.diagnostics,
    };
  }
  let vmOutcome: VmOutcomeJson;
  if (raw.phrase.let_bang != null && raw.vm.let_bang != null) {
    vmOutcome = await runCooperativeVm(vm, cbor, {
      kind: "let_bang",
      module: raw.vm.module,
      root: raw.vm.root ?? null,
      await_task: raw.phrase.is_task ?? false,
      limits: limits ?? null,
      let_bang: {
        rhs_entry: raw.vm.let_bang.rhs_entry,
        val_entry: raw.vm.let_bang.val_entry,
        binder_entries: raw.vm.let_bang.binder_entries,
        binder_types: raw.phrase.let_bang.binder_types ?? [],
      },
    });
  } else if (raw.phrase.expression) {
    if (vm.debugging()) {
      vm.debug_set_sources(compiler.debug_sources());
    }
    vmOutcome = await runCooperativeVm(vm, cbor, {
      kind: "expression",
      module: raw.vm.module,
      entry: raw.vm.entry ?? null,
      show_entry: raw.vm.show_entry ?? null,
      root: raw.vm.root ?? null,
      await_task: raw.phrase.is_task ?? false,
      type_descriptor: raw.phrase.type_descriptor ?? null,
      limits: limits ?? null,
    });
  } else {
    vmOutcome = JSON.parse(
      vm.eval_declarations(
        cbor,
        raw.vm.module,
        JSON.stringify(raw.vm.entries),
        raw.vm.root == null ? undefined : JSON.stringify(raw.vm.root),
      ),
    ) as VmOutcomeJson;
  }

  return finishPhrase(compiler, vmOutcome, raw, compiled, width);
};

/**
 * What a run of a phrase ends in: a debugger stop, which leaves it paused
 * and uncommitted, or its outcome, which commits it unless it failed.
 */
const finishPhrase = (
  session: ReplSession,
  vmOutcome: VmOutcomeJson,
  raw: RawSubmitOk,
  compiled: CompiledPhrasePayload,
  width: number,
): SubmitResult => {
  if (vmOutcome.kind === "stopped") {
    paused = { raw, compiled };
    return {
      outcome: debuggerOutcome(vmOutcome.report ?? "", vmOutcome.stdout ?? ""),
      warnings: raw.diagnostics,
      debugLocation: vmOutcome.location ?? null,
    };
  }
  paused = undefined;
  const { mapped, failed } = mapVmOutcome(vmOutcome, raw, width);
  if (failed) {
    session.drop_last();
  }
  return {
    outcome: mapped,
    compiled: failed ? undefined : compiled,
    warnings: raw.diagnostics,
    debugLocation: null,
  };
};

const debuggerOutcome = (text: string, stdout = ""): ReplEvalOutcome => ({
  kind: "debugger",
  text,
  stdout,
  stderr: "",
});

const debuggerFault = (message: string): SubmitResult => ({
  outcome: { kind: "fault", message, stdout: "", stderr: "" },
  warnings: [],
  debugLocation: vm?.debug_location() ?? null,
});

interface DebugAnswer {
  readonly ok: boolean;
  readonly text?: string;
  readonly message?: string;
  readonly resume?: boolean;
  readonly abort?: boolean;
}

/**
 * Runs a debugger command: the compiler resolves what it names, the VM
 * runs it, and a resume runs the paused phrase on to its next stop or end.
 */
const handleDebug = async (input: string, width: number): Promise<SubmitResult> => {
  if (compiler === undefined || vm === undefined) {
    throw new Error("VM worker not initialized");
  }
  const parsed = JSON.parse(compiler.debug_command(input)) as {
    readonly ok: boolean;
    readonly input?: string;
    readonly message?: string;
  } | null;
  if (parsed === null) return debuggerFault(`not a debugger command: ${input}`);
  if (!parsed.ok || parsed.input === undefined) {
    return debuggerFault(parsed.message ?? "invalid debugger command");
  }
  const answer = JSON.parse(vm.debug_command(parsed.input)) as DebugAnswer;
  if (!answer.ok) return debuggerFault(answer.message ?? "debugger command failed");
  if (answer.abort === true) {
    const outcome = JSON.parse(vm.abandon()) as VmOutcomeJson;
    if (paused !== undefined) compiler.drop_last();
    paused = undefined;
    return {
      outcome: { kind: "interrupted", stdout: outcome.stdout ?? "", stderr: "" },
      warnings: [],
      debugLocation: null,
    };
  }
  if (answer.resume === true && paused !== undefined) {
    clearInterruptFlag();
    const { raw, compiled } = paused;
    const vmOutcome = await stepCooperativeVm(vm);
    return finishPhrase(compiler, vmOutcome, raw, compiled, width);
  }
  return {
    outcome: debuggerOutcome(answer.text ?? ""),
    warnings: [],
    debugLocation: vm.debug_location() ?? null,
  };
};

/**
 * A phrase at a stop: checked as a function of the selected frame's
 * values, which the VM applies it to copies of, so they stay read-only.
 */
const evalInFrame = (
  session: ReplSession,
  machine: ReplVmSession,
  input: string,
  width: number,
  limits?: PrintLimits,
): SubmitResult => {
  const frame = JSON.parse(machine.debug_frame_function(input)) as {
    readonly ok: boolean;
    readonly source?: string;
    readonly names?: ReadonlyArray<string>;
    readonly message?: string;
  };
  if (!frame.ok || frame.source === undefined) {
    return debuggerFault(frame.message ?? "no phrase is paused");
  }
  const checked = JSON.parse(session.compile_in_frame(frame.source)) as {
    readonly ok: boolean;
    readonly message?: string;
    readonly vm?: { readonly entry: MemoryName; readonly memory_ir_cbor_b64: string };
    readonly display_type?: string | null;
    readonly type_descriptor?: TypeDescriptor | null;
  };
  if (!checked.ok || checked.vm === undefined) {
    return debuggerFault(checked.message ?? "the phrase does not check in this frame");
  }
  const request = {
    entry: checked.vm.entry,
    names: frame.names ?? [],
    type_descriptor: checked.type_descriptor ?? null,
    limits: limits ?? null,
  };
  const outcome = JSON.parse(
    machine.debug_eval_in_frame(checked.vm.memory_ir_cbor_b64, JSON.stringify(request)),
  ) as VmOutcomeJson;
  const shown = { phrase: { display_type: checked.display_type ?? null } } as unknown as RawSubmitOk;
  return {
    outcome: mapVmOutcome(outcome, shown, width).mapped,
    warnings: [],
    debugLocation: machine.debug_location() ?? null,
  };
};

const handleCommand = (
  kind: "handle" | "provide",
  expr: string,
  evaluate: boolean,
): SubmitResult => {
  if (compiler === undefined || vm === undefined) {
    throw new Error("VM worker not initialized");
  }
  const raw = JSON.parse(
    kind === "handle" ? compiler.submit_handle(expr) : compiler.submit_provide(expr),
  ) as RawSubmit;
  if (!raw.ok) {
    return {
      outcome: { kind: "diagnostics", diagnostics: raw.diagnostics, fix: null },
      warnings: [],
    };
  }
  const compiled = buildCompiledPayload(raw, expr);
  if (!evaluate || !raw.vm.memory_ir_cbor_b64 || !raw.vm.entry) {
    return {
      outcome: { kind: "declaration", stdout: "", stderr: "" },
      compiled,
      warnings: raw.diagnostics,
    };
  }
  const rootJson = raw.vm.root == null ? undefined : JSON.stringify(raw.vm.root);
  const vmOutcome = (
    kind === "handle"
      ? JSON.parse(
          vm.install_handler(
            raw.vm.memory_ir_cbor_b64,
            JSON.stringify(raw.vm.entry),
            rootJson,
            JSON.stringify(raw.phrase.meta?.style ?? { kind: "thunk", returns_task: false }),
            JSON.stringify(raw.phrase.meta?.handled_effects ?? []),
          ),
        )
      : JSON.parse(
          vm.install_layer(
            raw.vm.memory_ir_cbor_b64,
            JSON.stringify(raw.vm.entry),
            rootJson,
            JSON.stringify(raw.phrase.meta?.provided_services ?? []),
          ),
        )
  ) as VmOutcomeJson;

  const label = kind === "handle"
    ? `handling ${(raw.phrase.meta?.handled_effects ?? []).map((e) => e.split(".").pop() ?? e).join(", ")}`
    : `provided ${(raw.phrase.meta?.provided_services ?? []).map((s) => s.split(".").pop() ?? s).join(", ")}`;
  const { mapped, failed } = mapVmOutcome(vmOutcome, raw, 80, label);
  if (failed) {
    compiler.drop_last();
  }
  return {
    outcome: mapped,
    compiled: failed ? undefined : compiled,
    warnings: raw.diagnostics,
  };
};

const handleReplayDeclaration = (
  phraseId: number,
  input: string,
  evaluate: boolean,
): SubmitResult => {
  if (compiler === undefined || vm === undefined) {
    throw new Error("VM worker not initialized");
  }
  const raw = JSON.parse(compiler.submit_replay_declaration(phraseId, input)) as
    | (RawSubmitOk & { readonly tainted_lost?: undefined })
    | { readonly ok: true; readonly tainted_lost: true }
    | RawSubmitErr;
  if (!raw.ok) {
    return {
      outcome: { kind: "diagnostics", diagnostics: raw.diagnostics, fix: raw.fix ?? null },
      warnings: [],
    };
  }
  if ("tainted_lost" in raw && raw.tainted_lost) {
    return {
      outcome: { kind: "declaration", stdout: "", stderr: "" },
      warnings: [],
      taintedLost: true,
    };
  }
  const compiled = buildCompiledPayload(raw, input);
  if (!evaluate || !raw.vm.memory_ir_cbor_b64) {
    return {
      outcome: { kind: "declaration", stdout: "", stderr: "" },
      compiled,
      warnings: raw.diagnostics,
    };
  }
  const vmOutcome = JSON.parse(
    vm.eval_declarations(
      raw.vm.memory_ir_cbor_b64,
      raw.vm.module,
      JSON.stringify(raw.vm.entries),
      raw.vm.root == null ? undefined : JSON.stringify(raw.vm.root),
    ),
  ) as VmOutcomeJson;
  const { mapped, failed } = mapVmOutcome(vmOutcome, raw, 80);
  if (failed) {
    compiler.drop_last();
  }
  return {
    outcome: mapped,
    compiled: failed ? undefined : compiled,
    warnings: raw.diagnostics,
  };
};

type RawCompileMeasure =
  | CompiledMeasurePayload
  | {
      readonly ok: false;
      readonly diagnostics?: ReadonlyArray<unknown>;
      readonly fix?: unknown;
      readonly message?: string;
    };

interface RawVmMeasureAlloc {
  readonly outcome: VmOutcomeJson;
  readonly stats?: AllocStats;
  readonly leak_check_error?: string | null;
}

const mapMeasureCompileError = (
  raw: Extract<RawCompileMeasure, { readonly ok: false }>,
): MeasureResult => {
  if (raw.diagnostics !== undefined) {
    return {
      ok: false,
      outcome: { kind: "diagnostics", diagnostics: raw.diagnostics, fix: raw.fix ?? null },
    };
  }
  return {
    ok: false,
    outcome: {
      kind: "fault",
      message: raw.message ?? "measurement compilation failed",
      stdout: "",
      stderr: "",
    },
  };
};

const mapMeasureVmFailure = (
  outcome: VmOutcomeJson,
  errType: string | null,
): ReplEvalOutcome => {
  const stdout = outcome.stdout ?? "";
  switch (outcome.kind) {
    case "typedError":
      return {
        kind: "typed_error",
        rendered: outcome.rendered ?? "<error>",
        errorType: errType,
        stdout,
        stderr: "",
      };
    case "unhandledEffect":
      return {
        kind: "unhandled_effect",
        effect: outcome.effect ?? "Effect",
        op: outcome.op ?? "op",
        stdout,
        stderr: "",
      };
    case "interrupted":
      return { kind: "interrupted", stdout, stderr: "" };
    case "capabilityDenied":
      return {
        kind: "capability_denied",
        capability: outcome.capability ?? "unknown",
        binding: outcome.binding ?? "",
        stdout,
        stderr: "",
      };
    case "limitExceeded":
      return {
        kind: "limit_exceeded",
        limit: outcome.limit ?? "fuel",
        message: outcome.message ?? "sandbox limit exceeded",
        stdout,
        stderr: "",
      };
    default:
      return {
        kind: "fault",
        message: outcome.message ?? "VM execution fault",
        stdout,
        stderr: "",
      };
  }
};

const handleMeasureAlloc = (
  expr: string,
  checkLeaks: boolean,
  width: number,
  limits?: PrintLimits,
): MeasureResult => {
  if (compiler === undefined || vm === undefined) {
    throw new Error("VM worker not initialized");
  }
  const compiled = JSON.parse(compiler.compile_measure(expr)) as RawCompileMeasure;
  if (!compiled.ok) return mapMeasureCompileError(compiled);
  const cbor = compiled.vm.memory_ir_cbor_b64;
  if (!cbor) {
    return {
      ok: false,
      outcome: { kind: "fault", message: "missing lowered VM payload for :alloc", stdout: "", stderr: "" },
    };
  }
  const report = JSON.parse(
    vm.measure_alloc(
      cbor,
      JSON.stringify({
        entry: compiled.vm.entry,
        root: compiled.vm.root ?? null,
        await_task: compiled.phrase.is_task,
        type_descriptor: compiled.phrase.type_descriptor ?? null,
        limits: limits ?? null,
      }),
    ),
  ) as RawVmMeasureAlloc;

  if (report.outcome.kind !== "value") {
    return { ok: false, outcome: mapMeasureVmFailure(report.outcome, compiled.phrase.err_type) };
  }
  const stats: AllocStats = report.stats ?? {
    allocations: 0,
    frees: 0,
    reuses: 0,
    reuse_fallbacks: 0,
    dups: 0,
    drops: 0,
    peak_live_objects: 0,
    leaked_objects: 0,
  };
  const stdout = report.outcome.stdout ?? "";
  const wireValue: WireValue = report.outcome.wireValue ?? { kind: "unit" };
  const displayType = compiled.phrase.display_type;
  const valueFormatted = format_repl_value(
    JSON.stringify(wireValue),
    displayType ?? undefined,
    width,
  );
  const summary = formatAllocSummary(stats, checkLeaks);
  if (checkLeaks && (report.leak_check_error != null || stats.leaked_objects > 0)) {
    const detail =
      report.leak_check_error ??
      `memory leak detected: ${stats.leaked_objects} live object(s) not freed after evaluation`;
    return {
      ok: false,
      outcome: {
        kind: "fault",
        message: `${summary}\n${detail}`,
        stdout,
        stderr: "",
      },
    };
  }
  return {
    ok: true,
    formatted: formatMeasuredOutput(valueFormatted, summary),
    typeLinks: shiftTypeLinksForValue(valueFormatted, displayType, compiled.phrase.type_links),
    stdout,
    stderr: "",
    stats,
  };
};

const handleMeasureTime = (
  expr: string,
  runs: number,
  width: number,
  limits?: PrintLimits,
): MeasureResult => {
  if (compiler === undefined || vm === undefined) {
    throw new Error("VM worker not initialized");
  }
  const count = Math.max(1, Math.floor(runs));
  const compiled = JSON.parse(compiler.compile_measure(expr)) as RawCompileMeasure;
  if (!compiled.ok) return mapMeasureCompileError(compiled);
  const cbor = compiled.vm.memory_ir_cbor_b64;
  if (!cbor) {
    return {
      ok: false,
      outcome: { kind: "fault", message: "missing lowered VM payload for :time", stdout: "", stderr: "" },
    };
  }
  const reqJson = JSON.stringify({
    entry: compiled.vm.entry,
    root: compiled.vm.root ?? null,
    await_task: compiled.phrase.is_task,
    type_descriptor: compiled.phrase.type_descriptor ?? null,
    limits: limits ?? null,
  });

  const wallSecs: Array<number> = [];
  let firstStdout = "";
  let firstWireValue: WireValue | undefined;

  for (let i = 0; i < count; i++) {
    const started = performance.now();
    const report = JSON.parse(vm.measure_alloc(cbor, reqJson)) as RawVmMeasureAlloc;
    const elapsedSecs = Math.max(0, (performance.now() - started) / 1000);
    if (report.outcome.kind !== "value") {
      return { ok: false, outcome: mapMeasureVmFailure(report.outcome, compiled.phrase.err_type) };
    }
    if (i === 0) {
      firstStdout = report.outcome.stdout ?? "";
      firstWireValue = report.outcome.wireValue ?? { kind: "unit" };
    }
    wallSecs.push(elapsedSecs);
  }

  const displayType = compiled.phrase.display_type;
  const valueFormatted = firstWireValue !== undefined
    ? format_repl_value(JSON.stringify(firstWireValue), displayType ?? undefined, width)
    : "";
  const summary = formatTimeSummary("vm", wallSecs);
  return {
    ok: true,
    formatted: formatMeasuredOutput(valueFormatted, summary),
    typeLinks: shiftTypeLinksForValue(valueFormatted, displayType, compiled.phrase.type_links),
    stdout: firstStdout,
    stderr: "",
  };
};

const dispatch = async (req: VmWorkerRequest): Promise<unknown> => {
  if (paused !== undefined && CHANGES_SESSION.has(req.action)) {
    throw new PhrasePaused("a phrase is paused: :continue or :abort it first");
  }
  switch (req.action) {
    case "init":
      await ensureInit(req.config, req.interruptBuffer);
      return {
        ready: true,
        compilerVersion: compiler_version(),
        compilerHash: image_compiler_hash(),
        memoryIrHash: image_memory_ir_hash(),
      } satisfies VmInitResult;
    case "submit":
      await ensureInit();
      return handleSubmit(req.input, req.evaluate ?? true, req.width ?? 80, req.limits);
    case "debug":
      await ensureInit();
      return handleDebug(req.input, req.width ?? 80);
    case "submit_handle":
      await ensureInit();
      return handleCommand("handle", req.expr, req.evaluate ?? true);
    case "submit_provide":
      await ensureInit();
      return handleCommand("provide", req.expr, req.evaluate ?? true);
    case "compile_only": {
      await ensureInit();
      if (req.kind === "handle") return handleCommand("handle", req.input, false);
      if (req.kind === "provide") return handleCommand("provide", req.input, false);
      return handleSubmit(req.input, false, 80);
    }
    case "format_value": {
      await ensureInit();
      return format_repl_value(
        JSON.stringify(req.wireValue),
        req.displayType ?? undefined,
        req.width ?? 80,
      );
    }
    case "inspect": {
      await ensureInit();
      if (compiler === undefined) throw new Error("compiler unavailable");
      switch (req.command) {
        case "type": return JSON.parse(compiler.type_of(req.arg)) as unknown;
        case "kind": return JSON.parse(compiler.kind_of(req.arg)) as unknown;
        case "info": return JSON.parse(compiler.info_of(req.arg)) as unknown;
        case "browse": return JSON.parse(compiler.browse(req.arg)) as unknown;
        case "ls": return JSON.parse(compiler.list_scope(req.arg)) as unknown;
        case "doc": return JSON.parse(compiler.doc_of(req.arg, req.width ?? 80)) as unknown;
        case "search": return JSON.parse(compiler.search(req.arg, false)) as unknown;
        case "search_all": return JSON.parse(compiler.search(req.arg, true)) as unknown;
      }
    }
    case "view_ir": {
      await ensureInit();
      if (compiler === undefined) throw new Error("compiler unavailable");
      return JSON.parse(compiler.view_ir(req.expr, req.opt, req.all)) as InspectResult;
    }
    case "compile_measure": {
      await ensureInit();
      if (compiler === undefined) throw new Error("compiler unavailable");
      return JSON.parse(compiler.compile_measure(req.expr)) as unknown;
    }
    case "measure_alloc": {
      await ensureInit();
      return handleMeasureAlloc(req.expr, req.checkLeaks, req.width ?? 80, req.limits);
    }
    case "measure_time": {
      await ensureInit();
      return handleMeasureTime(req.expr, req.runs, req.width ?? 80, req.limits);
    }
    case "bytecode": {
      await ensureInit();
      if (compiler === undefined) throw new Error("compiler unavailable");
      const compiled = JSON.parse(compiler.compile_bytecode_view(req.expr, req.release)) as {
        readonly ok: boolean;
        readonly module?: string;
        readonly expression?: boolean;
        readonly is_task?: boolean;
        readonly signature?: string | null;
        readonly signature_links?: ReadonlyArray<DocLink>;
        readonly entry?: MemoryName;
        readonly root?: MemoryName | null;
        readonly memory_ir_cbor_b64?: string;
        readonly message?: string;
        readonly diagnostics?: ReadonlyArray<unknown>;
      };
      if (!compiled.ok || !compiled.memory_ir_cbor_b64 || !compiled.module || !compiled.entry) {
        return {
          ok: false,
          message: compiled.message,
          diagnostics: compiled.diagnostics,
        } satisfies BytecodeResult;
      }
      const disasm = JSON.parse(
        disassemble_bytecode(
          compiled.memory_ir_cbor_b64,
          compiled.module,
          JSON.stringify(compiled.entry),
          compiled.root == null ? undefined : JSON.stringify(compiled.root),
        ),
      ) as { readonly ok: boolean; readonly view?: DisasmView; readonly message?: string };
      if (!disasm.ok || disasm.view === undefined) {
        return {
          ok: false,
          message: disasm.message ?? "bytecode disassembly failed",
        } satisfies BytecodeResult;
      }
      return {
        ok: true,
        phrase: req.expr,
        release: req.release,
        expression: compiled.expression ?? false,
        isTask: compiled.is_task ?? false,
        signature: compiled.signature ?? null,
        signatureLinks: compiled.signature_links ?? [],
        view: disasm.view,
      } satisfies BytecodeResult;
    }
    case "complete":
      await ensureInit();
      return JSON.parse(compiler!.complete(req.input, req.at, req.dotted)) as unknown;
    case "hover":
      await ensureInit();
      return JSON.parse(compiler!.hover(req.input, req.at)) as unknown;
    case "signature_help":
      await ensureInit();
      return JSON.parse(compiler!.signature_help(req.input, req.at)) as unknown;
    case "semantic_tokens":
      await ensureInit();
      return JSON.parse(compiler!.semantic_tokens(req.input)) as unknown;
    case "classify":
      await ensureInit();
      return JSON.parse(compiler!.classify(req.input)) as unknown;
    case "preview_fix":
      await ensureInit();
      return JSON.parse(compiler!.preview_fix()) as unknown;
    case "interrupt":
      interruptRequested = true;
      return { signaled: true };
    case "drop_last":
      await ensureInit();
      return { dropped: compiler!.drop_last() };
    case "reset":
      await ensureInit(req.config);
      paused = undefined;
      compiler!.reset();
      vm!.reset();
      return { reset: true };
    case "set_fetch_enabled":
      await ensureInit();
      vm!.set_fetch_enabled(req.enabled);
      return { fetchEnabled: vm!.fetch_enabled() };
    case "save_image": {
      await ensureInit();
      const interfacesCbor = compiler!.export_phrase_interfaces();
      const replMetaCbor = compiler!.export_repl_meta();
      const bytes = vm!.save_repl_image(interfacesCbor, replMetaCbor);
      const summary = JSON.parse(vm!.last_save_summary()) as {
        readonly moduleCount: number;
        readonly skippedHostResources: ReadonlyArray<string>;
      };
      return {
        bytes,
        compilerVersion: compiler_version(),
        compilerHash: image_compiler_hash(),
        memoryIrHash: image_memory_ir_hash(),
        moduleCount: summary.moduleCount,
        skippedHostResources: summary.skippedHostResources,
      } satisfies SaveReplImageResult;
    }
    case "load_image": {
      await ensureInit();
      const loaded = JSON.parse(vm!.load_repl_image(req.bytes)) as {
        readonly loadedModules: ReadonlyArray<string>;
        readonly restoredValues: number;
        readonly replMetaB64: string | null;
        readonly droppedBreakpoints?: number;
      };
      const metaBytes = loaded.replMetaB64 === null
        ? new Uint8Array(0)
        : Uint8Array.from(atob(loaded.replMetaB64), (c) => c.charCodeAt(0));
      const imported = JSON.parse(compiler!.import_image_meta(metaBytes)) as {
        readonly phrases: ReadonlyArray<RestoredPhraseInfo>;
        readonly lostBindings: ReadonlyArray<RestoredLostBindingInfo>;
      };
      return {
        loadedModules: loaded.loadedModules,
        restoredValues: loaded.restoredValues,
        phrases: imported.phrases,
        lostBindings: imported.lostBindings,
        droppedBreakpoints: loaded.droppedBreakpoints ?? 0,
      } satisfies LoadReplImageResult;
    }
    case "enter_lost_let_bang": {
      await ensureInit();
      return JSON.parse(
        compiler!.enter_lost_let_bang(
          req.phraseId,
          req.source,
          JSON.stringify(req.binders ?? []),
          req.reason,
        ),
      ) as EnterLostLetBangResult;
    }
    case "replay_declaration":
      await ensureInit();
      return handleReplayDeclaration(req.phraseId, req.input, req.evaluate);
    case "phrase_source":
      await ensureInit();
      return { source: compiler!.phrase_source(req.phraseId) ?? null };
    case "switch_backend":
      // The VM's paused phrase ends: other engines cannot run it on.
      if (req.backend !== "vm" && paused !== undefined && vm !== undefined) {
        vm.abandon();
        compiler?.drop_last();
        paused = undefined;
      }
      return { backend: req.backend, debugging: vm?.debugging() ?? false };
  }
};

onmessage = (event: MessageEvent<VmWorkerRequest>): void => {
  const req = event.data;
  if (req.action === "interrupt") {
    interruptRequested = true;
    post({ id: req.id, ok: true, result: { signaled: true } });
    return;
  }
  void dispatch(req).then(
    (result) => post({ id: req.id, ok: true, result }),
    (error: unknown) => {
      const message = error instanceof PhrasePaused
        ? error.message
        : error instanceof Error ? (error.stack ?? error.message) : String(error);
      post({ id: req.id, ok: false, error: message });
    },
  );
};
