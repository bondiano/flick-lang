// `:alloc`, `:leaks`, and `:time` measurement handlers for vm.worker.ts.

import { type ReplSession, format_repl_value } from "../playground/wasm/flick_wasm.js";
import type { ReplVmSession } from "../playground/wasm/flick_vm_wasm.js";
import {
  formatAllocSummary,
  formatMeasuredOutput,
  formatTimeSummary,
  shiftTypeLinksForValue,
} from "./measure.ts";
import type {
  AllocStats,
  CompiledMeasurePayload,
  MeasureResult,
  PrintLimits,
  ReplEvalOutcome,
  WireValue,
} from "./protocol.ts";
import type { VmOutcomeJson } from "./vm.worker.codec.ts";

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

export const handleMeasureAlloc = (
  compiler: ReplSession | undefined,
  vm: ReplVmSession | undefined,
  expr: string,
  checkLeaks: boolean,
  width: number,
  limits?: PrintLimits,
): MeasureResult => {
  if (compiler === undefined || vm === undefined) {
    throw new Error("VM worker not initialized");
  }
  const compiled = JSON.parse(compiler.compile_measure_with_engine(expr, "vm")) as RawCompileMeasure;
  if (!compiled.ok) return mapMeasureCompileError(compiled);
  const cbor = compiled.vm?.memory_ir_cbor_b64;
  if (!compiled.vm || !cbor) {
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

export const handleMeasureTime = (
  compiler: ReplSession | undefined,
  vm: ReplVmSession | undefined,
  expr: string,
  runs: number,
  width: number,
  limits?: PrintLimits,
): MeasureResult => {
  if (compiler === undefined || vm === undefined) {
    throw new Error("VM worker not initialized");
  }
  const count = Math.max(1, Math.floor(runs));
  const compiled = JSON.parse(compiler.compile_measure_with_engine(expr, "vm")) as RawCompileMeasure;
  if (!compiled.ok) return mapMeasureCompileError(compiled);
  const cbor = compiled.vm?.memory_ir_cbor_b64;
  if (!compiled.vm || !cbor) {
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
