// REPL debugger frame evaluation and `:handle`/`:provide`/replay command helpers for vm.worker.ts.

import type { ReplSession } from "../playground/wasm/flick_wasm.js";
import type { ReplVmSession } from "../playground/wasm/flick_vm_wasm.js";
import type {
  CompiledSessionPayload,
  MemoryName,
  PrintLimits,
  ReplBackend,
  ReplEvalOutcome,
  SubmitResult,
  TypeDescriptor,
} from "./protocol.ts";
import {
  type RawSubmit,
  type RawSubmitErr,
  type RawSubmitOk,
  type VmOutcomeJson,
  buildCompiledPayload,
  mapVmOutcome,
} from "./vm.worker.codec.ts";

export const debuggerOutcome = (text: string, stdout = ""): ReplEvalOutcome => ({
  kind: "debugger",
  text,
  stdout,
  stderr: "",
});

export const debuggerFault = (vm: ReplVmSession | undefined, message: string): SubmitResult => ({
  outcome: { kind: "fault", message, stdout: "", stderr: "" },
  warnings: [],
  debugLocation: vm?.debug_location() ?? null,
});

/**
 * A phrase at a stop: checked as a function of the selected frame's
 * values, which the VM applies it to copies of, so they stay read-only.
 */
export const evalInFrame = (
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
    return debuggerFault(machine, frame.message ?? "no phrase is paused");
  }
  const checked = JSON.parse(session.compile_in_frame(frame.source)) as {
    readonly ok: boolean;
    readonly message?: string;
    readonly vm?: { readonly entry: MemoryName; readonly memory_ir_cbor_b64: string };
    readonly display_type?: string | null;
    readonly type_descriptor?: TypeDescriptor | null;
  };
  if (!checked.ok || checked.vm === undefined) {
    return debuggerFault(machine, checked.message ?? "the phrase does not check in this frame");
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

const finishPhrase = (
  session: ReplSession,
  vmOutcome: VmOutcomeJson,
  raw: RawSubmitOk,
  compiled: CompiledSessionPayload,
  width: number,
  label?: string,
): SubmitResult => {
  const { mapped, failed } = mapVmOutcome(vmOutcome, raw, width, label);
  if (failed) {
    session.drop_last();
  }
  return {
    outcome: mapped,
    compiled: failed ? undefined : compiled,
    warnings: raw.diagnostics,
  };
};

export const handleCommand = (
  compiler: ReplSession | undefined,
  vm: ReplVmSession | undefined,
  kind: "handle" | "provide",
  expr: string,
  evaluate: boolean,
  engine: ReplBackend = evaluate ? "vm" : "js",
): SubmitResult => {
  if (compiler === undefined || vm === undefined) {
    throw new Error("VM worker not initialized");
  }
  const raw = JSON.parse(
    kind === "handle"
      ? compiler.submit_handle_with_engine(expr, engine)
      : compiler.submit_provide_with_engine(expr, engine),
  ) as RawSubmit;
  if (!raw.ok) {
    return {
      outcome: { kind: "diagnostics", diagnostics: raw.diagnostics, fix: null },
      warnings: [],
    };
  }
  const compiled = buildCompiledPayload(raw, expr);
  if (!evaluate || !raw.vm?.memory_ir_cbor_b64 || !raw.vm?.entry) {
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
  return finishPhrase(compiler, vmOutcome, raw, compiled, 80, label);
};

export const handleReplayDeclaration = (
  compiler: ReplSession | undefined,
  vm: ReplVmSession | undefined,
  phraseId: number,
  input: string,
  evaluate: boolean,
  engine: ReplBackend = evaluate ? "vm" : "js",
): SubmitResult => {
  if (compiler === undefined || vm === undefined) {
    throw new Error("VM worker not initialized");
  }
  const raw = JSON.parse(compiler.submit_replay_declaration_with_engine(phraseId, input, engine)) as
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
  if (!evaluate || !raw.vm?.memory_ir_cbor_b64) {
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
  return finishPhrase(compiler, vmOutcome, raw, compiled, 80);
};
