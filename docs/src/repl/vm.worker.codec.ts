// Raw compiler/VM worker JSON payloads and outcome mapping helpers for vm.worker.ts.

import { format_repl_value } from "../playground/wasm/flick_wasm.js";
import type {
  CompiledJsRequest,
  CompiledSessionPayload,
  DocLink,
  HandlerStylePayload,
  JsChunkPayload,
  LetBangBinderValue,
  MemoryName,
  ReplEvalOutcome,
  TypeDescriptor,
  WireValue,
} from "./protocol.ts";

export interface RawSubmitOk {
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
  } | null;
  readonly js: JsChunkPayload | null;
  readonly js_request?: CompiledJsRequest | null;
}

export interface RawSubmitErr {
  readonly ok: false;
  readonly diagnostics: ReadonlyArray<unknown>;
  readonly fix?: unknown;
}

export type RawSubmit = RawSubmitOk | RawSubmitErr;

export interface VmOutcomeJson {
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
  /** A debugger stop's report, where it stopped, and the step of a machine that it is at (`kind: "stopped"`). */
  readonly report?: string;
  readonly location?: string | null;
  readonly step?: unknown;
}

export interface VmStepJson {
  readonly status: "yielded" | "completed" | "faulted" | "stopped";
  readonly fuelUsed?: number;
  readonly outcome?: VmOutcomeJson;
  readonly message?: string;
  readonly stdout?: string;
  readonly report?: string;
  readonly location?: string | null;
  readonly step?: unknown;
}

/** The expression phrase a debugger stop paused, until it ends. */
export interface PausedPhrase {
  readonly raw: RawSubmitOk;
  readonly compiled: CompiledSessionPayload;
}

export const buildCompiledPayload = (raw: RawSubmitOk, source: string): CompiledSessionPayload => {
  const kind: CompiledSessionPayload["kind"] = raw.command === "handle"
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
    js: raw.js ?? null,
    js_request: raw.js_request ?? null,
  };
};

export const mapVmOutcome = (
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
