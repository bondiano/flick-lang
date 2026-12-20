// Shared typed message protocol for the web REPL VM worker (#1028),
// rt JS worker (#1029), and host session controller.

import type { CompiledJsRequest } from "../playground/component-types.ts";

export type { CompiledJsRequest };

export type ReplBackend = "vm" | "js";

export interface PrintLimits {
  readonly max_depth: number;
  readonly max_list_items: number;
  readonly max_record_fields: number;
}

export type ValueShape =
  | { readonly kind: "int64" }
  | { readonly kind: "uint64" }
  | { readonly kind: "bigint" }
  | { readonly kind: "float" }
  | { readonly kind: "list"; readonly elem: ValueShape }
  | { readonly kind: "tuple"; readonly items: ReadonlyArray<ValueShape> }
  | { readonly kind: "record"; readonly fields: ReadonlyArray<readonly [string, ValueShape]> }
  | { readonly kind: "ref"; readonly inner: ValueShape }
  | { readonly kind: "opaque"; readonly name: string }
  | { readonly kind: "function" }
  | { readonly kind: "task" }
  | { readonly kind: "dynamic" };

export interface TypeDescriptor {
  readonly display: string;
  readonly opaque_name?: string | null | undefined;
  readonly is_function?: boolean | undefined;
  readonly error_display?: string | null | undefined;
  readonly shape?: ValueShape | null | undefined;
}

export type WireValue =
  | { readonly kind: "unit" }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "number"; readonly text: string }
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "list"; readonly items: ReadonlyArray<WireValue>; readonly truncated: number }
  | { readonly kind: "tuple"; readonly items: ReadonlyArray<WireValue> }
  | {
      readonly kind: "record";
      readonly fields: ReadonlyArray<readonly [string, WireValue]>;
      readonly truncated: number;
    }
  | { readonly kind: "constructor"; readonly name: string; readonly fields: ReadonlyArray<WireValue> }
  | { readonly kind: "function" }
  | { readonly kind: "task" }
  | { readonly kind: "ref"; readonly inner: WireValue }
  | { readonly kind: "opaque"; readonly type_name: string }
  | { readonly kind: "shown"; readonly text: string }
  | { readonly kind: "cycle" }
  | { readonly kind: "ellipsis" };

export interface MemoryName {
  readonly module: string;
  readonly name: string;
}

export interface LetBangBinderValue {
  readonly name: string;
  readonly wireValue: WireValue;
}

export interface JsChunkPayload {
  readonly module: string;
  readonly path: string;
  readonly code: string;
  readonly imports: ReadonlyArray<string>;
  readonly entry_symbol: string | null;
  readonly builtins: Readonly<Record<string, string>>;
}

export interface HandlerStylePayload {
  readonly kind: "thunk" | "task";
  readonly returns_task: boolean;
}

export interface CompiledPhrasePayload {
  readonly kind: "expression" | "declaration" | "let_bang" | "handle" | "provide";
  readonly index: number;
  readonly module: string;
  readonly source: string;
  readonly is_task: boolean;
  readonly display_type: string | null;
  readonly err_type: string | null;
  readonly show_fn: string | null;
  readonly type_descriptor: TypeDescriptor | null;
  readonly let_bang_binders: ReadonlyArray<string>;
  readonly let_bang_binder_types: ReadonlyArray<{
    readonly name: string;
    readonly type_descriptor: TypeDescriptor;
  }>;
  readonly handler_style?: HandlerStylePayload | undefined;
  readonly handled_effects?: ReadonlyArray<string> | undefined;
  readonly provided_services?: ReadonlyArray<string> | undefined;
  readonly js: JsChunkPayload;
}

export interface CompiledSessionPayload extends Omit<CompiledPhrasePayload, "js"> {
  readonly js: JsChunkPayload | null;
  readonly js_request?: CompiledJsRequest | null | undefined;
}

export interface ReplSandboxConfig {
  readonly fuel?: number | undefined;
  readonly heapBytes?: number | undefined;
  readonly wallTimeMs?: number | undefined;
  readonly maxStackDepth?: number | undefined;
  readonly fetchEnabled?: boolean | undefined;
  readonly hostMode?: "live" | "deterministic" | undefined;
  readonly native?: boolean | undefined;
  readonly forceRegionGuardFail?: boolean | undefined;
}

export type ReplEvalOutcome =
  | {
      readonly kind: "value";
      readonly wireValue: WireValue;
      readonly formatted: string;
      readonly displayType: string | null;
      readonly typeLinks: ReadonlyArray<DocLink>;
      readonly stdout: string;
      readonly stderr: string;
    }
  | {
      readonly kind: "declaration";
      readonly label?: string | undefined;
      readonly stdout: string;
      readonly stderr: string;
    }
  | {
      readonly kind: "let_bang";
      readonly binders: ReadonlyArray<LetBangBinderValue>;
      readonly stdout: string;
      readonly stderr: string;
    }
  | {
      readonly kind: "diagnostics";
      readonly diagnostics: ReadonlyArray<unknown>;
      readonly fix: unknown;
    }
  | {
      readonly kind: "typed_error";
      readonly rendered: string;
      readonly errorType: string | null;
      readonly stdout: string;
      readonly stderr: string;
    }
  | {
      readonly kind: "unhandled_effect";
      readonly effect: string;
      readonly op: string;
      readonly stdout: string;
      readonly stderr: string;
    }
  | {
      readonly kind: "interrupted";
      readonly stdout: string;
      readonly stderr: string;
    }
  | {
      readonly kind: "capability_denied";
      readonly capability: string;
      readonly binding: string;
      readonly stdout: string;
      readonly stderr: string;
    }
  | {
      readonly kind: "limit_exceeded";
      readonly limit: string;
      readonly message: string;
      readonly stdout: string;
      readonly stderr: string;
    }
  | {
      readonly kind: "fault";
      readonly message: string;
      readonly stdout: string;
      readonly stderr: string;
    }
  | {
      /** What a debugger command or stop prints. */
      readonly kind: "debugger";
      readonly text: string;
      readonly stdout: string;
      readonly stderr: string;
    };

export interface DocLink {
  readonly from: number;
  readonly to: number;
  readonly target: string;
  readonly kind: string;
}

export interface DocSectionPayload {
  readonly header: string;
  readonly links: ReadonlyArray<DocLink>;
  readonly markdown: string | null;
}

export type InspectCommand =
  | "type"
  | "kind"
  | "info"
  | "browse"
  | "ls"
  | "doc"
  | "search"
  | "search_all";

export interface InspectResult {
  readonly ok: boolean;
  readonly text?: string | undefined;
  readonly links?: ReadonlyArray<DocLink> | undefined;
  readonly sections?: ReadonlyArray<DocSectionPayload> | undefined;
  readonly message?: string | undefined;
  readonly diagnostics?: ReadonlyArray<unknown> | undefined;
}

export interface AllocStats {
  readonly allocations: number;
  readonly frees: number;
  readonly reuses: number;
  readonly reuse_fallbacks: number;
  readonly dups: number;
  readonly drops: number;
  readonly peak_live_objects: number;
  readonly leaked_objects: number;
}

export type MeasureResult =
  | {
      readonly ok: true;
      readonly formatted: string;
      readonly typeLinks: ReadonlyArray<DocLink>;
      readonly stdout: string;
      readonly stderr: string;
      readonly stats?: AllocStats | undefined;
    }
  | {
      readonly ok: false;
      readonly outcome: ReplEvalOutcome;
    };

/** A diagnostic of a source-pane save, placed by 0-based line and UTF-16 column. */
export interface SourceDiagnostic {
  readonly code: string;
  readonly severity: "error" | "warning" | "info";
  readonly message: string;
  readonly start: readonly [number, number];
  readonly end: readonly [number, number];
}

/** A save of the source pane: `ok` when it checked and became `revision`, otherwise `revision` stays accepted. */
export interface SaveSourceResult {
  readonly ok: boolean;
  readonly revision: number;
  readonly diagnostics: ReadonlyArray<SourceDiagnostic>;
  /** The reload report when the save checks but breaks committed phrases. */
  readonly incompatible?: string | null;
}

/** A committed phrase a full reload did not bring back, and why. */
export interface UnreplayedPhrase {
  readonly id: number;
  readonly source: string;
  readonly message: string;
}

/** A save with a full reload: the save, and what of the session did not come back. */
export interface ReloadSourceResult extends SaveSourceResult {
  readonly lostBindings: ReadonlyArray<string>;
  readonly failedPhrases: ReadonlyArray<UnreplayedPhrase>;
}

/**
 * One watch calculated at an accepted revision, or why it has no value there:
 * `refused` when it does not check, is not a pure value or needs a capability.
 */
export type WatchResult =
  | { readonly status: "current"; readonly value: string; readonly type: string }
  | { readonly status: "failed" | "interrupted" | "refused"; readonly message: string };

/** The session's watches calculated at `revision`, in the order asked. */
export interface RunWatchesResult {
  readonly revision: number;
  readonly watches: ReadonlyArray<WatchResult>;
}

export interface CompiledMeasurePayload {
  readonly ok: true;
  readonly phrase: {
    readonly module: string;
    readonly is_task: boolean;
    readonly display_type: string | null;
    readonly err_type: string | null;
    readonly type_descriptor: TypeDescriptor | null;
    readonly type_links: ReadonlyArray<DocLink>;
  };
  readonly vm: {
    readonly module: string;
    readonly entry: MemoryName;
    readonly root: MemoryName | null;
    readonly memory_ir_cbor_b64: string | null;
  } | null;
  readonly js: JsChunkPayload | null;
  readonly js_request?: CompiledJsRequest | null | undefined;
}

export interface DisasmStats {
  readonly phrase_functions: number;
  readonly session_functions: number;
  readonly folded_session_lines: number;
  readonly phrase_instructions: number;
  readonly total_instructions: number;
  readonly max_slots: number;
  readonly phrase_fused: number;
  readonly total_fused: number;
  readonly fused_compute: number;
  readonly fused_compare_branch: number;
  readonly fused_match: number;
  readonly fused_tail: number;
  readonly fused_cell: number;
  readonly fused_other: number;
  readonly perceus_dups: number;
  readonly perceus_drops: number;
  readonly perceus_reuses: number;
  readonly candidate_functions: number;
  readonly loop_candidate_functions: number;
  readonly vm_only_functions: number;
}

export interface DisasmInstr {
  readonly pc: number;
  readonly opcode: string;
  readonly family: string;
  readonly operands: string;
  readonly fused: string | null;
  readonly loop_region: boolean;
  readonly perceus: string | null;
  readonly target_fn: number | null;
  readonly jumps: ReadonlyArray<number>;
}

export interface DisasmFunction {
  readonly index: number;
  readonly ir_code: number;
  readonly in_phrase: boolean;
  readonly is_entry: boolean;
  readonly is_root: boolean;
  readonly symbol: string | null;
  readonly params: ReadonlyArray<number>;
  readonly slots: number;
  readonly native_region: string;
  readonly vm_only_reason: string | null;
  readonly fused_count: number;
  readonly jump_targets: ReadonlyArray<number>;
  readonly instructions: ReadonlyArray<DisasmInstr>;
}

export interface DisasmGlobal {
  readonly index: number;
  readonly code: number;
  readonly module: string;
  readonly name: string;
  readonly in_phrase: boolean;
}

export interface DisasmOp {
  readonly index: number;
  readonly effect: string;
  readonly op: string;
  readonly console_fallback: boolean;
}

export interface DisasmPools {
  readonly globals: ReadonlyArray<DisasmGlobal>;
  readonly tags: ReadonlyArray<string>;
  readonly operations: ReadonlyArray<DisasmOp>;
  readonly dictionary_fields: ReadonlyArray<string>;
  readonly loops: ReadonlyArray<string>;
}

export interface DisasmView {
  readonly phrase_module: string;
  readonly entry: number;
  readonly root: number | null;
  readonly stats: DisasmStats;
  readonly functions: ReadonlyArray<DisasmFunction>;
  readonly pools: DisasmPools;
  readonly text_phrase: string;
  readonly text_all: string;
}

export interface BytecodeResult {
  readonly ok: boolean;
  readonly phrase?: string | undefined;
  readonly release?: boolean | undefined;
  readonly expression?: boolean | undefined;
  readonly isTask?: boolean | undefined;
  readonly signature?: string | null | undefined;
  readonly signatureLinks?: ReadonlyArray<DocLink> | undefined;
  readonly view?: DisasmView | undefined;
  readonly message?: string | undefined;
  readonly diagnostics?: ReadonlyArray<unknown> | undefined;
}

export interface ClassifyResult {
  readonly status: "complete" | "incomplete";
  readonly indent: string;
}

export interface SwitchBackendReport {
  readonly backend: ReplBackend;
  readonly replayedDeclarations: number;
  readonly restoredLetBang: ReadonlyArray<string>;
  readonly lostLetBang: ReadonlyArray<string>;
  /** The VM has breakpoints, which phrases on this other backend run past. */
  readonly inactiveBreakpoints?: boolean | undefined;
}

export interface SubmitResult {
  readonly outcome: ReplEvalOutcome;
  readonly compiled?: CompiledSessionPayload | undefined;
  readonly warnings: ReadonlyArray<unknown>;
  readonly taintedLost?: boolean | undefined;
  /** Where a paused phrase stopped, `Module.fn:42`; `null` once none is. */
  readonly debugLocation?: string | null | undefined;
}

export interface VmInitResult {
  readonly ready: true;
  readonly compilerVersion: string;
  readonly compilerHash: string;
  readonly memoryIrHash: string;
  /** The official packages the REPL's picker offers, `std` first. */
  readonly offeredPackages: ReadonlyArray<string>;
}

export interface SaveReplImageResult {
  readonly bytes: Uint8Array;
  readonly compilerVersion: string;
  readonly compilerHash: string;
  readonly memoryIrHash: string;
  readonly moduleCount: number;
  readonly skippedHostResources: ReadonlyArray<string>;
}

export interface RestoredPhraseInfo {
  readonly id: number;
  readonly module: string;
  readonly kind: "import" | "declaration" | "let_bang" | "expression" | "handle" | "provide";
  readonly source: string;
  readonly letBangBinders: ReadonlyArray<string>;
}

export interface RestoredLostBindingInfo {
  readonly name: string;
  readonly phraseId: number;
  readonly reason: string;
}

export interface LoadReplImageResult {
  readonly loadedModules: ReadonlyArray<string>;
  readonly restoredValues: number;
  /** Breakpoints of the session the image replaced, which it dropped. */
  readonly droppedBreakpoints?: number | undefined;
  readonly phrases: ReadonlyArray<RestoredPhraseInfo>;
  readonly lostBindings: ReadonlyArray<RestoredLostBindingInfo>;
}

export interface EnterLostLetBangResult {
  readonly ok: boolean;
  readonly binders?: ReadonlyArray<string> | undefined;
  readonly diagnostics?: ReadonlyArray<unknown> | undefined;
}

// --- VM Worker Protocol (#1028) ---

export type VmWorkerOperation =
  | {
      readonly action: "init";
      readonly config?: ReplSandboxConfig | undefined;
      readonly interruptBuffer?: SharedArrayBuffer | undefined;
      /** The official packages a new session sees, so that a respawned worker keeps the selection. */
      readonly packages?: ReadonlyArray<string> | undefined;
    }
  | {
      readonly action: "submit";
      readonly input: string;
      readonly evaluate?: boolean | undefined;
      readonly width?: number | undefined;
      readonly limits?: PrintLimits | undefined;
    }
  | {
      readonly action: "debug";
      readonly input: string;
      readonly width?: number | undefined;
    }
  | {
      readonly action: "submit_handle";
      readonly expr: string;
      readonly evaluate?: boolean | undefined;
    }
  | {
      readonly action: "submit_provide";
      readonly expr: string;
      readonly evaluate?: boolean | undefined;
    }
  | {
      readonly action: "compile_only";
      readonly input: string;
      readonly kind?: "phrase" | "handle" | "provide" | undefined;
    }
  | {
      readonly action: "format_value";
      readonly wireValue: WireValue;
      readonly displayType: string | null;
      readonly width?: number | undefined;
    }
  | {
      readonly action: "inspect";
      readonly command: InspectCommand;
      readonly arg: string;
      readonly width?: number | undefined;
    }
  | {
      readonly action: "view_ir";
      readonly expr: string;
      readonly opt: boolean;
      readonly all: boolean;
    }
  | {
      readonly action: "bytecode";
      readonly expr: string;
      readonly release: boolean;
    }
  | {
      readonly action: "measure_alloc";
      readonly expr: string;
      readonly checkLeaks: boolean;
      readonly width?: number | undefined;
      readonly limits?: PrintLimits | undefined;
    }
  | {
      readonly action: "measure_time";
      readonly expr: string;
      readonly runs: number;
      readonly width?: number | undefined;
      readonly limits?: PrintLimits | undefined;
    }
  | { readonly action: "save_source"; readonly text: string }
  | { readonly action: "reload_source"; readonly text: string }
  | {
      readonly action: "run_watches";
      readonly exprs: ReadonlyArray<string>;
      readonly width?: number | undefined;
      readonly limits?: PrintLimits | undefined;
    }
  | {
      readonly action: "compile_measure";
      readonly expr: string;
      readonly engine?: ReplBackend | undefined;
    }
  | { readonly action: "complete"; readonly input: string; readonly at: number; readonly dotted: boolean }
  | { readonly action: "hover"; readonly input: string; readonly at: number }
  | { readonly action: "signature_help"; readonly input: string; readonly at: number }
  | { readonly action: "semantic_tokens"; readonly input: string }
  | { readonly action: "classify"; readonly input: string }
  | { readonly action: "preview_fix" }
  | { readonly action: "interrupt" }
  | { readonly action: "drop_last" }
  | { readonly action: "reset"; readonly config?: ReplSandboxConfig | undefined }
  | { readonly action: "select_packages"; readonly packages: ReadonlyArray<string> }
  | { readonly action: "set_fetch_enabled"; readonly enabled: boolean }
  | { readonly action: "save_image" }
  | { readonly action: "load_image"; readonly bytes: Uint8Array }
  | {
      readonly action: "enter_lost_let_bang";
      readonly phraseId: number;
      readonly source: string;
      readonly binders?: ReadonlyArray<string> | undefined;
      readonly reason: string;
    }
  | {
      readonly action: "replay_declaration";
      readonly phraseId: number;
      readonly input: string;
      readonly evaluate: boolean;
    }
  | { readonly action: "phrase_source"; readonly phraseId: number }
  | { readonly action: "switch_backend"; readonly backend: ReplBackend }
  | { readonly action: "confirm_js_builtins"; readonly modules: ReadonlyArray<string> };

export type VmWorkerRequest = VmWorkerOperation & { readonly id: number };

export type VmWorkerEvent =
  | { readonly stream: "stdout" | "stderr"; readonly text: string }
  | { readonly id: number; readonly ok: true; readonly result: unknown }
  | { readonly id: number; readonly ok: false; readonly error: string };

// --- JS Worker Protocol (#1029) ---

export type JsWorkerOperation =
  | { readonly action: "init" }
  | {
      readonly action: "eval_chunk";
      readonly compiled: CompiledPhrasePayload;
      readonly limits?: PrintLimits | undefined;
      readonly ephemeral?: boolean | undefined;
    }
  | { readonly action: "interrupt" }
  | { readonly action: "reset" };

export type JsWorkerRequest = JsWorkerOperation & { readonly id: number };

export type JsWorkerEvent =
  | { readonly stream: "stdout" | "stderr"; readonly text: string }
  | { readonly id: number; readonly ok: true; readonly result: unknown }
  | { readonly id: number; readonly ok: false; readonly error: string };
