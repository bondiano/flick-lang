// Host-side Web REPL session controller (#1028 + #1029 + #1031).
// Orchestrates the persistent VM worker (`vm.worker.ts`), persistent JS worker
// (`js.worker.ts`), and IndexedDB storage (`storage.ts`):
// - Supports `:backend js` / `:backend vm` while preserving the inactive
//   engine's live state until `reset()`.
// - Persists named `.fvm` VM images (`:image save`, `:image load`, `:image list`)
//   with compiler version/hash compatibility checks (refusing mismatched images
//   without deleting them) and autosaves the active session for reload restore.
// - Falls back to `#1016` declaration replay + lost `let!` marking on reload
//   when a VM image cannot be loaded (hash change or `:backend js` session).
// - Handles Stop interruption with cooperative flag signaling and worker restart.

import type { BackendWorkerReply, BackendWorkerRequest } from "../playground/backend.worker.ts";
import type { RawDiagnosticEvent } from "./excerpt.ts";
import { formatMeasuredOutput, formatTimeSummary, shiftTypeLinksForValue } from "./measure.ts";
import type {
  BytecodeResult,
  ClassifyResult,
  CompiledJsRequest,
  CompiledMeasurePayload,
  CompiledPhrasePayload,
  CompiledSessionPayload,
  EnterLostLetBangResult,
  InspectCommand,
  InspectResult,
  JsChunkPayload,
  JsWorkerEvent,
  JsWorkerOperation,
  JsWorkerRequest,
  LetBangBinderValue,
  LoadReplImageResult,
  MeasureResult,
  PrintLimits,
  ReplBackend,
  ReplEvalOutcome,
  ReloadSourceResult,
  ReplSandboxConfig,
  RestoredPhraseInfo,
  RunWatchesResult,
  SaveReplImageResult,
  SaveSourceResult,
  SubmitResult,
  SwitchBackendReport,
  UnreplayedPhrase,
  VmInitResult,
  VmWorkerEvent,
  VmWorkerOperation,
  VmWorkerRequest,
} from "./protocol.ts";
import {
  AUTOSAVE_KEY,
  checkImageCompatibility,
  createIndexedDbReplStorage,
  formatBuildDescriptor,
  formatByteSize,
  formatImageMismatchMessage,
  type CompilerBuildInfo,
  type ReplStorage,
  type StoredAutosaveCell,
  type StoredAutosavePhrase,
} from "./storage.ts";
import { wireValueToFlickLiteral } from "./value.ts";
import { WorkerClient, type WorkerPort } from "./worker-client.ts";

export type { WorkerPort };

export interface ReplSessionHostOptions {
  readonly config?: ReplSandboxConfig | undefined;
  readonly interruptGraceMs?: number | undefined;
  readonly storage?: ReplStorage | undefined;
  readonly onStdout?: ((text: string) => void) | undefined;
  readonly onStderr?: ((text: string) => void) | undefined;
  readonly createVmWorker?: (() => WorkerPort<VmWorkerRequest, VmWorkerEvent>) | undefined;
  readonly createJsWorker?: (() => WorkerPort<JsWorkerRequest, JsWorkerEvent>) | undefined;
  readonly createBackendWorker?: (() => WorkerPort<BackendWorkerRequest, BackendWorkerReply>) | undefined;
}

export interface ImageOperationResult {
  readonly ok: boolean;
  readonly message: string;
  readonly backend: ReplBackend;
  readonly storageAvailable: boolean;
}

/** The source pane's text (empty when it holds nothing of its own) and its watches. */
export interface SourcePaneText {
  readonly source: string;
  readonly watches: ReadonlyArray<string>;
}

export type AutosaveRestoreOutcome =
  | { readonly kind: "unavailable" }
  | { readonly kind: "empty"; readonly storageAvailable: true }
  | {
      readonly kind: "restored_image";
      readonly backend: "vm";
      readonly cells: ReadonlyArray<StoredAutosaveCell>;
      readonly history: ReadonlyArray<string>;
      readonly lostBindings: ReadonlyArray<string>;
      readonly storageAvailable: true;
      readonly pane: SourcePaneText;
    }
  | {
      readonly kind: "restored_fallback";
      readonly backend: ReplBackend;
      readonly cells: ReadonlyArray<StoredAutosaveCell>;
      readonly history: ReadonlyArray<string>;
      readonly lostBindings: ReadonlyArray<string>;
      readonly hashChanged: boolean;
      readonly savedBuild: string;
      readonly currentBuild: string;
      readonly storageAvailable: true;
      readonly pane: SourcePaneText;
    };

type HistoryEntry =
  | { readonly id: number; readonly kind: "declaration"; readonly source: string }
  | { readonly id: number; readonly kind: "handle"; readonly source: string }
  | { readonly id: number; readonly kind: "provide"; readonly source: string }
  | {
      readonly id: number;
      readonly kind: "let_bang";
      readonly source: string;
      readonly binders: ReadonlyArray<LetBangBinderValue>;
    };

const defaultVmWorker = (): WorkerPort<VmWorkerRequest, VmWorkerEvent> =>
  new Worker(new URL("./vm.worker.ts", import.meta.url), { type: "module" });

const defaultJsWorker = (): WorkerPort<JsWorkerRequest, JsWorkerEvent> =>
  new Worker(new URL("./js.worker.ts", import.meta.url), { type: "module" });

const defaultBackendWorker = (): WorkerPort<BackendWorkerRequest, BackendWorkerReply> =>
  new Worker(new URL("../playground/backend.worker.ts", import.meta.url), { type: "module" });

const storageUnavailableText = (locale: "en" | "ru"): string =>
  locale === "ru"
    ? "Хранилище IndexedDB недоступно: сессии и образы ВМ не сохраняются."
    : "IndexedDB storage is unavailable: sessions and VM images are not saved.";

/** Maps emitted builtin `.js` file paths (`"List/Core.js"`) to Flick module names (`"List.Core"`). */
export const emittedBuiltinModules = (files: Readonly<Record<string, string>>): Array<string> => {
  const modules: Array<string> = [];
  for (const filePath of Object.keys(files)) {
    if (!filePath.endsWith(".js") || filePath.startsWith("Repl/")) continue;
    modules.push(filePath.slice(0, -3).replaceAll("/", "."));
  }
  return modules;
};

/** Why a replayed phrase did not come back, or `null` when it did. */
const replayFailure = (res: Pick<SubmitResult, "outcome" | "taintedLost">): string | null => {
  if (res.taintedLost === true) return "it uses a lost `let!` binding";
  const outcome = res.outcome;
  if (outcome.kind === "value" || outcome.kind === "declaration" || outcome.kind === "let_bang") return null;
  if (outcome.kind === "diagnostics") {
    const first = outcome.diagnostics[0] as RawDiagnosticEvent | undefined;
    if (first?.message === undefined) return "it does not check";
    return first.code ? `${first.code}: ${first.message}` : first.message;
  }
  if (outcome.kind === "typed_error") return outcome.rendered;
  return "message" in outcome ? outcome.message : outcome.kind.replaceAll("_", " ");
};

// Only an explicit Stop can turn a terminated worker into an interrupted phrase.
const stoppedByUser = new Error("VM stopped by user");

/** Stateful browser REPL controller managing VM (#1028), JS (#1029), and storage (#1031). */
export class ReplSessionHost {
  private readonly vmClient: WorkerClient<VmWorkerOperation, VmWorkerEvent>;
  private readonly jsClient: WorkerClient<JsWorkerOperation, JsWorkerEvent>;
  private readonly spawnBackendWorker: () => WorkerPort<BackendWorkerRequest, BackendWorkerReply>;
  private backendWorker: WorkerPort<BackendWorkerRequest, BackendWorkerReply> | undefined;
  private backendSeq = 0;
  private readonly backendPending = new Map<
    number,
    { readonly resolve: (reply: BackendWorkerReply) => void; readonly reject: (error: Error) => void }
  >();
  private readonly storage: ReplStorage;
  private readonly interruptGraceMs: number;
  private config: ReplSandboxConfig | undefined;
  private interruptBuffer: SharedArrayBuffer | undefined;
  private interruptView: Int32Array | undefined;
  private currentBackend: ReplBackend = "vm";
  private vmInitialized = false;
  private vmRestart: Promise<SwitchBackendReport> | undefined;
  private jsInitialized = false;
  /** The number of the evaluation that runs, or 0. */
  private activeEval = 0;
  private lastEval = 0;
  /** Where a paused phrase stopped, `Module.fn:42`, for the prompt. */
  private pausedAt: string | null = null;
  private isStorageAvailable = true;
  private cachedBuildInfo: CompilerBuildInfo = {
    compilerVersion: "0.1.0",
    compilerHash: "",
    memoryIrHash: "",
  };

  private historySeq = 0;
  private history: Array<HistoryEntry> = [];
  private autosavePhrases: Array<StoredAutosavePhrase> = [];
  private vmAppliedIds = new Set<number>();
  private jsAppliedIds = new Set<number>();
  private selectedPackages: ReadonlyArray<string> = ["std"];
  private offered: ReadonlyArray<string> = [];

  constructor(options: ReplSessionHostOptions = {}) {
    this.config = options.config;
    this.interruptGraceMs = options.interruptGraceMs ?? 500;
    this.storage = options.storage ?? createIndexedDbReplStorage();
    this.vmClient = new WorkerClient(
      options.createVmWorker ?? defaultVmWorker,
      options.onStdout,
      options.onStderr,
    );
    this.jsClient = new WorkerClient(
      options.createJsWorker ?? defaultJsWorker,
      options.onStdout,
      options.onStderr,
    );
    this.spawnBackendWorker = options.createBackendWorker ?? defaultBackendWorker;
    if (typeof SharedArrayBuffer === "function") {
      this.interruptBuffer = new SharedArrayBuffer(4);
      this.interruptView = new Int32Array(this.interruptBuffer);
    }
  }

  get backend(): ReplBackend {
    return this.currentBackend;
  }

  /** The official packages the phrases see. */
  get packages(): ReadonlyArray<string> {
    return this.selectedPackages;
  }

  /** The official packages the picker offers, once the compiler is loaded. */
  async offeredPackages(): Promise<ReadonlyArray<string>> {
    await this.ensureVm();
    return this.offered;
  }

  /**
   * Selects the official packages the phrases see, of those offered, with
   * the ones they use, and starts the session again: its phrases saw others.
   */
  async selectPackages(
    packages: ReadonlyArray<string>,
    backend?: ReplBackend,
  ): Promise<ReadonlyArray<string>> {
    await this.reset();
    await this.ensureVm();
    if (backend !== undefined) {
      this.currentBackend = backend;
      if (backend === "js") await this.ensureJs();
    }
    const reply = await this.vmClient.request<
      | ReadonlyArray<string>
      | { readonly packages: ReadonlyArray<string>; readonly offeredPackages?: ReadonlyArray<string> }
    >({
      action: "select_packages",
      packages,
      backend: this.currentBackend,
    });
    if ("packages" in reply) {
      this.selectedPackages = reply.packages;
      if (Array.isArray(reply.offeredPackages)) this.offered = reply.offeredPackages;
    } else {
      this.selectedPackages = reply;
    }
    return this.selectedPackages;
  }

  get storageAvailable(): boolean {
    return this.isStorageAvailable;
  }

  /** Returns committed session phrases in replay order (including phrases restored via `:image load`). */
  sessionPhrases(): ReadonlyArray<string> {
    return this.autosavePhrases.map((p) => {
      if (p.kind === "handle") return `:handle ${p.source}`;
      if (p.kind === "provide") return `:provide ${p.source}`;
      return p.source;
    });
  }

  async probeStorage(): Promise<boolean> {
    const ok = await this.storage.probe();
    this.isStorageAvailable = ok;
    return ok;
  }

  async getBuildInfo(): Promise<CompilerBuildInfo> {
    await this.ensureVm();
    return this.cachedBuildInfo;
  }

  private async ensureVm(): Promise<void> {
    if (this.vmInitialized && this.vmClient.alive) return;
    const init = await this.vmClient.request<Partial<VmInitResult>>({
      action: "init",
      config: this.config,
      interruptBuffer: this.interruptBuffer,
      packages: this.selectedPackages,
      backend: this.currentBackend,
    });
    if (Array.isArray(init.offeredPackages)) this.offered = init.offeredPackages;
    if (
      typeof init.compilerVersion === "string" &&
      typeof init.compilerHash === "string" &&
      typeof init.memoryIrHash === "string"
    ) {
      this.cachedBuildInfo = {
        compilerVersion: init.compilerVersion,
        compilerHash: init.compilerHash,
        memoryIrHash: init.memoryIrHash,
      };
    }
    this.vmInitialized = true;
  }

  private async confirmJsBuiltins(files: Readonly<Record<string, string>>): Promise<void> {
    const modules = emittedBuiltinModules(files);
    if (modules.length === 0) return;
    await this.vmClient.request({ action: "confirm_js_builtins", modules });
  }

  private async ensureJs(): Promise<void> {
    if (this.jsInitialized && this.jsClient.alive) return;
    await this.jsClient.request({ action: "init" });
    this.jsInitialized = true;
  }

  private terminateBackendWorker(error = new Error("backend worker terminated")): void {
    const worker = this.backendWorker;
    this.backendWorker = undefined;
    worker?.terminate();
    for (const call of this.backendPending.values()) call.reject(error);
    this.backendPending.clear();
  }

  private ensureBackendWorker(): WorkerPort<BackendWorkerRequest, BackendWorkerReply> {
    if (this.backendWorker !== undefined) return this.backendWorker;
    const worker = this.spawnBackendWorker();
    worker.onmessage = (event: MessageEvent<BackendWorkerReply>) => {
      if (this.backendWorker !== worker) return;
      const reply = event.data;
      if ("error" in reply) {
        this.terminateBackendWorker(new Error(reply.error));
        return;
      }
      const call = this.backendPending.get(reply.id);
      if (call !== undefined) {
        this.backendPending.delete(reply.id);
        call.resolve(reply);
      }
    };
    worker.onerror = (event) => {
      const msg = event.error instanceof Error ? event.error.message : (event.message || "backend worker crashed");
      this.terminateBackendWorker(new Error(msg));
    };
    this.backendWorker = worker;
    return worker;
  }

  private async emitPhraseViaBackend(
    jsRequest: CompiledJsRequest,
  ): Promise<{ readonly ok: true; readonly chunk: JsChunkPayload } | { readonly ok: false; readonly fault: ReplEvalOutcome }> {
    const worker = this.ensureBackendWorker();
    const id = ++this.backendSeq;
    const { promise, resolve, reject } = Promise.withResolvers<BackendWorkerReply>();
    this.backendPending.set(id, { resolve, reject });
    try {
      worker.postMessage({ action: "emit_phrase", id, request: jsRequest });
      const reply = await promise;
      if ("error" in reply) {
        return { ok: false, fault: { kind: "fault", message: reply.error, stdout: "", stderr: "" } };
      }
      if (reply.payload.status === "phrase_ok") {
        return { ok: true, chunk: reply.payload.chunk };
      }
      if (reply.payload.status === "err") {
        const message = reply.payload.diagnostics.map((d) => `${d.code}: ${d.message}`).join("\n");
        return {
          ok: false,
          fault: { kind: "fault", message: message || "JS backend refused phrase", stdout: "", stderr: "" },
        };
      }
      if (reply.payload.status === "transport_error") {
        return { ok: false, fault: { kind: "fault", message: reply.payload.message, stdout: "", stderr: "" } };
      }
      return {
        ok: false,
        fault: { kind: "fault", message: "unexpected backend worker reply for emit_phrase", stdout: "", stderr: "" },
      };
    } catch (error) {
      this.backendPending.delete(id);
      const message = error instanceof Error ? error.message : String(error);
      return { ok: false, fault: { kind: "fault", message, stdout: "", stderr: "" } };
    }
  }

  private async resolveCompiledForJs(
    compiled: CompiledSessionPayload,
  ): Promise<{ readonly ok: true; readonly compiled: CompiledPhrasePayload } | { readonly ok: false; readonly fault: ReplEvalOutcome }> {
    if (compiled.js !== null) {
      return { ok: true, compiled: { ...compiled, js: compiled.js } };
    }
    if (compiled.js_request != null) {
      const emitted = await this.emitPhraseViaBackend(compiled.js_request);
      if (!emitted.ok) return emitted;
      return { ok: true, compiled: { ...compiled, js: emitted.chunk } };
    }
    return {
      ok: false,
      fault: { kind: "fault", message: "missing compiled JS chunk and js_request", stdout: "", stderr: "" },
    };
  }

  private recordHistory(
    kind: "declaration" | "handle" | "provide" | "let_bang",
    source: string,
    engine: ReplBackend,
    phraseIndex?: number,
    binders?: ReadonlyArray<LetBangBinderValue>,
  ): void {
    const id = ++this.historySeq;
    const entry: HistoryEntry = kind === "let_bang"
      ? { id, kind: "let_bang", source, binders: binders ?? [] }
      : { id, kind, source };
    this.history.push(entry);
    if (engine === "vm") this.vmAppliedIds.add(id);
    else this.jsAppliedIds.add(id);
    this.autosavePhrases.push({
      id: phraseIndex ?? this.autosavePhrases.length + 1,
      kind,
      source,
      binders: binders?.map((b) => b.name),
    });
  }

  private recordExpressionPhrase(source: string, phraseIndex?: number): void {
    this.autosavePhrases.push({
      id: phraseIndex ?? this.autosavePhrases.length + 1,
      kind: "expression",
      source,
    });
  }

  private adoptRestoredPhrases(phrases: ReadonlyArray<RestoredPhraseInfo>): void {
    this.history = [];
    this.autosavePhrases = [];
    this.historySeq = 0;
    this.vmAppliedIds.clear();
    this.jsAppliedIds.clear();

    for (const p of phrases) {
      const normalizedKind: StoredAutosavePhrase["kind"] = p.kind === "import" ? "declaration" : p.kind;
      this.autosavePhrases.push({
        id: p.id,
        kind: normalizedKind,
        source: p.source,
        binders: p.letBangBinders,
      });
      if (normalizedKind === "expression") continue;
      const id = ++this.historySeq;
      if (normalizedKind === "let_bang") {
        this.history.push({
          id,
          kind: "let_bang",
          source: p.source,
          binders: p.letBangBinders.map((name) => ({
            name,
            wireValue: { kind: "opaque", type_name: "VmImageValue" },
          })),
        });
      } else {
        this.history.push({ id, kind: normalizedKind, source: p.source });
      }
      this.vmAppliedIds.add(id);
    }
  }

  /** Submits a Flick phrase (or `:backend` / `:handle` / `:provide`) on the active engine. */
  async submit(input: string, width = 80, limits?: PrintLimits): Promise<ReplEvalOutcome> {
    const trimmed = input.trim();
    const backendMatch = /^:backend\s+(vm|js)$/.exec(trimmed);
    if (backendMatch !== null) {
      const target: ReplBackend = backendMatch[1] === "js" ? "js" : "vm";
      const report = await this.switchBackend(target);
      const parts = [`switched backend to ${report.backend}`];
      if (report.lostLetBang.length > 0) {
        parts.push(`lost non-data bindings: ${report.lostLetBang.join(", ")}`);
      }
      if (report.inactiveBreakpoints === true) {
        parts.push("breakpoints stop phrases only on the vm backend");
      }
      return { kind: "declaration", label: parts.join("; "), stdout: "", stderr: "" };
    }
    if (/^:handle\s+/.test(trimmed)) {
      return this.submitCommand("handle", trimmed.replace(/^:handle\s+/, ""));
    }
    if (/^:provide\s+/.test(trimmed)) {
      return this.submitCommand("provide", trimmed.replace(/^:provide\s+/, ""));
    }

    await this.ensureVm();
    this.activeEval = ++this.lastEval;
    try {
      if (this.currentBackend === "vm") {
        const res = await this.vmClient.request<SubmitResult>({
          action: "submit",
          input,
          evaluate: true,
          width,
          limits,
        });
        this.pausedAt = res.debugLocation ?? null;
        if (res.compiled !== undefined) {
          if (res.outcome.kind === "declaration") {
            this.recordHistory("declaration", input, "vm", res.compiled.index);
          } else if (res.outcome.kind === "let_bang") {
            this.recordHistory("let_bang", input, "vm", res.compiled.index, res.outcome.binders);
          } else if (res.outcome.kind === "value") {
            this.recordExpressionPhrase(input, res.compiled.index);
          }
        }
        return res.outcome;
      }

      await this.ensureJs();
      const compiledRes = await this.vmClient.request<SubmitResult>({
        action: "compile_only",
        input,
        kind: "phrase",
      });
      if (compiledRes.outcome.kind === "diagnostics" || compiledRes.compiled === undefined) {
        return compiledRes.outcome;
      }
      const { outcome: jsOutcome, builtins } = await this.evalOnJs(compiledRes.compiled, width, limits);
      if (
        jsOutcome.kind === "typed_error" ||
        jsOutcome.kind === "unhandled_effect" ||
        jsOutcome.kind === "interrupted" ||
        jsOutcome.kind === "fault"
      ) {
        await this.vmClient.request({ action: "drop_last" });
      } else {
        if (builtins !== undefined) {
          await this.confirmJsBuiltins(builtins);
        }
        if (jsOutcome.kind === "declaration") {
          this.recordHistory("declaration", input, "js", compiledRes.compiled.index);
        } else if (jsOutcome.kind === "let_bang") {
          this.recordHistory("let_bang", input, "js", compiledRes.compiled.index, jsOutcome.binders);
        } else if (jsOutcome.kind === "value") {
          this.recordExpressionPhrase(input, compiledRes.compiled.index);
        }
      }
      return jsOutcome;
    } catch (error) {
      if (error !== stoppedByUser) throw error;
      // The next phrase may use any of the declarations being replayed.
      await this.vmRestart;
      return { kind: "interrupted", stdout: "", stderr: "" };
    } finally {
      this.activeEval = 0;
    }
  }

  /** Where a paused phrase stopped, `Module.fn:42`; `null` when none is. */
  get debugLocation(): string | null {
    return this.pausedAt;
  }

  /**
   * Runs a debugger command (`:break`, `:continue`, `:stack`, ...) on the VM.
   * Another engine has no debugger and says so rather than ignore it.
   */
  async debug(input: string, width = 80): Promise<ReplEvalOutcome> {
    await this.ensureVm();
    if (this.currentBackend !== "vm") {
      return { kind: "fault", message: "debugging needs :backend vm", stdout: "", stderr: "" };
    }
    this.activeEval = ++this.lastEval;
    try {
      const res = await this.vmClient.request<SubmitResult>({ action: "debug", input, width });
      this.pausedAt = res.debugLocation ?? null;
      if (res.compiled !== undefined && res.outcome.kind === "value") {
        this.recordExpressionPhrase(res.compiled.source, res.compiled.index);
      }
      return res.outcome;
    } finally {
      this.activeEval = 0;
    }
  }

  private async submitCommand(kind: "handle" | "provide", expr: string): Promise<ReplEvalOutcome> {
    await this.ensureVm();
    if (this.currentBackend === "vm") {
      const res = await this.vmClient.request<SubmitResult>(
        kind === "handle"
          ? { action: "submit_handle", expr, evaluate: true }
          : { action: "submit_provide", expr, evaluate: true },
      );
      if (res.compiled !== undefined && res.outcome.kind === "declaration") {
        this.recordHistory(kind, expr, "vm", res.compiled.index);
      }
      return res.outcome;
    }
    await this.ensureJs();
    const compiledRes = await this.vmClient.request<SubmitResult>({
      action: "compile_only",
      input: expr,
      kind,
    });
    if (compiledRes.outcome.kind === "diagnostics" || compiledRes.compiled === undefined) {
      return compiledRes.outcome;
    }
    const { outcome: jsOutcome, builtins } = await this.evalOnJs(compiledRes.compiled, 80);
    if (jsOutcome.kind === "declaration") {
      if (builtins !== undefined) {
        await this.confirmJsBuiltins(builtins);
      }
      this.recordHistory(kind, expr, "js", compiledRes.compiled.index);
    } else {
      await this.vmClient.request({ action: "drop_last" });
    }
    return jsOutcome;
  }

  private async evalOnJs(
    compiled: CompiledSessionPayload,
    width: number,
    limits?: PrintLimits,
  ): Promise<{ readonly outcome: ReplEvalOutcome; readonly builtins?: Readonly<Record<string, string>> }> {
    const resolved = await this.resolveCompiledForJs(compiled);
    if (!resolved.ok) return { outcome: resolved.fault };
    const outcome = await this.jsClient.request<ReplEvalOutcome>({
      action: "eval_chunk",
      compiled: resolved.compiled,
      limits,
    });
    if (outcome.kind === "value") {
      const formatted = await this.vmClient.request<string>({
        action: "format_value",
        wireValue: outcome.wireValue,
        displayType: outcome.displayType,
        width,
      });
      return { outcome: { ...outcome, formatted }, builtins: resolved.compiled.js.builtins };
    }
    return { outcome, builtins: resolved.compiled.js.builtins };
  }

  /**
   * Switches between `"vm"` and `"js"` while keeping the other engine's live
   * state until `reset()`. Replays any unapplied declarations/`:handle`/`:provide`,
   * restores plain-data `let!` bindings as Flick literals without re-running
   * effects, and reports non-data `let!` bindings as lost by name (`#1016`).
   */
  async switchBackend(target: ReplBackend): Promise<SwitchBackendReport> {
    await this.ensureVm();
    if (target === "js") await this.ensureJs();
    this.currentBackend = target;
    if (target !== "vm") this.pausedAt = null;
    const switched = await this.vmClient.request<
      | {
          readonly debugging?: boolean;
          readonly offeredPackages?: ReadonlyArray<string>;
          readonly packages?: ReadonlyArray<string>;
        }
      | undefined
    >({
      action: "switch_backend",
      backend: target,
    });
    if (Array.isArray(switched?.offeredPackages)) this.offered = switched.offeredPackages;
    if (Array.isArray(switched?.packages)) this.selectedPackages = switched.packages;
    const report = await this.syncEntriesToTarget(target);
    return {
      ...report,
      inactiveBreakpoints: target !== "vm" && switched?.debugging === true,
      offeredPackages: this.offered,
      packages: this.selectedPackages,
    };
  }

  private async syncEntriesToTarget(target: ReplBackend): Promise<SwitchBackendReport> {
    const applied = target === "vm" ? this.vmAppliedIds : this.jsAppliedIds;
    const restoredLetBang: Array<string> = [];
    const lostLetBang: Array<string> = [];
    let replayedDeclarations = 0;

    for (const entry of this.history) {
      if (applied.has(entry.id)) continue;
      if (entry.kind === "declaration") {
        await this.replaySourceOnTarget(target, "phrase", entry.source);
        applied.add(entry.id);
        replayedDeclarations++;
      } else if (entry.kind === "handle" || entry.kind === "provide") {
        await this.replaySourceOnTarget(target, entry.kind, entry.source);
        applied.add(entry.id);
        replayedDeclarations++;
      } else {
        for (const binder of entry.binders) {
          const literal = wireValueToFlickLiteral(binder.wireValue);
          if (literal === undefined) {
            lostLetBang.push(binder.name);
          } else {
            await this.replaySourceOnTarget(target, "phrase", `let ${binder.name} = ${literal}`);
            restoredLetBang.push(binder.name);
          }
        }
        applied.add(entry.id);
      }
    }

    return {
      backend: target,
      replayedDeclarations,
      restoredLetBang,
      lostLetBang,
    };
  }

  private async replaySourceOnTarget(
    target: ReplBackend,
    kind: "phrase" | "handle" | "provide",
    source: string,
  ): Promise<void> {
    if (target === "vm") {
      if (kind === "handle") {
        await this.vmClient.request<SubmitResult>({ action: "submit_handle", expr: source, evaluate: true });
      } else if (kind === "provide") {
        await this.vmClient.request<SubmitResult>({ action: "submit_provide", expr: source, evaluate: true });
      } else {
        await this.vmClient.request<SubmitResult>({ action: "submit", input: source, evaluate: true });
      }
      return;
    }
    const compiledRes = await this.vmClient.request<SubmitResult>({
      action: "compile_only",
      input: source,
      kind,
    });
    if (compiledRes.compiled !== undefined) {
      const resolved = await this.resolveCompiledForJs(compiledRes.compiled);
      if (!resolved.ok) {
        const msg = resolved.fault.kind === "fault" ? resolved.fault.message : "JS emit failed";
        throw new Error(msg);
      }
      const outcome = await this.jsClient.request<ReplEvalOutcome>({
        action: "eval_chunk",
        compiled: resolved.compiled,
      });
      if (
        outcome.kind === "declaration" ||
        outcome.kind === "let_bang" ||
        outcome.kind === "value"
      ) {
        await this.confirmJsBuiltins(resolved.compiled.js.builtins);
      } else {
        await this.vmClient.request({ action: "drop_last" });
      }
    }
  }

  /** Saves a named `.fvm` VM image into IndexedDB (`:image save <name>`). */
  async saveNamedImage(name: string, locale: "en" | "ru" = "en"): Promise<ImageOperationResult> {
    await this.ensureVm();
    if (this.currentBackend !== "vm") {
      return {
        ok: false,
        message: locale === "ru"
          ? "Сохранение образов ВМ доступно только на движке ВМ (переключитесь через `:backend vm`)."
          : "Saving VM images requires the VM backend (switch with `:backend vm`).",
        backend: this.currentBackend,
        storageAvailable: this.isStorageAvailable,
      };
    }

    const snap = await this.vmClient.request<SaveReplImageResult>({ action: "save_image" });
    const stored = await this.storage.saveImage({
      name,
      bytes: snap.bytes,
      compilerVersion: snap.compilerVersion,
      compilerHash: snap.compilerHash,
      memoryIrHash: snap.memoryIrHash,
      moduleCount: snap.moduleCount,
      byteLength: snap.bytes.byteLength,
      savedAt: Date.now(),
    });
    if (!stored.ok) {
      this.isStorageAvailable = false;
      return {
        ok: false,
        message: storageUnavailableText(locale),
        backend: this.currentBackend,
        storageAvailable: false,
      };
    }
    this.isStorageAvailable = true;
    const sizeText = formatByteSize(snap.bytes.byteLength);
    const buildLabel = formatBuildDescriptor(snap.compilerVersion, snap.compilerHash);
    let msg = locale === "ru"
      ? `Образ «${name}» сохранён (${sizeText}, модулей: ${snap.moduleCount}, Flick ${buildLabel}).`
      : `Saved image "${name}" (${sizeText}, ${snap.moduleCount} module(s), Flick ${buildLabel}).`;
    if (snap.skippedHostResources.length > 0) {
      const skipped = snap.skippedHostResources.join(", ");
      msg += locale === "ru"
        ? ` Пропущены ресурсы хоста (будут помечены потерянными): ${skipped}.`
        : ` Skipped host resources (will load as lost): ${skipped}.`;
    }
    return { ok: true, message: msg, backend: "vm", storageAvailable: true };
  }

  /**
   * Loads a named `.fvm` VM image from IndexedDB (`:image load <name>`).
   * Refuses images whose compiler/IR hash or version differs from the loaded
   * compiler, naming both builds while keeping the stored image intact.
   */
  async loadNamedImage(name: string, locale: "en" | "ru" = "en"): Promise<ImageOperationResult> {
    const buildInfo = await this.getBuildInfo();
    const fetched = await this.storage.loadImage(name);
    if (!fetched.ok) {
      this.isStorageAvailable = false;
      return {
        ok: false,
        message: storageUnavailableText(locale),
        backend: this.currentBackend,
        storageAvailable: false,
      };
    }
    this.isStorageAvailable = true;
    const record = fetched.value;
    if (record === null) {
      return {
        ok: false,
        message: locale === "ru"
          ? `Образ «${name}» не найден (выполните \`:image list\` для списка сохранённых образов).`
          : `No saved image named "${name}" (run \`:image list\` to see saved images).`,
        backend: this.currentBackend,
        storageAvailable: true,
      };
    }

    const compat = checkImageCompatibility(record, buildInfo);
    if (!compat.compatible) {
      return {
        ok: false,
        message: formatImageMismatchMessage(locale, name, compat.savedBuild, compat.currentBuild),
        backend: this.currentBackend,
        storageAvailable: true,
      };
    }

    let loaded: LoadReplImageResult;
    try {
      loaded = await this.vmClient.request<LoadReplImageResult>({
        action: "load_image",
        bytes: record.bytes,
      });
    } catch (err) {
      const detail = err instanceof Error ? err.message : String(err);
      return {
        ok: false,
        message: locale === "ru"
          ? `Не удалось загрузить образ «${name}»: ${detail}`
          : `Failed to load image "${name}": ${detail}`,
        backend: this.currentBackend,
        storageAvailable: true,
      };
    }

    if (this.jsInitialized && this.jsClient.alive) {
      await this.jsClient.request({ action: "reset" });
    }
    this.currentBackend = "vm";
    await this.vmClient.request({ action: "switch_backend", backend: "vm" });
    this.adoptRestoredPhrases(loaded.phrases);

    const lostSuffix = loaded.lostBindings.length > 0
      ? locale === "ru"
        ? `; потеряны: ${loaded.lostBindings.map((l) => `${l.name} (:rerun ${l.phraseId})`).join(", ")}`
        : `; lost: ${loaded.lostBindings.map((l) => `${l.name} (:rerun ${l.phraseId})`).join(", ")}`
      : "";
    const dropped = loaded.droppedBreakpoints ?? 0;
    const droppedSuffix = dropped > 0
      ? locale === "ru"
        ? `; удалены точки останова: ${dropped}`
        : `; dropped ${dropped} breakpoint(s)`
      : "";
    const message = locale === "ru"
      ? `Загружен образ «${name}» (модулей: ${loaded.loadedModules.length}, значений: ${loaded.restoredValues})${lostSuffix}${droppedSuffix}.`
      : `Loaded image "${name}" (${loaded.loadedModules.length} module(s), ${loaded.restoredValues} restored value(s))${lostSuffix}${droppedSuffix}.`;

    return { ok: true, message, backend: "vm", storageAvailable: true };
  }

  /** Lists all named VM images stored in IndexedDB (`:image list`). */
  async listNamedImages(
    locale: "en" | "ru" = "en",
  ): Promise<{ readonly ok: boolean; readonly text: string; readonly storageAvailable: boolean }> {
    const buildInfo = await this.getBuildInfo();
    const listed = await this.storage.listImages();
    if (!listed.ok) {
      this.isStorageAvailable = false;
      return {
        ok: false,
        text: storageUnavailableText(locale),
        storageAvailable: false,
      };
    }
    this.isStorageAvailable = true;
    if (listed.value.length === 0) {
      return {
        ok: true,
        text: locale === "ru" ? "(нет сохранённых образов)" : "(no saved images)",
        storageAvailable: true,
      };
    }
    const lines = listed.value.map((img) => {
      const compat = checkImageCompatibility(img, buildInfo);
      const sizeText = formatByteSize(img.byteLength);
      const savedDesc = formatBuildDescriptor(img.compilerVersion, img.compilerHash);
      const status = compat.compatible
        ? locale === "ru"
          ? "совместим"
          : "compatible"
        : locale === "ru"
          ? `несовместим с Flick ${compat.currentBuild}`
          : `incompatible with Flick ${compat.currentBuild}`;
      return `${img.name}  ·  ${sizeText}  ·  Flick ${savedDesc}  ·  ${status}`;
    });
    return { ok: true, text: lines.join("\n"), storageAvailable: true };
  }

  /** Persists the current session (VM `.fvm` image when on VM + phrase/cell log) to IndexedDB. */
  async saveAutosaveSession(
    cells: ReadonlyArray<StoredAutosaveCell>,
    history: ReadonlyArray<string>,
    pane: SourcePaneText,
  ): Promise<boolean> {
    const buildInfo = await this.getBuildInfo();
    let imageBytes: Uint8Array | null = null;
    if (this.currentBackend === "vm" && this.autosavePhrases.length > 0) {
      try {
        const snap = await this.vmClient.request<SaveReplImageResult>({ action: "save_image" });
        imageBytes = snap.bytes;
      } catch {
        // If snapshot fails unexpectedly, phrase-level fallback metadata still saves.
        imageBytes = null;
      }
    }
    const res = await this.storage.saveAutosave({
      id: AUTOSAVE_KEY,
      backend: this.currentBackend,
      imageBytes,
      compilerVersion: buildInfo.compilerVersion,
      compilerHash: buildInfo.compilerHash,
      memoryIrHash: buildInfo.memoryIrHash,
      phrases: [...this.autosavePhrases],
      cells,
      history,
      savedAt: Date.now(),
      packages: this.selectedPackages,
      source: pane.source,
      watches: pane.watches,
    });
    this.isStorageAvailable = res.ok;
    return res.ok;
  }

  /** Clears the autosaved last session from IndexedDB (`:reset`). */
  async clearAutosavedSession(): Promise<boolean> {
    const res = await this.storage.clearAutosave();
    this.isStorageAvailable = res.ok;
    return res.ok;
  }

  /**
   * Restores the autosaved last session on page reload:
   * - Loads the `.fvm` VM image directly when on `"vm"` with matching compiler/IR hashes.
   * - Otherwise (compiler hash changed or `:backend js` session), replays declarations
   *   and marks `let!` bindings lost without re-running effects (`#1016` policy).
   */
  async restoreAutosavedSession(locale: "en" | "ru" = "en"): Promise<AutosaveRestoreOutcome> {
    const buildInfo = await this.getBuildInfo();
    const fetched = await this.storage.loadAutosave();
    if (!fetched.ok) {
      this.isStorageAvailable = false;
      return { kind: "unavailable" };
    }
    this.isStorageAvailable = true;
    const saved = fetched.value;
    const pane = { source: saved?.source ?? "", watches: saved?.watches ?? [] };
    if (
      saved === null ||
      (saved.phrases.length === 0 && saved.cells.length === 0 && pane.source === "" && pane.watches.length === 0)
    ) {
      return { kind: "empty", storageAvailable: true };
    }
    // the phrases saw these packages, so the session sees them before they come back
    const packages = saved.packages;
    if (packages.join(",") !== this.selectedPackages.join(",")) await this.selectPackages(packages);

    if (saved.backend === "vm" && saved.imageBytes !== null) {
      const compat = checkImageCompatibility(
        {
          compilerVersion: saved.compilerVersion,
          compilerHash: saved.compilerHash,
          memoryIrHash: saved.memoryIrHash,
          bytes: saved.imageBytes,
        },
        buildInfo,
      );
      if (compat.compatible) {
        try {
          const loaded = await this.vmClient.request<LoadReplImageResult>({
            action: "load_image",
            bytes: saved.imageBytes,
          });
          this.currentBackend = "vm";
          await this.vmClient.request({ action: "switch_backend", backend: "vm" });
          this.adoptRestoredPhrases(loaded.phrases);
          return {
            kind: "restored_image",
            backend: "vm",
            cells: saved.cells,
            history: saved.history,
            lostBindings: loaded.lostBindings.map((l) => l.name),
            storageAvailable: true,
            pane,
          };
        } catch {
          // Fall through to #1016 declaration replay + lost let! marking.
        }
      }
    }

    // #1016 fallback: replay declarations and mark let! values lost.
    return { ...(await this.replayFallbackSession(saved, buildInfo, locale)), pane };
  }

  private async replayFallbackSession(
    saved: {
      readonly backend: ReplBackend;
      readonly compilerVersion: string;
      readonly compilerHash: string;
      readonly phrases: ReadonlyArray<StoredAutosavePhrase>;
      readonly cells: ReadonlyArray<StoredAutosaveCell>;
      readonly history: ReadonlyArray<string>;
    },
    buildInfo: CompilerBuildInfo,
    locale: "en" | "ru",
  ): Promise<Omit<Extract<AutosaveRestoreOutcome, { kind: "restored_fallback" }>, "pane">> {
    const target = saved.backend;
    this.currentBackend = target;
    if (target === "js") await this.ensureJs();
    await this.vmClient.request({ action: "switch_backend", backend: target });

    this.history = [];
    this.autosavePhrases = [];
    this.historySeq = 0;
    this.vmAppliedIds.clear();
    this.jsAppliedIds.clear();

    const hashChanged =
      saved.backend === "vm" &&
      (saved.compilerHash !== buildInfo.compilerHash ||
        saved.compilerVersion !== buildInfo.compilerVersion);
    const reason = hashChanged
      ? locale === "ru"
        ? "сменилась сборка компилятора"
        : "compiler build changed"
      : locale === "ru"
        ? "сессия движка JS"
        : "JS backend session";

    const lostBindings: Array<string> = [];

    for (const phrase of saved.phrases) {
      if (phrase.kind === "declaration") {
        await this.replayDeclarationFallback(target, phrase.id, phrase.source);
      } else if (phrase.kind === "handle" || phrase.kind === "provide") {
        await this.submitCommand(phrase.kind, phrase.source);
      } else if (phrase.kind === "let_bang") {
        const lostRes = await this.vmClient.request<EnterLostLetBangResult>({
          action: "enter_lost_let_bang",
          phraseId: phrase.id,
          source: phrase.source,
          binders: phrase.binders,
          reason,
        });
        const binders = lostRes.binders ?? phrase.binders ?? [];
        for (const name of binders) {
          if (!lostBindings.includes(name)) lostBindings.push(name);
        }
        this.autosavePhrases.push({
          id: phrase.id,
          kind: "let_bang",
          source: phrase.source,
          binders,
        });
      }
    }

    return {
      kind: "restored_fallback",
      backend: target,
      cells: saved.cells,
      history: saved.history,
      lostBindings,
      hashChanged,
      savedBuild: formatBuildDescriptor(saved.compilerVersion, saved.compilerHash),
      currentBuild: formatBuildDescriptor(buildInfo.compilerVersion, buildInfo.compilerHash),
      storageAvailable: true,
    };
  }

  /** Replays a committed declaration; why it did not come back, or `null` when it did. */
  private async replayDeclarationFallback(
    target: ReplBackend,
    phraseId: number,
    source: string,
  ): Promise<string | null> {
    if (target === "vm") {
      const res = await this.vmClient.request<SubmitResult>({
        action: "replay_declaration",
        phraseId,
        input: source,
        evaluate: true,
      });
      if (res.taintedLost !== true && res.compiled !== undefined) {
        this.recordHistory("declaration", source, "vm", phraseId);
        return null;
      }
      this.autosavePhrases.push({ id: phraseId, kind: "declaration", source });
      return replayFailure(res) ?? "it did not replay";
    }

    const compiledRes = await this.vmClient.request<SubmitResult>({
      action: "replay_declaration",
      phraseId,
      input: source,
      evaluate: false,
    });
    if (compiledRes.taintedLost !== true && compiledRes.compiled !== undefined) {
      const resolved = await this.resolveCompiledForJs(compiledRes.compiled);
      if (resolved.ok) {
        const jsOutcome = await this.jsClient.request<ReplEvalOutcome>({
          action: "eval_chunk",
          compiled: resolved.compiled,
        });
        if (jsOutcome.kind === "declaration") {
          await this.confirmJsBuiltins(resolved.compiled.js.builtins);
          this.recordHistory("declaration", source, "js", phraseId);
          return null;
        }
      }
      await this.vmClient.request({ action: "drop_last" });
    }
    this.autosavePhrases.push({ id: phraseId, kind: "declaration", source });
    return replayFailure(compiledRes) ?? "the JS backend did not take it";
  }

  async phraseSource(phraseId: number): Promise<string | null> {
    await this.ensureVm();
    const fromLog = this.autosavePhrases.find((p) => p.id === phraseId);
    if (fromLog !== undefined) return fromLog.source;
    const res = await this.vmClient.request<{ readonly source: string | null }>({
      action: "phrase_source",
      phraseId,
    });
    return res.source;
  }

  /**
   * Interrupts the active evaluation.
   * - On VM: sets the shared interrupt flag and sends an interrupt signal. If
   *   the worker does not stop within `interruptGraceMs`, terminates it, spawns
   *   a fresh VM worker, and replays declarations + plain-data `let!`.
   * - On JS: terminates the worker after the grace period (or immediately when
   *   blocked synchronously), spawns a fresh JS worker, and replays declarations
   *   + plain-data `let!`.
   */
  async interrupt(): Promise<{ readonly restarted: boolean; readonly lostLetBang: ReadonlyArray<string> }> {
    if (this.currentBackend === "vm") {
      if (this.vmRestart) return { restarted: true, lostLetBang: (await this.vmRestart).lostLetBang };
      if (this.interruptView !== undefined) {
        Atomics.store(this.interruptView, 0, 1);
      }
      if (this.vmClient.alive) {
        void this.vmClient.request({ action: "interrupt" }).catch(() => {
          // Interrupt signal races worker termination during unresponsive loops.
        });
      }
      const settled = await this.waitForEval(this.interruptGraceMs);
      if (settled) {
        if (this.interruptView !== undefined) Atomics.store(this.interruptView, 0, 0);
        return { restarted: false, lostLetBang: [] };
      }
      this.vmRestart ??= this.restartStoppedVm().finally(() => { this.vmRestart = undefined; });
      const report = await this.vmRestart;
      return { restarted: true, lostLetBang: report.lostLetBang };
    }

    // JS worker: terminate and replay declarations + plain-data let!.
    this.jsClient.terminate();
    this.jsInitialized = false;
    this.jsAppliedIds.clear();
    await this.ensureJs();
    const report = await this.syncEntriesToTarget("js");
    return { restarted: true, lostLetBang: report.lostLetBang };
  }

  private async restartStoppedVm(): Promise<SwitchBackendReport> {
    this.vmClient.terminateWithError(stoppedByUser);
    this.vmInitialized = false;
    this.vmAppliedIds.clear();
    this.pausedAt = null;
    if (this.interruptView !== undefined) Atomics.store(this.interruptView, 0, 0);
    await this.ensureVm();
    return this.syncEntriesToTarget("vm");
  }

  /** Whether the evaluation that runs now ends in time; the next one can start before this looks again. */
  private waitForEval(timeoutMs: number): Promise<boolean> {
    const evaluation = this.activeEval;
    if (evaluation === 0) return Promise.resolve(true);
    return new Promise((resolve) => {
      const deadline = Date.now() + timeoutMs;
      const poll = (): void => {
        if (this.activeEval !== evaluation) {
          resolve(true);
          return;
        }
        if (Date.now() >= deadline) {
          resolve(false);
          return;
        }
        setTimeout(poll, 10);
      };
      setTimeout(poll, 10);
    });
  }

  /** Ensures the compiler + VM worker is initialized and ready. */
  async ready(): Promise<void> {
    await this.ensureVm();
  }

  async inspect(command: InspectCommand, arg: string, width = 80): Promise<InspectResult> {
    await this.ensureVm();
    return this.vmClient.request<InspectResult>({ action: "inspect", command, arg, width });
  }

  async viewIr(expr: string, opt = false, all = false): Promise<InspectResult> {
    await this.ensureVm();
    return this.vmClient.request<InspectResult>({ action: "view_ir", expr, opt, all });
  }

  async bytecode(expr: string, release = false): Promise<BytecodeResult> {
    await this.ensureVm();
    return this.vmClient.request<BytecodeResult>({ action: "bytecode", expr, release });
  }

  async measureAlloc(
    expr: string,
    checkLeaks = false,
    width = 80,
    limits?: PrintLimits,
  ): Promise<MeasureResult> {
    await this.ensureVm();
    if (this.currentBackend !== "vm") {
      return {
        ok: false,
        outcome: {
          kind: "fault",
          message: "`:alloc` is only supported on the `vm` backend (switch with `:backend vm`)",
          stdout: "",
          stderr: "",
        },
      };
    }
    this.activeEval = ++this.lastEval;
    try {
      return await this.vmClient.request<MeasureResult>({
        action: "measure_alloc",
        expr,
        checkLeaks,
        width,
        limits,
      });
    } finally {
      this.activeEval = 0;
    }
  }

  /** Saves the source pane's module; a save that checks is the next accepted revision. */
  async saveSource(text: string): Promise<SaveSourceResult> {
    await this.ensureVm();
    return this.vmClient.request<SaveSourceResult>({ action: "save_source", text });
  }

  /**
   * Saves the source pane's module with a full reload, as the terminal's
   * `:reload!` does: the session starts again at the next revision, its
   * declarations, imports, handlers and layers replay against the new
   * module, and every `let!` binding is lost. A save that does not check
   * changes nothing.
   */
  async reloadSource(text: string, locale: "en" | "ru" = "en"): Promise<ReloadSourceResult> {
    await this.ensureVm();
    const saved = await this.vmClient.request<SaveSourceResult>({ action: "reload_source", text });
    if (!saved.ok) return { ...saved, lostBindings: [], failedPhrases: [] };
    const phrases = this.autosavePhrases;
    const target = this.currentBackend;
    this.history = [];
    this.autosavePhrases = [];
    this.historySeq = 0;
    this.vmAppliedIds.clear();
    this.jsAppliedIds.clear();
    this.pausedAt = null;
    if (this.jsInitialized && this.jsClient.alive) await this.jsClient.request({ action: "reset" });
    const reason = locale === "ru" ? "полная перезагрузка исходника" : "a full reload of the source";
    const lostBindings: Array<string> = [];
    const failedPhrases: Array<UnreplayedPhrase> = [];
    for (const phrase of phrases) {
      let failure: string | null = null;
      if (phrase.kind === "expression") {
        this.autosavePhrases.push(phrase);
      } else if (phrase.kind === "let_bang") {
        const lost = await this.vmClient.request<EnterLostLetBangResult>({
          action: "enter_lost_let_bang",
          phraseId: phrase.id,
          source: phrase.source,
          binders: phrase.binders,
          reason,
        });
        const binders = lost.binders ?? phrase.binders ?? [];
        lostBindings.push(...binders.filter((name) => !lostBindings.includes(name)));
        this.autosavePhrases.push({ ...phrase, binders });
      } else if (phrase.kind === "declaration") {
        failure = await this.replayDeclarationFallback(target, phrase.id, phrase.source);
      } else {
        failure = replayFailure({ outcome: await this.submitCommand(phrase.kind, phrase.source) });
      }
      if (failure !== null) failedPhrases.push({ id: phrase.id, source: phrase.source, message: failure });
    }
    return { ...saved, lostBindings, failedPhrases };
  }

  /** Calculates `exprs` at the accepted revision, each in a fresh VM. */
  async runWatches(exprs: ReadonlyArray<string>, width = 80): Promise<RunWatchesResult> {
    await this.ensureVm();
    return this.vmClient.request<RunWatchesResult>({ action: "run_watches", exprs, width });
  }

  async measureTime(
    expr: string,
    runs = 1,
    width = 80,
    limits?: PrintLimits,
  ): Promise<MeasureResult> {
    await this.ensureVm();
    const count = Math.max(1, Math.floor(runs));
    this.activeEval = ++this.lastEval;
    try {
      if (this.currentBackend === "vm") {
        return await this.vmClient.request<MeasureResult>({
          action: "measure_time",
          expr,
          runs: count,
          width,
          limits,
        });
      }
      await this.ensureJs();
      const raw = await this.vmClient.request<
        | CompiledMeasurePayload
        | {
            readonly ok: false;
            readonly diagnostics?: ReadonlyArray<unknown>;
            readonly fix?: unknown;
            readonly message?: string;
          }
      >({ action: "compile_measure", expr, engine: "js" });
      if (!raw.ok) {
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
      }
      const resolvedChunk = raw.js !== null
        ? { ok: true as const, chunk: raw.js }
        : raw.js_request != null
          ? await this.emitPhraseViaBackend(raw.js_request)
          : {
              ok: false as const,
              fault: {
                kind: "fault" as const,
                message: "missing compiled JS chunk and js_request for :time",
                stdout: "",
                stderr: "",
              },
            };
      if (!resolvedChunk.ok) {
        return { ok: false, outcome: resolvedChunk.fault };
      }
      const compiled: CompiledPhrasePayload = {
        kind: "expression",
        index: 0,
        module: raw.phrase.module,
        source: expr,
        is_task: raw.phrase.is_task,
        display_type: raw.phrase.display_type,
        err_type: raw.phrase.err_type,
        show_fn: null,
        type_descriptor: raw.phrase.type_descriptor,
        let_bang_binders: [],
        let_bang_binder_types: [],
        js: resolvedChunk.chunk,
      };

      const wallSecs: Array<number> = [];
      let firstStdout = "";
      let firstStderr = "";
      let firstFormatted = "";
      for (let i = 0; i < count; i++) {
        const started = performance.now();
        const jsOutcome = await this.jsClient.request<ReplEvalOutcome>({
          action: "eval_chunk",
          compiled,
          limits,
          ephemeral: true,
        });
        const elapsedSecs = Math.max(0, (performance.now() - started) / 1000);
        if (jsOutcome.kind !== "value") {
          return { ok: false, outcome: jsOutcome };
        }
        if (i === 0) {
          firstStdout = jsOutcome.stdout;
          firstStderr = jsOutcome.stderr;
          firstFormatted = await this.vmClient.request<string>({
            action: "format_value",
            wireValue: jsOutcome.wireValue,
            displayType: raw.phrase.display_type,
            width,
          });
        }
        wallSecs.push(elapsedSecs);
      }
      const summary = formatTimeSummary("js", wallSecs);
      return {
        ok: true,
        formatted: formatMeasuredOutput(firstFormatted, summary),
        typeLinks: shiftTypeLinksForValue(
          firstFormatted,
          raw.phrase.display_type,
          raw.phrase.type_links,
        ),
        stdout: firstStdout,
        stderr: firstStderr,
      };
    } finally {
      this.activeEval = 0;
    }
  }

  async classify(input: string): Promise<ClassifyResult> {
    await this.ensureVm();
    return this.vmClient.request<ClassifyResult>({ action: "classify", input });
  }

  async complete(input: string, at: number, dotted: boolean): Promise<unknown> {
    await this.ensureVm();
    return this.vmClient.request({ action: "complete", input, at, dotted });
  }

  async hover(input: string, at: number): Promise<unknown> {
    await this.ensureVm();
    return this.vmClient.request({ action: "hover", input, at });
  }

  async signatureHelp(input: string, at: number): Promise<unknown> {
    await this.ensureVm();
    return this.vmClient.request({ action: "signature_help", input, at });
  }

  async semanticTokens(input: string): Promise<unknown> {
    await this.ensureVm();
    return this.vmClient.request({ action: "semantic_tokens", input });
  }

  async previewFix(): Promise<unknown> {
    await this.ensureVm();
    return this.vmClient.request({ action: "preview_fix" });
  }

  async setFetchEnabled(enabled: boolean): Promise<boolean> {
    await this.ensureVm();
    const res = await this.vmClient.request<{ readonly fetchEnabled: boolean }>({
      action: "set_fetch_enabled",
      enabled,
    });
    return res.fetchEnabled;
  }

  async saveImage(): Promise<Uint8Array> {
    await this.ensureVm();
    const snap = await this.vmClient.request<SaveReplImageResult | Uint8Array>({
      action: "save_image",
    });
    return snap instanceof Uint8Array ? snap : snap.bytes;
  }

  async loadImage(bytes: Uint8Array): Promise<unknown> {
    await this.ensureVm();
    return this.vmClient.request({ action: "load_image", bytes });
  }

  /** Resets both VM and JS engines and discards all session history. */
  async reset(config?: ReplSandboxConfig): Promise<void> {
    if (config !== undefined) this.config = config;
    this.history = [];
    this.autosavePhrases = [];
    this.historySeq = 0;
    this.vmAppliedIds.clear();
    this.jsAppliedIds.clear();
    this.pausedAt = null;
    if (this.vmInitialized && this.vmClient.alive) {
      await this.vmClient.request({ action: "reset", config: this.config });
    }
    if (this.jsInitialized && this.jsClient.alive) {
      await this.jsClient.request({ action: "reset" });
    }
  }

  /** Terminates all background workers cleanly. */
  dispose(): void {
    this.vmClient.terminate();
    this.jsClient.terminate();
    this.terminateBackendWorker();
    this.vmInitialized = false;
    this.jsInitialized = false;
  }
}
