// Host-side Web REPL session controller (#1028 + #1029).
// Orchestrates the persistent VM worker (`vm.worker.ts`) and persistent JS
// worker (`js.worker.ts`):
// - Supports `:backend js` / `:backend vm` while preserving the inactive
//   engine's live state until `reset()`.
// - Replays accepted declarations, `:handle`, and `:provide` on engine switches
//   or crash/interrupt restarts; restores plain-data `let!` bindings as Flick
//   literals without re-running effects and reports non-data `let!` bindings
//   (closures, refs, tasks, opaques) as lost by name (`#1016` policy).
// - Handles Stop interruption: signals VM interrupt flag first; if the worker
//   does not reply within the grace period (or on JS worker), terminates it,
//   spawns a fresh worker, and replays declarations + plain-data `let!`.

import type {
  BytecodeResult,
  ClassifyResult,
  CompiledPhrasePayload,
  InspectResult,
  JsWorkerEvent,
  JsWorkerOperation,
  JsWorkerRequest,
  LetBangBinderValue,
  PrintLimits,
  ReplBackend,
  ReplEvalOutcome,
  ReplSandboxConfig,
  SubmitResult,
  SwitchBackendReport,
  VmWorkerEvent,
  VmWorkerOperation,
  VmWorkerRequest,
} from "./protocol.ts";
import { wireValueToFlickLiteral } from "./value.ts";
import { WorkerClient, type WorkerPort } from "./worker-client.ts";

export type { WorkerPort };

export interface ReplSessionHostOptions {
  readonly config?: ReplSandboxConfig | undefined;
  readonly interruptGraceMs?: number | undefined;
  readonly onStdout?: ((text: string) => void) | undefined;
  readonly onStderr?: ((text: string) => void) | undefined;
  readonly createVmWorker?: (() => WorkerPort<VmWorkerRequest, VmWorkerEvent>) | undefined;
  readonly createJsWorker?: (() => WorkerPort<JsWorkerRequest, JsWorkerEvent>) | undefined;
}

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

/** Stateful browser REPL controller managing VM (#1028) and JS (#1029) engines. */
export class ReplSessionHost {
  private readonly vmClient: WorkerClient<VmWorkerOperation, VmWorkerEvent>;
  private readonly jsClient: WorkerClient<JsWorkerOperation, JsWorkerEvent>;
  private readonly interruptGraceMs: number;
  private config: ReplSandboxConfig | undefined;
  private interruptBuffer: SharedArrayBuffer | undefined;
  private interruptView: Int32Array | undefined;
  private currentBackend: ReplBackend = "vm";
  private vmInitialized = false;
  private jsInitialized = false;
  private activeEval = false;

  private historySeq = 0;
  private history: Array<HistoryEntry> = [];
  private vmAppliedIds = new Set<number>();
  private jsAppliedIds = new Set<number>();

  constructor(options: ReplSessionHostOptions = {}) {
    this.config = options.config;
    this.interruptGraceMs = options.interruptGraceMs ?? 500;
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
    if (typeof SharedArrayBuffer === "function") {
      this.interruptBuffer = new SharedArrayBuffer(4);
      this.interruptView = new Int32Array(this.interruptBuffer);
    }
  }

  get backend(): ReplBackend {
    return this.currentBackend;
  }

  private async ensureVm(): Promise<void> {
    if (this.vmInitialized && this.vmClient.alive) return;
    await this.vmClient.request({
      action: "init",
      config: this.config,
      interruptBuffer: this.interruptBuffer,
    });
    this.vmInitialized = true;
  }

  private async ensureJs(): Promise<void> {
    if (this.jsInitialized && this.jsClient.alive) return;
    await this.jsClient.request({ action: "init" });
    this.jsInitialized = true;
  }

  private recordHistory(
    kind: "declaration" | "handle" | "provide" | "let_bang",
    source: string,
    engine: ReplBackend,
    binders?: ReadonlyArray<LetBangBinderValue>,
  ): void {
    const id = ++this.historySeq;
    const entry: HistoryEntry = kind === "let_bang"
      ? { id, kind: "let_bang", source, binders: binders ?? [] }
      : { id, kind, source };
    this.history.push(entry);
    if (engine === "vm") this.vmAppliedIds.add(id);
    else this.jsAppliedIds.add(id);
  }

  /** Submits a Flick phrase (or `:backend` / `:handle` / `:provide`) on the active engine. */
  async submit(input: string, width = 80, limits?: PrintLimits): Promise<ReplEvalOutcome> {
    const trimmed = input.trim();
    if (trimmed === ":backend js" || trimmed === ":backend vm") {
      const target: ReplBackend = trimmed === ":backend js" ? "js" : "vm";
      const report = await this.switchBackend(target);
      const parts = [`switched backend to ${report.backend}`];
      if (report.lostLetBang.length > 0) {
        parts.push(`lost non-data bindings: ${report.lostLetBang.join(", ")}`);
      }
      return { kind: "declaration", label: parts.join("; "), stdout: "", stderr: "" };
    }
    if (trimmed.startsWith(":handle ")) {
      return this.submitCommand("handle", trimmed.slice(":handle ".length));
    }
    if (trimmed.startsWith(":provide ")) {
      return this.submitCommand("provide", trimmed.slice(":provide ".length));
    }

    await this.ensureVm();
    this.activeEval = true;
    try {
      if (this.currentBackend === "vm") {
        const res = await this.vmClient.request<SubmitResult>({
          action: "submit",
          input,
          evaluate: true,
          width,
          limits,
        });
        if (res.compiled !== undefined) {
          if (res.outcome.kind === "declaration") {
            this.recordHistory("declaration", input, "vm");
          } else if (res.outcome.kind === "let_bang") {
            this.recordHistory("let_bang", input, "vm", res.outcome.binders);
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
      const jsOutcome = await this.evalOnJs(compiledRes.compiled, width, limits);
      if (
        jsOutcome.kind === "typed_error" ||
        jsOutcome.kind === "unhandled_effect" ||
        jsOutcome.kind === "interrupted" ||
        jsOutcome.kind === "fault"
      ) {
        await this.vmClient.request({ action: "drop_last" });
      } else if (jsOutcome.kind === "declaration") {
        this.recordHistory("declaration", input, "js");
      } else if (jsOutcome.kind === "let_bang") {
        this.recordHistory("let_bang", input, "js", jsOutcome.binders);
      }
      return jsOutcome;
    } finally {
      this.activeEval = false;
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
        this.recordHistory(kind, expr, "vm");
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
    const jsOutcome = await this.evalOnJs(compiledRes.compiled, 80);
    if (jsOutcome.kind === "declaration") {
      this.recordHistory(kind, expr, "js");
    } else {
      await this.vmClient.request({ action: "drop_last" });
    }
    return jsOutcome;
  }

  private async evalOnJs(
    compiled: CompiledPhrasePayload,
    width: number,
    limits?: PrintLimits,
  ): Promise<ReplEvalOutcome> {
    const outcome = await this.jsClient.request<ReplEvalOutcome>({
      action: "eval_chunk",
      compiled,
      limits,
    });
    if (outcome.kind === "value") {
      const formatted = await this.vmClient.request<string>({
        action: "format_value",
        wireValue: outcome.wireValue,
        displayType: outcome.displayType,
        width,
      });
      return { ...outcome, formatted };
    }
    return outcome;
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
    await this.vmClient.request({ action: "switch_backend", backend: target });
    return this.syncEntriesToTarget(target);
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
      await this.jsClient.request<ReplEvalOutcome>({
        action: "eval_chunk",
        compiled: compiledRes.compiled,
      });
    }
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
      if (this.interruptView !== undefined) {
        Atomics.store(this.interruptView, 0, 1);
      }
      if (this.vmClient.alive) {
        void this.vmClient.request({ action: "interrupt" }).catch(() => {});
      }
      const settled = await this.waitForIdle(this.interruptGraceMs);
      if (settled) {
        if (this.interruptView !== undefined) Atomics.store(this.interruptView, 0, 0);
        return { restarted: false, lostLetBang: [] };
      }
      this.vmClient.terminate();
      this.vmInitialized = false;
      this.vmAppliedIds.clear();
      if (this.interruptView !== undefined) Atomics.store(this.interruptView, 0, 0);
      await this.ensureVm();
      const report = await this.syncEntriesToTarget("vm");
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

  private waitForIdle(timeoutMs: number): Promise<boolean> {
    if (!this.activeEval) return Promise.resolve(true);
    return new Promise((resolve) => {
      const deadline = Date.now() + timeoutMs;
      const poll = (): void => {
        if (!this.activeEval) {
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

  async inspect(command: "type" | "kind" | "info" | "browse" | "doc", arg: string, width = 80): Promise<InspectResult> {
    await this.ensureVm();
    return this.vmClient.request<InspectResult>({ action: "inspect", command, arg, width });
  }

  async bytecode(expr: string, release = false): Promise<BytecodeResult> {
    await this.ensureVm();
    return this.vmClient.request<BytecodeResult>({ action: "bytecode", expr, release });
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
    return this.vmClient.request<Uint8Array>({ action: "save_image" });
  }

  async loadImage(bytes: Uint8Array): Promise<unknown> {
    await this.ensureVm();
    return this.vmClient.request({ action: "load_image", bytes });
  }

  /** Resets both VM and JS engines and discards all session history. */
  async reset(config?: ReplSandboxConfig): Promise<void> {
    if (config !== undefined) this.config = config;
    this.history = [];
    this.historySeq = 0;
    this.vmAppliedIds.clear();
    this.jsAppliedIds.clear();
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
    this.vmInitialized = false;
    this.jsInitialized = false;
  }
}
