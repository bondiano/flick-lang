// Dedicated Web Worker (#1028) hosting one persistent `ReplSession` (#1027)
// and one persistent `ReplVmSession` (`flick-vm-wasm`) with `#992` browser
// sandbox defaults and cooperative interruptible stepping.

import initCompiler, {
  install_builtin_interfaces,
  ReplSession,
  compiler_version,
  format_repl_value,
  offered_packages,
} from "../playground/wasm/flick_wasm.js";
import initVm, {
  ReplVmSession,
  disassemble_bytecode,
  image_compiler_hash,
  image_memory_ir_hash,
} from "../playground/wasm/flick_vm_wasm.js";
import { loadCompiler } from "../playground/builtin-interfaces.ts";
import { PluginComponent } from "../playground/plugin-component.ts";
import { createBrowserVmHost } from "./browser-host.ts";
import type {
  BytecodeResult,
  CompiledSessionPayload,
  DisasmView,
  DocLink,
  EnterLostLetBangResult,
  InspectResult,
  LoadReplImageResult,
  MemoryName,
  PrintLimits,
  ReplBackend,
  ReplSandboxConfig,
  RestoredLostBindingInfo,
  RestoredPhraseInfo,
  SaveReplImageResult,
  SubmitResult,
  VmInitResult,
  VmWorkerEvent,
  VmWorkerRequest,
} from "./protocol.ts";
import {
  type PausedPhrase,
  type RawSubmit,
  type RawSubmitOk,
  type VmOutcomeJson,
  type VmStepJson,
  buildCompiledPayload,
  mapVmOutcome,
} from "./vm.worker.codec.ts";
import {
  debuggerFault,
  debuggerOutcome,
  evalInFrame,
  handleCommand,
  handleReplayDeclaration,
} from "./vm.worker.commands.ts";
import { handleMeasureAlloc, handleMeasureTime } from "./vm.worker.measure.ts";
import { handleReloadSource, handleRunWatches, handleSaveSource } from "./vm.worker.watches.ts";

const STEP_FUEL_SLICE = 50_000;
const DEFAULT_REPL_VM_CAPABILITIES = ["clock", "random", "env"] as const;

interface BundledPluginAssets {
  readonly sourcesJson: string;
  readonly plugin: PluginComponent;
}

const uiSourcesUrl = new URL("../playground/wasm/ui-sources.json", import.meta.url);
const uiManifestUrl = new URL("../playground/wasm/ui-manifest.json", import.meta.url);
const uiPluginUrl = new URL("../playground/wasm/ui-plugin.wasm", import.meta.url);
let uiAssetsPromise: Promise<BundledPluginAssets> | undefined;
let uiRegisteredOn: ReplSession | undefined;

const loadUiAssets = async (): Promise<BundledPluginAssets> => {
  const [sourcesRes, manifestRes, wasmRes] = await Promise.all([
    fetch(uiSourcesUrl),
    fetch(uiManifestUrl),
    fetch(uiPluginUrl),
  ]);
  if (!sourcesRes.ok) throw new Error(`Failed to fetch ui package sources (HTTP ${sourcesRes.status})`);
  if (!manifestRes.ok) throw new Error(`Failed to fetch ui plugin manifest (HTTP ${manifestRes.status})`);
  if (!wasmRes.ok) throw new Error(`Failed to fetch ui plugin component (HTTP ${wasmRes.status})`);
  const sourcesJson = await sourcesRes.text();
  const manifest = (await manifestRes.json()) as { readonly package: string; readonly sha256: string };
  const wasmBytes = new Uint8Array(await wasmRes.arrayBuffer());
  const plugin = await PluginComponent.load(manifest.package || "ui", wasmBytes, manifest.sha256);
  return { sourcesJson, plugin };
};

const ensureUiRegistered = async (current: ReplSession): Promise<void> => {
  if (uiRegisteredOn === current) return;
  const assets = await (uiAssetsPromise ??= loadUiAssets().catch((error) => {
    uiAssetsPromise = undefined;
    throw error;
  }));
  current.register_package("ui", assets.sourcesJson);
  current.register_plugin("ui", assets.plugin);
  uiRegisteredOn = current;
};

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
  "save_source",
]);

let wasmLoaded = false;
let compiler: ReplSession | undefined;
let vm: ReplVmSession | undefined;
/** The session's sandbox limits, which watch calculations get too. */
let sessionConfig: ReplSandboxConfig | undefined;
let interruptView: Int32Array | undefined;
let interruptRequested = false;
let paused: PausedPhrase | undefined;

const post = (event: VmWorkerEvent): void => {
  postMessage(event);
};

const yieldTurn = (): Promise<void> => new Promise((resolve) => setTimeout(resolve, 0));

/**
 * Lowers the built-in modules every phrase reaches, one between two messages:
 * the worker is ready before that, and a phrase that comes first lowers the rest.
 */
const prepareBuiltins = async (): Promise<void> => {
  let step = 0;
  do {
    await yieldTurn();
  } while (ReplSession.prepare(step++));
};

const isInterruptFlagSet = (): boolean => {
  if (interruptRequested) return true;
  return interruptView !== undefined && Atomics.load(interruptView, 0) !== 0;
};

const clearInterruptFlag = (): void => {
  interruptRequested = false;
  if (interruptView !== undefined) Atomics.store(interruptView, 0, 0);
};

let activeBackend: ReplBackend = "vm";

const buildVmConfigJson = (config?: ReplSandboxConfig): string =>
  JSON.stringify({ capabilities: [...DEFAULT_REPL_VM_CAPABILITIES], ...config });

const ensureInit = async (
  config?: ReplSandboxConfig,
  interruptBuffer?: SharedArrayBuffer,
  packages?: ReadonlyArray<string>,
  backend?: ReplBackend,
): Promise<void> => {
  if (!wasmLoaded) {
    await Promise.all([loadCompiler(initCompiler, install_builtin_interfaces), initVm()]);
    wasmLoaded = true;
  }
  if (interruptBuffer !== undefined) {
    interruptView = new Int32Array(interruptBuffer);
  }
  if (config !== undefined) sessionConfig = config;
  if (backend !== undefined) activeBackend = backend;
  if (compiler === undefined) {
    compiler = new ReplSession();
    if (activeBackend !== "vm") {
      compiler.set_engine(activeBackend);
    }
    if (packages?.includes("ui")) {
      await ensureUiRegistered(compiler);
    }
    if (packages !== undefined) {
      compiler.select_packages([...packages]);
    }
    void prepareBuiltins();
  }
  if (vm === undefined) {
    vm = new ReplVmSession(buildVmConfigJson(config));
    vm.set_host_callbacks(
      createBrowserVmHost({
        onStdout: (text) => post({ stream: "stdout", text }),
        onStderr: (text) => post({ stream: "stderr", text }),
      }),
    );
  } else if (config !== undefined) {
    vm.set_config(buildVmConfigJson(config));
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

const STEP_YIELD_INTERVAL_MS = 8;

/** Steps the active phrase to its outcome or, with breakpoints set, a stop. */
const stepCooperativeVm = async (session: ReplVmSession): Promise<VmOutcomeJson> => {
  let lastYieldMs = performance.now();
  while (true) {
    if (isInterruptFlagSet()) {
      clearInterruptFlag();
      return JSON.parse(session.abandon()) as VmOutcomeJson;
    }
    const stepped = JSON.parse(session.step_phrase(STEP_FUEL_SLICE)) as VmStepJson;
    if (stepped.status === "yielded") {
      const now = performance.now();
      if (now - lastYieldMs >= STEP_YIELD_INTERVAL_MS) {
        await yieldTurn();
        lastYieldMs = performance.now();
      }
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
  engine: ReplBackend = evaluate ? "vm" : "js",
): Promise<SubmitResult> => {
  if (compiler === undefined || vm === undefined) {
    throw new Error("VM worker not initialized");
  }
  if (paused !== undefined) {
    return evalInFrame(compiler, vm, input, width, limits);
  }
  const raw = JSON.parse(compiler.submit_with_engine(input, engine)) as RawSubmit;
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
  const cbor = raw.vm?.memory_ir_cbor_b64;
  if (!raw.vm || !cbor) {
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
  compiled: CompiledSessionPayload,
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
  if (parsed === null) return debuggerFault(vm, `not a debugger command: ${input}`);
  if (!parsed.ok || parsed.input === undefined) {
    return debuggerFault(vm, parsed.message ?? "invalid debugger command");
  }
  const answer = JSON.parse(vm.debug_command(parsed.input)) as DebugAnswer;
  if (!answer.ok) return debuggerFault(vm, answer.message ?? "debugger command failed");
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

const dispatch = async (req: VmWorkerRequest): Promise<unknown> => {
  if (paused !== undefined && CHANGES_SESSION.has(req.action)) {
    throw new PhrasePaused("a phrase is paused: :continue or :abort it first");
  }
  switch (req.action) {
    case "init":
      await ensureInit(req.config, req.interruptBuffer, req.packages, req.backend);
      return {
        ready: true,
        compilerVersion: compiler_version(),
        compilerHash: image_compiler_hash(),
        memoryIrHash: image_memory_ir_hash(),
        offeredPackages: offered_packages(activeBackend),
      } satisfies VmInitResult;
    case "submit":
      await ensureInit();
      return handleSubmit(req.input, req.evaluate ?? true, req.width ?? 80, req.limits, "vm");
    case "debug":
      await ensureInit();
      return handleDebug(req.input, req.width ?? 80);
    case "submit_handle":
      await ensureInit();
      return handleCommand(compiler, vm, "handle", req.expr, req.evaluate ?? true, "vm");
    case "submit_provide":
      await ensureInit();
      return handleCommand(compiler, vm, "provide", req.expr, req.evaluate ?? true, "vm");
    case "compile_only": {
      await ensureInit();
      if (req.kind === "handle") return handleCommand(compiler, vm, "handle", req.input, false, "js");
      if (req.kind === "provide") return handleCommand(compiler, vm, "provide", req.input, false, "js");
      return handleSubmit(req.input, false, 80, undefined, "js");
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
      return JSON.parse(compiler.compile_measure_with_engine(req.expr, req.engine ?? "js")) as unknown;
    }
    case "measure_alloc": {
      await ensureInit();
      return handleMeasureAlloc(compiler, vm, req.expr, req.checkLeaks, req.width ?? 80, req.limits);
    }
    case "measure_time": {
      await ensureInit();
      return handleMeasureTime(compiler, vm, req.expr, req.runs, req.width ?? 80, req.limits);
    }
    case "save_source": {
      await ensureInit();
      if (compiler === undefined || vm === undefined) throw new Error("VM worker not initialized");
      return handleSaveSource(compiler, vm, req.text);
    }
    case "reload_source": {
      await ensureInit();
      if (compiler === undefined || vm === undefined) throw new Error("VM worker not initialized");
      const saved = handleReloadSource(compiler, vm, req.text);
      if (saved.ok) paused = undefined;
      return saved;
    }
    case "run_watches": {
      await ensureInit();
      if (compiler === undefined) throw new Error("compiler unavailable");
      const exprs = req.exprs;
      return handleRunWatches(compiler, sessionConfig, exprs, req.width ?? 80, req.limits, runCooperativeVm);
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
    case "select_packages": {
      // the session starts again: its phrases saw other packages
      await ensureInit();
      paused = undefined;
      if (req.backend !== undefined) {
        activeBackend = req.backend;
        compiler!.set_engine(activeBackend);
      }
      if (req.packages.includes("ui")) {
        await ensureUiRegistered(compiler!);
      }
      const selected = compiler!.select_packages([...req.packages]);
      vm!.reset();
      return {
        packages: selected,
        offeredPackages: offered_packages(activeBackend),
      };
    }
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
      return handleReplayDeclaration(compiler, vm, req.phraseId, req.input, req.evaluate);
    case "phrase_source":
      await ensureInit();
      return { source: compiler!.phrase_source(req.phraseId) ?? null };
    case "switch_backend": {
      // The VM's paused phrase ends: other engines cannot run it on.
      if (req.backend !== "vm" && paused !== undefined && vm !== undefined) {
        vm.abandon();
        compiler?.drop_last();
        paused = undefined;
      }
      activeBackend = req.backend;
      const packages = compiler?.set_engine(req.backend);
      return {
        backend: req.backend,
        debugging: vm?.debugging() ?? false,
        offeredPackages: offered_packages(req.backend),
        ...(packages !== undefined ? { packages } : {}),
      };
    }
    case "confirm_js_builtins": {
      await ensureInit();
      if (compiler !== undefined) {
        const withConfirm = compiler as ReplSession & {
          confirm_js_builtins?: (namesJson: string) => void;
        };
        withConfirm.confirm_js_builtins?.(JSON.stringify(req.modules));
      }
      return { confirmed: req.modules.length };
    }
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
