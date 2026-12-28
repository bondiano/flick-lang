import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";

import {
  BackendComponent,
  base64ToBytes,
  type BackendPin,
} from "../src/playground/backend-component.ts";
import type { BackendWorkerReply, BackendWorkerRequest } from "../src/playground/backend.worker.ts";
import { openReplSession, replPageUrl } from "../src/playground/drafts.ts";
import type { Namespace } from "../src/playground/loader.ts";
import { PluginComponent } from "../src/playground/plugin-component.ts";
import { createBrowserVmHost } from "../src/repl/browser-host.ts";
import { createJsReplRuntime } from "../src/repl/js-runtime.ts";
import type {
  CompiledJsRequest,
  CompiledSessionPayload,
  EnterLostLetBangResult,
  JsChunkPayload,
  JsWorkerEvent,
  JsWorkerRequest,
  LetBangBinderValue,
  LoadReplImageResult,
  MemoryName,
  ReplEvalOutcome,
  RestoredLostBindingInfo,
  RestoredPhraseInfo,
  SaveReplImageResult,
  SubmitResult,
  TypeDescriptor,
  VmInitResult,
  VmWorkerEvent,
  VmWorkerRequest,
  WireValue,
} from "../src/repl/protocol.ts";
import { ReplSessionHost, type WorkerPort } from "../src/repl/session-host.ts";
import { decodeReplShareHash, isLetBangPhrase } from "../src/repl/share.ts";
import { createMemoryReplStorage } from "../src/repl/storage.ts";

const here = path.dirname(fileURLToPath(import.meta.url));
const docs = path.join(here, "..");
const repo = path.join(docs, "..");
const flick =
  process.env.FLICK_BIN ??
  path.join(process.env.CARGO_TARGET_DIR ?? path.join(repo, "target"), "debug/flick");

interface TranscriptStep {
  readonly input: string;
  readonly expectedLines: ReadonlyArray<string>;
}

type FlickOption<T> =
  | { readonly _tag: "None" }
  | { readonly _tag: "Some"; readonly value: T };

interface SplitSessionResult {
  readonly declarations: ReadonlyArray<string>;
  readonly main_phrase: FlickOption<string>;
}

interface ReplPhrasesModule {
  readonly split_for_repl: (source: string) => SplitSessionResult;
  readonly to_repl_phrases: (source: string) => ReadonlyArray<string>;
}

/** Extracts every fenced ```text block containing `flick> ` prompts from an MDX page. */
const parseReplTranscripts = (markdown: string): ReadonlyArray<ReadonlyArray<TranscriptStep>> => {
  const blocks: Array<ReadonlyArray<TranscriptStep>> = [];
  const fenceRe = /^```text\r?\n([\s\S]*?)^```$/gm;
  for (const match of markdown.matchAll(fenceRe)) {
    const body = (match[1] ?? "").replace(/\r\n/g, "\n").trimEnd();
    if (!body.startsWith("flick> ")) continue;
    const steps: Array<{ inputLines: Array<string>; expectedLines: Array<string> }> = [];
    for (const line of body.split("\n")) {
      if (line.startsWith("flick> ")) {
        steps.push({ inputLines: [line.slice("flick> ".length)], expectedLines: [] });
      } else if (line.startsWith(".. ") && steps.length > 0 && steps.at(-1)!.expectedLines.length === 0) {
        steps.at(-1)!.inputLines.push(line.slice(".. ".length));
      } else {
        assert.ok(steps.length > 0, `output line before prompt: ${line}`);
        steps.at(-1)!.expectedLines.push(line);
      }
    }
    blocks.push(
      steps.map((s) => ({
        input: s.inputLines.join("\n"),
        expectedLines: s.expectedLines,
      })),
    );
  }
  return blocks;
};

const loadNodeRuntimePackage = async (spec: string): Promise<Namespace> => {
  if (spec.startsWith("@flick-lang/runtime") || spec.startsWith("@flick-lang/effect-ts")) {
    return (await import(spec)) as Namespace;
  }
  throw new Error(`unexpected test package ${spec}`);
};

let cachedUiAssetsPromise: Promise<{ readonly sourcesJson: string; readonly plugin: PluginComponent } | null> | null =
  null;

const loadUiAssets = (): Promise<{ readonly sourcesJson: string; readonly plugin: PluginComponent } | null> => {
  if (cachedUiAssetsPromise !== null) return cachedUiAssetsPromise;
  cachedUiAssetsPromise = (async () => {
    const sourcesPath = path.join(docs, "src/playground/wasm/ui-sources.json");
    const manifestPath = path.join(docs, "src/playground/wasm/ui-manifest.json");
    const wasmPath = path.join(docs, "src/playground/wasm/ui-plugin.wasm");
    if (!existsSync(sourcesPath) || !existsSync(manifestPath) || !existsSync(wasmPath)) return null;
    const sourcesJson = readFileSync(sourcesPath, "utf8");
    const manifest = JSON.parse(readFileSync(manifestPath, "utf8")) as {
      readonly package?: string;
      readonly sha256?: string;
    };
    const plugin = await PluginComponent.load(
      manifest.package ?? "ui",
      new Uint8Array(readFileSync(wasmPath)),
      manifest.sha256,
    );
    return { sourcesJson, plugin };
  })();
  return cachedUiAssetsPromise;
};

interface WasmCompilerModule {
  default: (bytes: BufferSource) => Promise<unknown>;
  compiler_version: () => string;
  offered_packages: (engine: string) => ReadonlyArray<string>;
  install_builtin_interfaces?: (json: string) => void;
  format_repl_value: (json: string, displayType: string | undefined, width: number | undefined) => string;
  ReplSession: new () => {
    submit(input: string): string;
    submit_with_engine(input: string, engine: string): string;
    submit_replay_declaration(phraseId: number, input: string): string;
    submit_replay_declaration_with_engine(phraseId: number, input: string, engine: string): string;
    enter_lost_let_bang(phraseId: number, source: string, bindersJson: string, reason: string): string;
    select_packages(names: ReadonlyArray<string>): ReadonlyArray<string>;
    set_engine(engine: string): ReadonlyArray<string>;
    register_package(pkg: string, filesJson: string): void;
    register_plugin(pkg: string, plugin: PluginComponent): void;
    type_of(expr: string): string;
    kind_of(ty: string): string;
    info_of(name: string): string;
    browse(modName: string): string;
    doc_of(name: string, width: number): string;
    drop_last(): boolean;
    reset(): void;
    confirm_js_builtins?: (namesJson: string) => void;
    export_phrase_interfaces(): Uint8Array;
    export_repl_meta(): Uint8Array;
    import_image_meta(meta: Uint8Array): string;
    phrase_source(phraseId: number): string | undefined;
  };
}

interface WasmVmModule {
  default: (bytes: BufferSource) => Promise<unknown>;
  image_compiler_hash: () => string;
  image_memory_ir_hash: () => string;
  ReplVmSession: new (cfg?: string) => {
    set_host_callbacks(cb: unknown): void;
    eval_declarations(cbor: string, mod: string, entries: string, root?: string): string;
    start_phrase(cbor: string, req: string): string;
    step_phrase(fuel: number): string;
    save_repl_image(ifaces: Uint8Array, meta: Uint8Array): Uint8Array;
    last_save_summary(): string;
    load_repl_image(bytes: Uint8Array): string;
    reset(): void;
    shutdown(): void;
  };
}

let cachedWasmPromise: Promise<{ compilerMod: WasmCompilerModule; vmMod: WasmVmModule } | null> | null =
  null;

const loadWasmEngines = (): Promise<{ compilerMod: WasmCompilerModule; vmMod: WasmVmModule } | null> => {
  if (cachedWasmPromise !== null) return cachedWasmPromise;
  cachedWasmPromise = (async () => {
    const compilerJs = path.join(docs, "src/playground/wasm/flick_wasm.js");
    const compilerWasm = path.join(docs, "src/playground/wasm/flick_wasm_bg.wasm");
    const vmJs = path.join(docs, "src/playground/wasm/flick_vm_wasm.js");
    const vmWasm = path.join(docs, "src/playground/wasm/flick_vm_wasm_bg.wasm");
    if (!existsSync(compilerJs) || !existsSync(vmJs)) return null;
    const compilerMod = (await import(pathToFileURL(compilerJs).href)) as WasmCompilerModule;
    const vmMod = (await import(pathToFileURL(vmJs).href)) as WasmVmModule;
    await compilerMod.default(readFileSync(compilerWasm));
    await vmMod.default(readFileSync(vmWasm));
    const builtinPath = path.join(docs, "src/playground/wasm/builtin-interfaces.json");
    if (existsSync(builtinPath) && typeof compilerMod.install_builtin_interfaces === "function") {
      compilerMod.install_builtin_interfaces(readFileSync(builtinPath, "utf8"));
    }
    return { compilerMod, vmMod };
  })();
  return cachedWasmPromise;
};

interface RawSubmitOk {
  readonly ok: true;
  readonly phrase: {
    readonly index: number;
    readonly module: string;
    readonly expression?: boolean;
    readonly is_task?: boolean;
    readonly display_type?: string | null;
    readonly err_type?: string | null;
    readonly type_descriptor?: TypeDescriptor | null;
    readonly show_fn?: string | null;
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

type RawSubmit =
  | RawSubmitOk
  | { readonly ok: false; readonly diagnostics: ReadonlyArray<unknown>; readonly fix?: unknown };

/** Creates a `ReplSessionHost` wired to the real WASM compiler, WASM VM, and JS runtime. */
const createRealWasmHost = (
  compilerMod: WasmCompilerModule,
  vmMod: WasmVmModule,
): { readonly host: ReplSessionHost; readonly dispose: () => void } => {
  const activeVms: Array<{ shutdown(): void }> = [];
  const tempRoot = path.join(repo, "target/tmp");
  mkdirSync(tempRoot, { recursive: true });
  const modTempDir = mkdtempSync(path.join(tempRoot, "repl-tour-mods-"));
  let modFileSeq = 0;
  const toModuleUrl = (code: string): string => {
    const file = path.join(modTempDir, `m${++modFileSeq}.mjs`);
    writeFileSync(file, code);
    return pathToFileURL(file).href;
  };
  let cachedBackend: Promise<BackendComponent> | undefined;
  const loadBackend = (): Promise<BackendComponent> => {
    cachedBackend ??= (async () => {
      const componentBytes = new Uint8Array(readFileSync(path.join(repo, "backends/js/package/component.wasm")));
      const componentPin = JSON.parse(readFileSync(path.join(repo, "backends/js/package/backend.json"), "utf8")) as BackendPin;
      return BackendComponent.load(componentBytes, componentPin);
    })();
    return cachedBackend;
  };
  const decoder = new TextDecoder("utf-8", { fatal: true });

  const host = new ReplSessionHost({
    storage: createMemoryReplStorage(),
    createBackendWorker: () => {
      const port: WorkerPort<BackendWorkerRequest, BackendWorkerReply> = {
        onmessage: null,
        onerror: null,
        terminate() {},
        postMessage(req: BackendWorkerRequest) {
          void (async () => {
            try {
              if (req.action !== "emit_phrase") {
                throw new Error(`unexpected backend action in test: ${req.action ?? "build"}`);
              }
              const backend = await loadBackend();
              const jsReq = req.request;
              const emitted = await backend.emitPhrase({
                backend: jsReq.backend,
                phrase_id: jsReq.phrase_id,
                module: jsReq.module,
                kind: jsReq.kind,
                entry: jsReq.entry,
                is_task: jsReq.is_task,
                show_entry: jsReq.show_entry,
                exports: jsReq.exports,
                program: base64ToBytes(jsReq.program_b64),
                prior_phrases: jsReq.prior_phrases.map((prior) => ({
                  id: prior.id,
                  module: prior.module,
                  exports: prior.exports,
                  artifact_path: prior.artifact_path,
                  interface: new Uint8Array(0),
                })),
                options: jsReq.options,
              });
              if (!emitted.ok) {
                port.onmessage?.({
                  data: {
                    id: req.id,
                    payload: { status: "err", descriptor: backend.descriptor, diagnostics: emitted.diagnostics },
                  },
                } as unknown as MessageEvent<BackendWorkerReply>);
                return;
              }
              let code = "";
              const builtins: Record<string, string> = {};
              for (const artifact of emitted.value.artifacts) {
                if (artifact.path === emitted.value.entry_artifact) {
                  code = decoder.decode(artifact.bytes);
                } else if (artifact.kind === "Source") {
                  builtins[artifact.path] = decoder.decode(artifact.bytes);
                }
              }
              port.onmessage?.({
                data: {
                  id: req.id,
                  payload: {
                    status: "phrase_ok",
                    chunk: {
                      module: jsReq.module,
                      path: emitted.value.entry_artifact,
                      code,
                      imports: [],
                      entry_symbol: emitted.value.entry_symbol,
                      builtins,
                    },
                  },
                },
              } as unknown as MessageEvent<BackendWorkerReply>);
            } catch (err) {
              const message = err instanceof Error ? err.message : String(err);
              port.onmessage?.({
                data: { id: req.id, payload: { status: "transport_error", message } },
              } as unknown as MessageEvent<BackendWorkerReply>);
            }
          })();
        },
      };
      return port;
    },
    createVmWorker: () => {
      const compiler = new compilerMod.ReplSession();
      const vm = new vmMod.ReplVmSession(JSON.stringify({ capabilities: ["clock", "random", "env"] }));
      let activeBackend: "vm" | "js" = "vm";
      let uiRegistered = false;
      const ensureUi = async (pkgs?: ReadonlyArray<string>): Promise<void> => {
        if (!uiRegistered && pkgs?.includes("ui")) {
          const assets = await loadUiAssets();
          if (assets !== null) {
            compiler.register_package("ui", assets.sourcesJson);
            compiler.register_plugin("ui", assets.plugin);
            uiRegistered = true;
          }
        }
      };
      activeVms.push(vm);
      const port: WorkerPort<VmWorkerRequest, VmWorkerEvent> = {
        onmessage: null,
        onerror: null,
        terminate() {
          vm.shutdown();
        },
        postMessage(req: VmWorkerRequest) {
          void (async () => {
            try {
              const result = await dispatchVm(req);
              port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<VmWorkerEvent>);
            } catch (err) {
              const error = err instanceof Error ? err.message : String(err);
              port.onmessage?.({ data: { id: req.id, ok: false, error } } as MessageEvent<VmWorkerEvent>);
            }
          })();
        },
      };
      vm.set_host_callbacks(
        createBrowserVmHost({
          onStdout: (text) =>
            port.onmessage?.({ data: { stream: "stdout", text } } as MessageEvent<VmWorkerEvent>),
          onStderr: (text) =>
            port.onmessage?.({ data: { stream: "stderr", text } } as MessageEvent<VmWorkerEvent>),
        }),
      );

      const stepToCompletion = (cbor: string, startReq: unknown) => {
        const started = JSON.parse(vm.start_phrase(cbor, JSON.stringify(startReq))) as {
          readonly ok: boolean;
          readonly outcome?: Record<string, unknown>;
        };
        if (!started.ok) return started.outcome ?? { kind: "fault", message: "start failed" };
        for (;;) {
          const step = JSON.parse(vm.step_phrase(50_000)) as {
            readonly status: string;
            readonly outcome?: Record<string, unknown>;
            readonly message?: string;
            readonly stdout?: string;
          };
          if (step.status === "yielded") continue;
          if (step.status === "completed" && step.outcome !== undefined) return step.outcome;
          return { kind: "fault", message: step.message ?? "step faulted", stdout: step.stdout ?? "" };
        }
      };

      const toPayload = (raw: RawSubmitOk, source: string): CompiledSessionPayload => ({
        kind:
          raw.phrase.let_bang != null
            ? "let_bang"
            : raw.phrase.expression
              ? "expression"
              : "declaration",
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
        js: raw.js ?? null,
        js_request: raw.js_request ?? null,
      });

      const mapVm = (out: Record<string, unknown>, raw: RawSubmitOk, width: number): ReplEvalOutcome => {
        const stdout = typeof out.stdout === "string" ? out.stdout : "";
        if (out.kind === "value") {
          const wireValue = (out.wireValue as WireValue | undefined) ?? { kind: "unit" };
          const displayType = raw.phrase.display_type ?? null;
          const formatted = compilerMod.format_repl_value(
            JSON.stringify(wireValue),
            displayType ?? undefined,
            width,
          );
          return { kind: "value", wireValue, formatted, displayType, typeLinks: [], stdout, stderr: "" };
        }
        if (out.kind === "declaration") return { kind: "declaration", stdout, stderr: "" };
        if (out.kind === "letBang") {
          const binders = (out.binders as ReadonlyArray<LetBangBinderValue> | undefined) ?? [];
          return { kind: "let_bang", binders, stdout, stderr: "" };
        }
        return { kind: "fault", message: String(out.message ?? out.kind), stdout, stderr: "" };
      };

      const runSubmit = (input: string, evaluate: boolean, width: number, engine: "vm" | "js" = evaluate ? "vm" : "js"): SubmitResult => {
        const raw = JSON.parse(compiler.submit_with_engine(input, engine)) as RawSubmit;
        if (!raw.ok) {
          return {
            outcome: { kind: "diagnostics", diagnostics: raw.diagnostics, fix: raw.fix ?? null },
            warnings: [],
          };
        }
        const compiled = toPayload(raw, input);
        const cbor = raw.vm?.memory_ir_cbor_b64;
        if (!evaluate || !raw.vm || !cbor) {
          return { outcome: { kind: "declaration", stdout: "", stderr: "" }, compiled, warnings: [] };
        }
        let vmOut: Record<string, unknown>;
        if (raw.phrase.let_bang != null && raw.vm.let_bang != null) {
          vmOut = stepToCompletion(cbor, {
            kind: "let_bang",
            module: raw.vm.module,
            root: raw.vm.root ?? null,
            await_task: raw.phrase.is_task ?? false,
            limits: null,
            let_bang: {
              rhs_entry: raw.vm.let_bang.rhs_entry,
              val_entry: raw.vm.let_bang.val_entry,
              binder_entries: raw.vm.let_bang.binder_entries,
              binder_types: raw.phrase.let_bang.binder_types ?? [],
            },
          });
        } else if (raw.phrase.expression) {
          vmOut = stepToCompletion(cbor, {
            kind: "expression",
            module: raw.vm.module,
            entry: raw.vm.entry ?? null,
            show_entry: raw.vm.show_entry ?? null,
            root: raw.vm.root ?? null,
            await_task: raw.phrase.is_task ?? false,
            type_descriptor: raw.phrase.type_descriptor ?? null,
            limits: null,
          });
        } else {
          vmOut = JSON.parse(
            vm.eval_declarations(
              cbor,
              raw.vm.module,
              JSON.stringify(raw.vm.entries),
              raw.vm.root == null ? undefined : JSON.stringify(raw.vm.root),
            ),
          ) as Record<string, unknown>;
        }
        const outcome = mapVm(vmOut, raw, width);
        if (outcome.kind === "fault") compiler.drop_last();
        return { outcome, compiled: outcome.kind === "fault" ? undefined : compiled, warnings: [] };
      };

      const dispatchVm = async (req: VmWorkerRequest): Promise<unknown> => {
        switch (req.action) {
          case "init":
            if (req.backend !== undefined) {
              activeBackend = req.backend;
              compiler.set_engine(activeBackend);
            }
            await ensureUi(req.packages);
            if (req.packages !== undefined) {
              compiler.select_packages([...req.packages]);
            }
            return {
              ready: true,
              compilerVersion: compilerMod.compiler_version(),
              compilerHash: vmMod.image_compiler_hash(),
              memoryIrHash: vmMod.image_memory_ir_hash(),
              offeredPackages: [...compilerMod.offered_packages(activeBackend)],
            } satisfies VmInitResult;
          case "select_packages": {
            if (req.backend !== undefined) {
              activeBackend = req.backend;
              compiler.set_engine(activeBackend);
            }
            await ensureUi(req.packages);
            const packages = [...compiler.select_packages([...req.packages])];
            vm.reset();
            return { packages, offeredPackages: [...compilerMod.offered_packages(activeBackend)] };
          }
          case "submit":
            return runSubmit(req.input, req.evaluate ?? true, req.width ?? 80, "vm");
          case "compile_only":
            return runSubmit(req.input, false, 80, "js");
          case "format_value":
            return compilerMod.format_repl_value(
              JSON.stringify(req.wireValue),
              req.displayType ?? undefined,
              req.width ?? 80,
            );
          case "inspect":
            switch (req.command) {
              case "type":
                return JSON.parse(compiler.type_of(req.arg)) as unknown;
              case "kind":
                return JSON.parse(compiler.kind_of(req.arg)) as unknown;
              case "info":
                return JSON.parse(compiler.info_of(req.arg)) as unknown;
              case "browse":
                return JSON.parse(compiler.browse(req.arg)) as unknown;
              case "doc":
                return JSON.parse(compiler.doc_of(req.arg, req.width ?? 80)) as unknown;
            }
          case "drop_last":
            return { dropped: compiler.drop_last() };
          case "reset":
            compiler.reset();
            vm.reset();
            return { reset: true };
          case "save_image": {
            const bytes = vm.save_repl_image(
              compiler.export_phrase_interfaces(),
              compiler.export_repl_meta(),
            );
            const summary = JSON.parse(vm.last_save_summary()) as {
              readonly moduleCount: number;
              readonly skippedHostResources: ReadonlyArray<string>;
            };
            return {
              bytes,
              compilerVersion: compilerMod.compiler_version(),
              compilerHash: vmMod.image_compiler_hash(),
              memoryIrHash: vmMod.image_memory_ir_hash(),
              moduleCount: summary.moduleCount,
              skippedHostResources: summary.skippedHostResources,
            } satisfies SaveReplImageResult;
          }
          case "load_image": {
            const loaded = JSON.parse(vm.load_repl_image(req.bytes)) as {
              readonly loadedModules: ReadonlyArray<string>;
              readonly restoredValues: number;
              readonly replMetaB64: string | null;
            };
            const metaBytes =
              loaded.replMetaB64 === null
                ? new Uint8Array(0)
                : new Uint8Array(Buffer.from(loaded.replMetaB64, "base64"));
            const imported = JSON.parse(compiler.import_image_meta(metaBytes)) as {
              readonly phrases: ReadonlyArray<RestoredPhraseInfo>;
              readonly lostBindings: ReadonlyArray<RestoredLostBindingInfo>;
            };
            return {
              loadedModules: loaded.loadedModules,
              restoredValues: loaded.restoredValues,
              phrases: imported.phrases,
              lostBindings: imported.lostBindings,
            } satisfies LoadReplImageResult;
          }
          case "enter_lost_let_bang":
            return JSON.parse(
              compiler.enter_lost_let_bang(
                req.phraseId,
                req.source,
                JSON.stringify(req.binders ?? []),
                req.reason,
              ),
            ) as EnterLostLetBangResult;
          case "replay_declaration": {
            const raw = JSON.parse(
              compiler.submit_replay_declaration_with_engine(req.phraseId, req.input, req.evaluate ? "vm" : "js"),
            ) as
              | RawSubmitOk
              | { readonly ok: true; readonly tainted_lost: true }
              | { readonly ok: false; readonly diagnostics: ReadonlyArray<unknown> };
            if (!raw.ok) {
              return { outcome: { kind: "diagnostics", diagnostics: raw.diagnostics }, warnings: [] };
            }
            if ("tainted_lost" in raw) {
              return { outcome: { kind: "declaration", stdout: "", stderr: "" }, warnings: [], taintedLost: true };
            }
            const compiled = toPayload(raw, req.input);
            if (!req.evaluate || !raw.vm?.memory_ir_cbor_b64) {
              return { outcome: { kind: "declaration", stdout: "", stderr: "" }, compiled, warnings: [] };
            }
            const vmOut = JSON.parse(
              vm.eval_declarations(
                raw.vm.memory_ir_cbor_b64,
                raw.vm.module,
                JSON.stringify(raw.vm.entries),
                raw.vm.root == null ? undefined : JSON.stringify(raw.vm.root),
              ),
            ) as Record<string, unknown>;
            return { outcome: mapVm(vmOut, raw, 80), compiled, warnings: [] };
          }
          case "phrase_source":
            return { source: compiler.phrase_source(req.phraseId) ?? null };
          case "switch_backend": {
            activeBackend = req.backend;
            const packages = [...compiler.set_engine(req.backend)];
            return {
              backend: req.backend,
              offeredPackages: [...compilerMod.offered_packages(req.backend)],
              packages,
            };
          }
          case "confirm_js_builtins":
            compiler.confirm_js_builtins?.(JSON.stringify(req.modules));
            return { confirmed: req.modules.length };
          default:
            throw new Error(`unhandled VM worker request in test: ${req.action}`);
        }
      };

      return port;
    },
    createJsWorker: () => {
      const rt = createJsReplRuntime({
        loadPackage: loadNodeRuntimePackage,
        toModuleUrl,
        onStdout: (text) =>
          port.onmessage?.({ data: { stream: "stdout", text } } as MessageEvent<JsWorkerEvent>),
        onStderr: (text) =>
          port.onmessage?.({ data: { stream: "stderr", text } } as MessageEvent<JsWorkerEvent>),
      });
      const port: WorkerPort<JsWorkerRequest, JsWorkerEvent> = {
        onmessage: null,
        onerror: null,
        terminate() {
          void rt.reset();
        },
        postMessage(req: JsWorkerRequest) {
          void (async () => {
            try {
              const result =
                req.action === "init"
                  ? { ready: true }
                  : req.action === "eval_chunk"
                    ? await rt.evalChunk(
                        req.compiled,
                        req.limits,
                        req.ephemeral === true ? { ephemeral: true } : undefined,
                      )
                    : req.action === "reset"
                      ? (await rt.reset(), { reset: true })
                      : (rt.interrupt(), { signaled: true });
              port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<JsWorkerEvent>);
            } catch (err) {
              const error = err instanceof Error ? err.message : String(err);
              port.onmessage?.({ data: { id: req.id, ok: false, error } } as MessageEvent<JsWorkerEvent>);
            }
          })();
        },
      };
      return port;
    },
  });

  return {
    host,
    dispose: () => {
      host.dispose();
      for (const vm of activeVms) vm.shutdown();
      rmSync(modTempDir, { recursive: true, force: true });
    },
  };
};

const runTranscriptStep = async (
  host: ReplSessionHost,
  input: string,
): Promise<ReadonlyArray<string>> => {
  const trimmed = input.trim();
  if (trimmed.startsWith(":t ") || trimmed.startsWith(":type ")) {
    const arg = trimmed.replace(/^:(?:t|type)\s+/, "");
    const res = await host.inspect("type", arg, 80);
    assert.equal(res.ok, true, `:t failed on ${arg}: ${JSON.stringify(res.diagnostics)}`);
    return (res.text ?? "").trimEnd().split("\n").filter((l) => l.length > 0);
  }
  if (trimmed.startsWith(":k ") || trimmed.startsWith(":kind ")) {
    const arg = trimmed.replace(/^:(?:k|kind)\s+/, "");
    const res = await host.inspect("kind", arg, 80);
    assert.equal(res.ok, true, `:k failed on ${arg}: ${JSON.stringify(res.diagnostics)}`);
    return (res.text ?? "").trimEnd().split("\n").filter((l) => l.length > 0);
  }
  if (trimmed === ":backend js" || trimmed === ":backend vm") {
    const target = trimmed === ":backend js" ? "js" : "vm";
    const report = await host.switchBackend(target);
    assert.equal(report.backend, target);
    assert.equal(host.backend, target);
    return [];
  }
  if (trimmed.startsWith(":image save ")) {
    const name = trimmed.slice(":image save ".length).trim();
    const res = await host.saveNamedImage(name, "en");
    assert.equal(res.ok, true, res.message);
    return [];
  }
  if (trimmed.startsWith(":image load ")) {
    const name = trimmed.slice(":image load ".length).trim();
    const res = await host.loadNamedImage(name, "en");
    assert.equal(res.ok, true, res.message);
    return [];
  }

  const outcome = await host.submit(input, 80);
  const lines: Array<string> = [];
  if ("stdout" in outcome && outcome.stdout.length > 0) {
    lines.push(...outcome.stdout.replace(/\n$/, "").split("\n"));
  }
  if (outcome.kind === "value") {
    lines.push(...outcome.formatted.split("\n"));
  } else {
    assert.ok(
      outcome.kind === "declaration" || outcome.kind === "let_bang",
      `unexpected outcome on ${JSON.stringify(input)}: ${JSON.stringify(outcome)}`,
    );
  }
  return lines;
};

let compiledReplPhrases: ReplPhrasesModule | null = null;
const loadReplPhrasesModule = async (): Promise<ReplPhrasesModule> => {
  if (compiledReplPhrases !== null) return compiledReplPhrases;
  const out = path.join(repo, "target/tmp/playground-repl-phrases");
  rmSync(out, { recursive: true, force: true });
  execFileSync(
    flick,
    [
      "build",
      path.join(docs, "src/playground/ReplPhrases.fl"),
      "--runtime",
      "rt",
      "--out-dir",
      out,
      "--color",
      "never",
    ],
    { env: { ...process.env, FLICK_STD_PATH: path.join(repo, "packages/std") } },
  );
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- compiled from ReplPhrases.fl
  compiledReplPhrases = (await import(pathToFileURL(path.join(out, "ReplPhrases.js")).href)) as ReplPhrasesModule;
  return compiledReplPhrases;
};

test("English and Russian REPL tour chapters keep identical transcripts and every transcript matches REPL output", async (t) => {
  const enPage = readFileSync(path.join(docs, "src/content/docs/tour/repl.mdx"), "utf8");
  const ruPage = readFileSync(path.join(docs, "src/content/docs/ru/tour/repl.mdx"), "utf8");

  assert.match(enPage, /\(\.\.\/\.\.\/reference\/repl\/\)/, "EN chapter links CLI REPL reference");
  assert.match(ruPage, /\(\.\.\/\.\.\/reference\/repl\/\)/, "RU chapter links CLI REPL reference");

  const enTranscripts = parseReplTranscripts(enPage);
  const ruTranscripts = parseReplTranscripts(ruPage);
  assert.equal(enTranscripts.length, 6, "expected 6 REPL transcripts covering all chapter topics");
  assert.deepEqual(enTranscripts, ruTranscripts, "EN and RU REPL transcripts must match identically");

  const engines = await loadWasmEngines();
  if (engines === null) {
    t.skip("docs-wasm artifacts not generated yet; run `just docs-wasm` first");
    return;
  }

  for (const [blockIdx, steps] of enTranscripts.entries()) {
    const { host, dispose } = createRealWasmHost(engines.compilerMod, engines.vmMod);
    try {
      for (const [stepIdx, step] of steps.entries()) {
        const actual = await runTranscriptStep(host, step.input);
        assert.deepEqual(
          actual,
          step.expectedLines,
          `transcript #${blockIdx + 1} step #${stepIdx + 1} (${JSON.stringify(step.input)})`,
        );
      }
    } finally {
      dispose();
    }
  }
});

test("Flick ReplPhrases splits declarations, strips module headers, pairs signatures/attributes, and turns main into a pending let! phrase", async () => {
  const mod = await loadReplPhrasesModule();

  // 1. Tour `repl.fl` lesson: strips `module Main`, keeps `type alias` and signed functions, turns `main` into `let! () = ...`.
  const replLesson = readFileSync(path.join(docs, "tour/repl/repl.fl"), "utf8");
  const splitLesson = mod.split_for_repl(replLesson);
  assert.deepEqual(splitLesson.declarations, [
    "import Host",
    "import Platform",
    "type alias Item = { name : String; cents : Int; count : Int }",
    "line_total : Item -> Int\nlet line_total item = item.cents * item.count",
    'receipt_line : Item -> String\nlet receipt_line item = "\\{item.name} x\\{item.count}: \\{line_total item}c"',
  ]);
  assert.deepEqual(splitLesson.main_phrase, {
    _tag: "Some",
    value: 'let! () =\n  let tea = { name = "tea"; cents = 250; count = 2 }\n  Platform.stdout_line (receipt_line tea)',
  });
  assert.equal(isLetBangPhrase(splitLesson.main_phrase.value), true);

  // 2. Multi-line module header, imports, doc comments, `@implicit` instance, contracts (`where ... =`), inline modules, and single-line `main`.
  const richSource = [
    "// Leading file comment",
    "/// Module doc comment dropped with header",
    "module App.Demo exposing (",
    "  Meters(..),",
    "  main,",
    ")",
    "",
    "import Numeric exposing (Numeric)",
    "",
    "unboxed type Meters = Meters Float",
    "unboxed type Feet = Feet Float",
    "",
    "@implicit",
    "instance Into Meters Feet =",
    "  let into (Meters m) = Feet (m * 3.28)",
    "",
    "module Inner exposing (tag) =",
    '  let tag = "ok"',
    "",
    "/// Subtracts `used` within bounds.",
    "consume : Int -> Int -> Int",
    "let consume available used",
    "where",
    "  require (0 <= used && used <= available)",
    "=",
    "  available - used",
    "",
    "main : Unit ->{Host.Console} Unit",
    "let main () = Platform.stdout_line Inner.tag",
    "",
  ].join("\n");

  const splitRich = mod.split_for_repl(richSource);
  assert.deepEqual(splitRich.declarations, [
    "import Numeric exposing (Numeric)",
    "unboxed type Meters = Meters Float",
    "unboxed type Feet = Feet Float",
    "@implicit\ninstance Into Meters Feet =\n  let into (Meters m) = Feet (m * 3.28)",
    'module Inner exposing (tag) =\n  let tag = "ok"',
    "/// Subtracts `used` within bounds.\nconsume : Int -> Int -> Int\nlet consume available used\nwhere\n  require (0 <= used && used <= available)\n=\n  available - used",
  ]);
  assert.deepEqual(splitRich.main_phrase, {
    _tag: "Some",
    value: "let! () = Platform.stdout_line Inner.tag",
  });

  // 3. Module without `main` produces `main_phrase = None`.
  const libOnly = "module Lib exposing (inc)\n\ninc : Int -> Int\nlet inc x = x + 1\n";
  const splitLib = mod.split_for_repl(libOnly);
  assert.deepEqual(splitLib.declarations, ["inc : Int -> Int\nlet inc x = x + 1"]);
  assert.deepEqual(splitLib.main_phrase, { _tag: "None" });

  // 4. Declarations whose name is not a hard keyword (`server : ...`) pair with their `let`,
  //    and mutually recursive / forward-referencing declarations merge into a single phrase.
  const configSource = readFileSync(path.join(docs, "tour/programs/config.fl"), "utf8");
  const splitConfig = mod.split_for_repl(configSource);
  assert.ok(
    splitConfig.declarations.some((d) => d.startsWith("server : Config.Config Server\nlet server =")),
    "expected `server : ...` signature paired with `let server`",
  );
  const mutualSource = readFileSync(path.join(docs, "exercises/lisp-parser/02/solution.fl"), "utf8");
  const splitMutual = mod.split_for_repl(mutualSource);
  assert.ok(
    splitMutual.declarations.some((d) => d.includes("let parse_list ") && d.includes("let parse_expr ")),
    "expected mutually recursive `parse_list` and `parse_expr` merged into one REPL phrase",
  );
});

test("Open in REPL encodes SplitSession through #1031 share links for EN and RU locales and loads into ReplSession with :t working", async (t) => {
  assert.equal(
    replPageUrl("https://flick-lang.dev/tour/repl/", false),
    "https://flick-lang.dev/repl/",
  );
  assert.equal(
    replPageUrl("https://flick-lang.dev/ru/tour/repl/", true),
    "https://flick-lang.dev/ru/repl/",
  );
  assert.equal(
    replPageUrl("https://flick-lang.dev/play/?tab=js", false),
    "https://flick-lang.dev/repl/",
  );
  assert.equal(
    replPageUrl("https://bondiano.github.io/flick-lang/tour/repl/", false),
    "https://bondiano.github.io/flick-lang/repl/",
  );

  const mod = await loadReplPhrasesModule();
  const programSource = readFileSync(path.join(docs, "tour/basics/program.fl"), "utf8");
  const phrases = mod.to_repl_phrases(programSource);

  let openedUrl = "";
  const prevWindow = globalThis.window;
  const prevLocation = globalThis.location;
  try {
    Object.assign(globalThis, {
      location: {
        href: "https://bondiano.github.io/flick-lang/tour/program/",
        assign: (url: string) => {
          openedUrl = url;
        },
      },
      window: {
        open: (url: string) => {
          openedUrl = url;
          return {};
        },
      },
    });
    const status = await openReplSession(false, phrases, ["std", "http"]);
    assert.equal(status, "opened");
  } finally {
    Object.assign(globalThis, { window: prevWindow, location: prevLocation });
  }

  const parsed = new URL(openedUrl);
  assert.equal(parsed.origin + parsed.pathname, "https://bondiano.github.io/flick-lang/repl/");
  const decoded = await decodeReplShareHash(parsed.hash);
  assert.equal(decoded.status, "ok");
  if (decoded.status !== "ok") return;
  assert.equal(decoded.session.backend, "vm");
  assert.deepEqual(decoded.session.phrases, phrases);
  assert.deepEqual(decoded.session.packages, ["std", "http"], "the playground's selection comes along");
  assert.equal(isLetBangPhrase(phrases.at(-1) ?? ""), true);

  const engines = await loadWasmEngines();
  if (engines === null) {
    t.skip("docs-wasm artifacts not generated yet; run `just docs-wasm` first");
    return;
  }

  const { host, dispose } = createRealWasmHost(engines.compilerMod, engines.vmMod);
  try {
    for (const decl of phrases.slice(0, -1)) {
      const out = await host.submit(decl, 80);
      assert.equal(out.kind, "declaration");
    }
    // `main` was left out of the replayed declarations, while `total` and `describe` are in scope!
    const totalType = await host.inspect("type", "total", 80);
    assert.equal(totalType.ok, true);
    assert.equal(totalType.text?.trim(), "List { name : String; seen : Int } -> Int");

    const describeType = await host.inspect("type", "describe", 80);
    assert.equal(describeType.ok, true);
    assert.equal(describeType.text?.trim(), "{ name : String; seen : Int } -> String");

    const mainType = await host.inspect("type", "main", 80);
    assert.equal(mainType.ok, false, "main must be left out of replayed declarations");
  } finally {
    dispose();
  }
});

test("Open in REPL selects JS backend for UI and Http.Client examples and replays playground/tour/course examples cleanly on VM and JS", async (t) => {
  const mod = await loadReplPhrasesModule();

  // Verify backend routing for `openReplSession`.
  const captureShareBackend = async (
    phrases: ReadonlyArray<string>,
    pkgs: ReadonlyArray<string>,
  ): Promise<string> => {
    let openedUrl = "";
    const prevWindow = globalThis.window;
    const prevLocation = globalThis.location;
    try {
      Object.assign(globalThis, {
        location: {
          href: "https://flick-lang.dev/play/",
          assign: (url: string) => {
            openedUrl = url;
          },
        },
        window: {
          open: (url: string) => {
            openedUrl = url;
            return {};
          },
        },
      });
      await openReplSession(false, phrases, pkgs);
    } finally {
      Object.assign(globalThis, { window: prevWindow, location: prevLocation });
    }
    const decoded = await decodeReplShareHash(new URL(openedUrl).hash);
    assert.equal(decoded.status, "ok");
    return decoded.status === "ok" ? decoded.session.backend : "";
  };

  assert.equal(
    await captureShareBackend(["import Http.Method", "Http.Method.to_string Http.Method.GET"], ["std", "http"]),
    "vm",
  );
  assert.equal(
    await captureShareBackend(
      mod.to_repl_phrases(readFileSync(path.join(docs, "src/playground/examples/pokeapi.fl"), "utf8")),
      ["std", "http"],
    ),
    "js",
  );
  assert.equal(
    await captureShareBackend(
      mod.to_repl_phrases(readFileSync(path.join(docs, "src/playground/examples/counter.fl"), "utf8")),
      ["std", "ui"],
    ),
    "js",
  );

  const engines = await loadWasmEngines();
  if (engines === null) {
    t.skip("docs-wasm artifacts not generated yet; run `just docs-wasm` first");
    return;
  }

  interface ExampleSpec {
    readonly name: string;
    readonly relPath: string;
    readonly packages: ReadonlyArray<string>;
    readonly engines: ReadonlyArray<"vm" | "js">;
    readonly stdoutRelPath?: string;
    readonly skipLast?: boolean;
    readonly expectNoDomOnLast?: boolean;
  }

  const cases: ReadonlyArray<ExampleSpec> = [
    {
      name: "tour/types/modules (inline modules)",
      relPath: "tour/types/modules.fl",
      packages: ["std"],
      engines: ["vm", "js"],
      stdoutRelPath: "tour/types/modules.stdout",
    },
    {
      name: "tour/guarantees/invariants (refined type in inline module)",
      relPath: "tour/guarantees/invariants.fl",
      packages: ["std"],
      engines: ["vm", "js"],
      stdoutRelPath: "tour/guarantees/invariants.stdout",
    },
    {
      name: "tour/guarantees/laws (cross-phrase proofs)",
      relPath: "tour/guarantees/laws.fl",
      packages: ["std"],
      engines: ["vm", "js"],
      stdoutRelPath: "tour/guarantees/laws.stdout",
    },
    {
      name: "tour/effects/host (Host.Environment)",
      relPath: "tour/effects/host.fl",
      packages: ["std"],
      engines: ["vm", "js"],
    },
    {
      name: "tour/resources/release-on-failure (stdout flush)",
      relPath: "tour/resources/release-on-failure.fl",
      packages: ["std"],
      engines: ["vm", "js"],
      stdoutRelPath: "tour/resources/release-on-failure.stdout",
    },
    {
      name: "tour/resources/pool (Effect-TS bridge)",
      relPath: "tour/resources/pool.fl",
      packages: ["std"],
      engines: ["vm", "js"],
      stdoutRelPath: "tour/resources/pool.stdout",
    },
    {
      name: "tour/testing/fixtures (suite + testUse)",
      relPath: "tour/testing/fixtures.fl",
      packages: ["std"],
      engines: ["vm", "js"],
    },
    {
      name: "tour/programs/schema (deriving Schema)",
      relPath: "tour/programs/schema.fl",
      packages: ["std"],
      engines: ["vm", "js"],
      stdoutRelPath: "tour/programs/schema.stdout",
    },
    {
      name: "tour/programs/config (Config + Host.Environment)",
      relPath: "tour/programs/config.fl",
      packages: ["std", "rpc"],
      engines: ["vm", "js"],
      stdoutRelPath: "tour/programs/config.stdout",
    },
    {
      name: "exercises/testing/01 (multiple test phrases)",
      relPath: "exercises/testing/01/solution.fl",
      packages: ["std"],
      engines: ["vm", "js"],
    },
    {
      name: "exercises/lisp-parser/02 (mutual recursion grouping)",
      relPath: "exercises/lisp-parser/02/solution.fl",
      packages: ["std"],
      engines: ["vm", "js"],
    },
    {
      name: "playground/pokeapi (deriving Schema + Http.Client on JS)",
      relPath: "src/playground/examples/pokeapi.fl",
      packages: ["std", "http"],
      engines: ["js"],
      skipLast: true,
    },
    {
      name: "playground/counter (portable MVU ui on JS)",
      relPath: "src/playground/examples/counter.fl",
      packages: ["std", "ui"],
      engines: ["js"],
      skipLast: true,
    },
    {
      name: "tour/app/app-ui (inline module + portable MVU ui on JS)",
      relPath: "tour/app/app-ui.fl",
      packages: ["std", "ui"],
      engines: ["js"],
      skipLast: true,
    },
  ];

  for (const spec of cases) {
    const phrases = mod.to_repl_phrases(readFileSync(path.join(docs, spec.relPath), "utf8"));
    assert.ok(phrases.length > 0, `${spec.name}: expected at least one phrase`);
    for (const engine of spec.engines) {
      const { host, dispose } = createRealWasmHost(engines.compilerMod, engines.vmMod);
      try {
        await host.selectPackages(spec.packages, engine);
        let stdout = "";
        for (let i = 0; i < phrases.length; i++) {
          if (spec.skipLast === true && i === phrases.length - 1) continue;
          const phrase = phrases[i]!;
          const out = await host.submit(phrase, 80);
          if ("stdout" in out) stdout += out.stdout;
          const okNoDom =
            spec.expectNoDomOnLast === true &&
            i === phrases.length - 1 &&
            out.kind === "typed_error" &&
            out.rendered.includes("no #app");
          assert.ok(
            out.kind === "declaration" || out.kind === "let_bang" || out.kind === "value" || okNoDom,
            `[${engine}] ${spec.name} phrase ${i + 1}/${phrases.length} failed: ${JSON.stringify(out)}`,
          );
        }
        if (spec.stdoutRelPath !== undefined) {
          assert.equal(
            stdout,
            readFileSync(path.join(docs, spec.stdoutRelPath), "utf8"),
            `[${engine}] ${spec.name} stdout mismatch`,
          );
        }
      } finally {
        dispose();
      }
    }
  }
});
