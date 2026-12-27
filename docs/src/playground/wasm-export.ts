// Browser/worker interop for deliberate "Build Wasm", separate download, and
// explicit preview-policy execution (#2538, #2536). Never loaded until the user
// clicks "Build Wasm".
import {
  runValidatedWasmExport,
  type PinnedToolAsset,
  type WasmExportDiagnostic,
  type WasmExportOutcome,
} from "./wasm-export-pipeline.ts";
import type { WasmExportWorkerReply, WasmExportWorkerRequest } from "./wasm-export.worker.ts";

export interface WasmBuildView {
  readonly status: string;
  readonly wasm_bytes: number;
  readonly exports: Array<string>;
  readonly timings: string;
  readonly error_message: string;
  readonly diagnostics: Array<WasmExportDiagnostic>;
}

export type WasmExportConfig =
  | { readonly kind: "assets"; readonly assets: ReadonlyArray<PinnedToolAsset> }
  | { readonly kind: "manifest"; readonly manifestUrl: string };

let worker: Worker | undefined;
let configuredSource: WasmExportConfig | undefined;
let revision = 0;
let lastWasmBytes: Uint8Array | undefined;
let lastExports: Array<string> = [];
const pending = new Map<
  number,
  { readonly resolve: (view: WasmBuildView) => void; readonly reject: (err: Error) => void }
>();

const formatTimings = (outcome: WasmExportOutcome): string => {
  const t = outcome.timings;
  const src = t.fromCache ? "cache" : `${t.networkTransferBytes} B`;
  return `${t.wasmBytes} B · frontend ${t.frontendMs.toFixed(1)} ms · tools ${t.toolLoadMs.toFixed(1)} ms (${src}) · codegen ${t.codegenMs.toFixed(1)} ms · link ${t.linkMs.toFixed(1)} ms · validate ${t.validateMs.toFixed(1)} ms`;
};

const toView = (outcome: WasmExportOutcome): WasmBuildView => ({
  status: outcome.status,
  wasm_bytes: outcome.wasmBytes?.byteLength ?? 0,
  exports: [...outcome.exports],
  timings: outcome.status === "ready" ? formatTimings(outcome) : "",
  error_message: outcome.error,
  diagnostics: [...outcome.diagnostics],
});

const detectHostManifestUrl = (): string | undefined => {
  const globalManifest = (globalThis as { readonly __FLICK_BROWSER_LLVM_MANIFEST__?: unknown })
    .__FLICK_BROWSER_LLVM_MANIFEST__;
  if (typeof globalManifest === "string" && globalManifest.trim().length > 0) {
    return globalManifest.trim();
  }
  if (typeof document !== "undefined") {
    const meta = document.querySelector<HTMLMetaElement>('meta[name="flick-browser-llvm-manifest"]');
    const content = meta?.content.trim();
    if (content && content.length > 0) {
      return new URL(content, document.baseURI).toString();
    }
  }
  return undefined;
};

const postConfigToWorker = (target: Worker, config: WasmExportConfig | undefined): void => {
  if (!config) return;
  if (config.kind === "assets") {
    target.postMessage({
      action: "configure",
      assets: config.assets,
    } satisfies WasmExportWorkerRequest);
    return;
  }
  target.postMessage({
    action: "configure-manifest",
    manifestUrl: config.manifestUrl,
  } satisfies WasmExportWorkerRequest);
};

const resetWorker = (message: string): void => {
  const old = worker;
  worker = undefined;
  old?.terminate();
  for (const job of pending.values()) {
    job.reject(new Error(message));
  }
  pending.clear();
};

const ensureWorker = (): Worker => {
  if (worker !== undefined) return worker;
  const spawned = new Worker(new URL("./wasm-export.worker.ts", import.meta.url), { type: "module" });
  spawned.onmessage = (event: MessageEvent<WasmExportWorkerReply>) => {
    const reply = event.data;
    const job = pending.get(reply.revision);
    if (!job) return;
    pending.delete(reply.revision);
    if (reply.outcome.status === "ready" && reply.outcome.wasmBytes !== undefined) {
      lastWasmBytes = reply.outcome.wasmBytes;
      lastExports = [...reply.outcome.exports];
    }
    job.resolve(toView(reply.outcome));
  };
  spawned.onerror = (event: ErrorEvent) => {
    resetWorker(event.message || "Wasm export worker crashed (retry Build Wasm to recover)");
  };
  worker = spawned;

  // Apply explicit configuration or host-provided manifest lazily when the worker is spawned.
  const effective =
    configuredSource ??
    (() => {
      const detected = detectHostManifestUrl();
      return detected ? ({ kind: "manifest", manifestUrl: detected } satisfies WasmExportConfig) : undefined;
    })();
  postConfigToWorker(spawned, effective);
  return spawned;
};

/**
 * Configures pinned browser LLVM/LLD tool assets explicitly without fetching
 * anything until the user clicks "Build Wasm".
 */
export const configureWasmExportAssets = (assets: ReadonlyArray<PinnedToolAsset>): void => {
  configuredSource = { kind: "assets", assets: [...assets] };
  if (worker) postConfigToWorker(worker, configuredSource);
};

/**
 * Configures a lazy browser LLVM/LLD manifest URL. The manifest and pinned
 * `.wasm` / `.a` assets are never fetched until the user clicks "Build Wasm".
 */
export const configureWasmExportManifest = (manifestUrl: string): void => {
  configuredSource = { kind: "manifest", manifestUrl };
  if (worker) postConfigToWorker(worker, configuredSource);
};

/** Deliberate "Build Wasm" action: spawns the isolated worker lazily on first call. */
export const buildWasm = (source: string, profile: string): Promise<WasmBuildView> => {
  const rev = ++revision;
  const w = ensureWorker();
  const normalized: "debug" | "release" = profile === "release" ? "release" : "debug";
  return new Promise<WasmBuildView>((resolve, reject) => {
    pending.set(rev, { resolve, reject });
    w.postMessage({
      action: "build",
      revision: rev,
      source,
      profile: normalized,
    } satisfies WasmExportWorkerRequest);
  });
};

export const cancelWasmBuild = (): void => {
  worker?.postMessage({ action: "cancel", revision } satisfies WasmExportWorkerRequest);
};

export const disposeWasmWorker = (): void => {
  if (worker) {
    worker.postMessage({ action: "dispose" } satisfies WasmExportWorkerRequest);
    worker.terminate();
    worker = undefined;
  }
  lastWasmBytes = undefined;
  lastExports = [];
  pending.clear();
};

/** Explicit separate download action for the validated `.wasm` artifact. */
export const downloadWasm = (filename = "module.wasm"): boolean => {
  if (!lastWasmBytes || lastWasmBytes.byteLength === 0) return false;
  const copy = new Uint8Array(lastWasmBytes.byteLength);
  copy.set(lastWasmBytes);
  const url = URL.createObjectURL(new Blob([copy.buffer], { type: "application/wasm" }));
  const link = document.createElement("a");
  link.href = url;
  link.download = filename;
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 0);
  return true;
};

/** Explicit separate execution action under preview policy (never auto-run). */
export const runBuiltWasm = async (exportName: string): Promise<string> => {
  if (!lastWasmBytes || lastWasmBytes.byteLength === 0) {
    throw new Error("No built Wasm module available; click Build Wasm first");
  }
  const target = exportName || lastExports.find((e) => e !== "memory") || "";
  if (!target) {
    throw new Error("Built Wasm module has no callable export");
  }
  const { value, instantiateMs } = await runValidatedWasmExport(lastWasmBytes, target, []);
  return `${target}() = ${value} (instantiated in ${instantiateMs.toFixed(1)} ms)`;
};
