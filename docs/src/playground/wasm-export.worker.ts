// Dedicated isolated Web Worker for deliberate "Build Wasm" exports (#2538, #2536).
// Never spawned on page load, editor typing, JS emit, or VM REPL sessions.
//
// Wires `createBrowserWasiLlvmAdapter` backed by the zero-ambient-capability
// WASI Preview 1 in-memory virtual filesystem (`wasm-export-wasi.ts`).
import {
  WasmExportPipeline,
  browserCacheStorageBacking,
  parseBrowserLlvmManifest,
  type PinnedToolAsset,
  type WasmExportOutcome,
  type WasmToolAdapter,
} from "./wasm-export-pipeline.ts";
import {
  createWasiPreview1Host,
  runWasiModule,
  type WasiPreview1Host,
  type WasiRunOptions,
  type WasiRunResult,
} from "./wasm-export-wasi.ts";

export {
  createWasiPreview1Host,
  runWasiModule,
  type WasiPreview1Host,
  type WasiRunOptions,
  type WasiRunResult,
};

export type WasmExportWorkerRequest =
  | {
      readonly action: "configure";
      readonly assets: ReadonlyArray<PinnedToolAsset>;
    }
  | {
      readonly action: "configure-manifest";
      readonly manifestUrl: string;
    }
  | {
      readonly action: "build";
      readonly revision: number;
      readonly source: string;
      readonly profile: "debug" | "release";
    }
  | {
      readonly action: "cancel";
      readonly revision?: number;
    }
  | {
      readonly action: "dispose";
    };

export interface WasmExportWorkerReply {
  readonly revision: number;
  readonly outcome: WasmExportOutcome;
}

const encoder = new TextEncoder();

const ARCHIVE_FILENAME: Readonly<Record<"rt-managed" | "rt-cps" | "rt-cabi", string>> = {
  "rt-managed": "/work/libflick_rt_managed.a",
  "rt-cps": "/work/libflick_rt_cps.a",
  "rt-cabi": "/work/libflick_rt_cabi.a",
};

const CABI_SYMBOL_RE =
  /declare\b[^\n]*@(?:cabi_realloc|flick_cabi_|flick_arena_|flick_heap_|flick_retain\b|flick_release\b)/;
const CPS_SYMBOL_RE = /declare\b[^\n]*@(?:flick_cps_|flick_cont_)/;
const MANAGED_SYMBOL_RE =
  /declare\b[^\n]*@(?:flick_rc_|flick_adt_|flick_closure_|flick_ref_|flick_foreign_|flick_utf16_|flick_boundary_|flick_call_outcome_|flick_borrowed_view_|flick_transfer_guard_|flick_i32_|flick_i64_|flick_u32_|flick_u64_|flick_f32_|flick_f64_|flick_alloc_stats|flick_native_abi_version\b|flick_val_|flick_wasm_)/;

/**
 * Inspects LLVM IR external declarations to determine the minimal subset of
 * precompiled freestanding wasm32 static runtime archives needed at link time.
 * Pure scalar modules require zero archives.
 */
export const detectRequiredRuntimeArchives = (
  llvmIr: string,
): ReadonlyArray<"rt-cabi" | "rt-cps" | "rt-managed"> => {
  const needsCabi = CABI_SYMBOL_RE.test(llvmIr);
  const needsCps = CPS_SYMBOL_RE.test(llvmIr);
  const needsManaged = needsCabi || needsCps || MANAGED_SYMBOL_RE.test(llvmIr);
  const required: Array<"rt-cabi" | "rt-cps" | "rt-managed"> = [];
  // Dependent archives precede `rt-managed` in linker order.
  if (needsCabi) required.push("rt-cabi");
  if (needsCps) required.push("rt-cps");
  if (needsManaged) required.push("rt-managed");
  return required;
};

export interface BrowserWasiLlvmAdapterOptions {
  /** Optional IR lowering callback (browser native-backend component or host harness). */
  readonly emitLlvmIr?: WasmToolAdapter["emitLlvmIr"];
  /** Maximum in-memory WASI virtual filesystem bytes per job (default 64 MiB). */
  readonly maxVfsBytes?: number;
  /** Optional deterministic seed for WASI `random_get`. */
  readonly randomSeed?: number;
}

const parseDriverTimings = (
  stdout: string,
  fallbackTotalMs: number,
): { readonly codegenMs: number; readonly linkMs: number } => {
  const match = /\[driver-timing\]\s+codegen_ms=([0-9.]+)\s+link_ms=([0-9.]+)/.exec(stdout);
  if (match) {
    const codegenMs = Number(match[1]);
    const linkMs = Number(match[2]);
    if (Number.isFinite(codegenMs) && Number.isFinite(linkMs)) {
      return { codegenMs, linkMs };
    }
  }
  return { codegenMs: fallbackTotalMs, linkMs: 0 };
};

const formatToolFailure = (tool: string, exitCode: number, stderr: string, stdout: string): string => {
  const detail = (stderr || stdout).trim();
  return detail.length > 0 ? `${tool} failed (exit ${exitCode}): ${detail}` : `${tool} failed (exit ${exitCode})`;
};

/**
 * Real browser WASI Preview 1 LLVM+LLD adapter (#2536).
 *
 * Supports:
 * - Single-module `llvm-wasm-driver` (verify + optimize + wasm32 codegen + lld::wasm::link)
 * - Modular `llvm-opt` (optional) + `llvm-llc` + `wasm-ld`
 * - Optional precompiled freestanding `wasm32-unknown-unknown` C99 runtime static archives
 * - Fresh per-job `WebAssembly.Instance`s with zero ambient fs/net/env
 * - Graceful explicit refusal when no LLVM assets are configured on the host
 */
export const createBrowserWasiLlvmAdapter = (
  options: BrowserWasiLlvmAdapterOptions = {},
): WasmToolAdapter => ({
  async emitLlvmIr(source, profile, modules, signal) {
    if (signal.aborted) throw new Error("Build Wasm cancelled");
    if (options.emitLlvmIr) {
      return options.emitLlvmIr(source, profile, modules, signal);
    }
    if (modules.size === 0) {
      throw new Error(
        "Browser LLVM wasm32 toolchain assets (#2536) are not configured on this host; existing JS emit and VM REPL remain available",
      );
    }
    throw new Error(
      "Browser LLVM wasm32 toolchain is loaded, but no browser native-backend IR emitter is configured for Flick source lowering",
    );
  },

  async compileAndLink(llvmIr, exports, profile, modules, signal, archives) {
    if (signal.aborted) throw new Error("Build Wasm cancelled");

    const driverMod = modules.get("llvm-wasm-driver");
    const optMod = modules.get("llvm-opt");
    const llcMod = modules.get("llvm-llc");
    const lldMod = modules.get("wasm-ld");

    if (!driverMod && !(llcMod && lldMod)) {
      throw new Error("Browser LLVM wasm32 toolchain assets (#2536) are not configured on this host");
    }

    const requiredArchiveIds = detectRequiredRuntimeArchives(llvmIr);
    const initialFiles = new Map<string, Uint8Array>();
    initialFiles.set("/work/module.ll", encoder.encode(llvmIr));

    const mountedArchivePaths: Array<string> = [];
    for (const archiveId of requiredArchiveIds) {
      const archiveBytes = archives?.get(archiveId);
      if (!archiveBytes) {
        throw new Error(
          `Missing precompiled freestanding runtime archive \`${archiveId}\` required by module LLVM IR`,
        );
      }
      const vfsPath = ARCHIVE_FILENAME[archiveId];
      initialFiles.set(vfsPath, archiveBytes);
      mountedArchivePaths.push(vfsPath);
    }

    const hasWasmImports = llvmIr.includes('"wasm-import-module"');

    // Mode A: Single-module compile+link driver (`llvm-wasm-driver`).
    if (driverMod) {
      const argv: Array<string> = [
        "llvm-wasm-driver",
        "compile-link",
        "--input=/work/module.ll",
        "--output=/work/module.wasm",
        `--profile=${profile}`,
      ];
      if (hasWasmImports) argv.push("--allow-undefined");
      for (const exp of exports) argv.push(`--export=${exp}`);
      for (const archivePath of mountedArchivePaths) argv.push(`--archive=${archivePath}`);

      const res = await runWasiModule(driverMod, {
        argv,
        initialFiles,
        maxVfsBytes: options.maxVfsBytes,
        randomSeed: options.randomSeed,
      });
      if (signal.aborted) throw new Error("Build Wasm cancelled");
      if (res.exitCode !== 0) {
        throw new Error(formatToolFailure("llvm-wasm-driver", res.exitCode, res.stderr, res.stdout));
      }
      const wasmBytes = res.files.get("/work/module.wasm");
      if (!wasmBytes || wasmBytes.byteLength === 0) {
        throw new Error("llvm-wasm-driver succeeded without emitting /work/module.wasm");
      }
      const { codegenMs, linkMs } = parseDriverTimings(res.stdout, res.runMs);
      return { wasmBytes, codegenMs, linkMs };
    }

    // Mode B: Modular `llvm-opt` (optional) + `llvm-llc` + `wasm-ld`, fresh instance per step.
    let codegenMs = 0;
    let llcInput = "/work/module.ll";
    let vfsFiles: ReadonlyMap<string, Uint8Array> = initialFiles;

    if (optMod) {
      const passes = profile === "release" ? "-passes=verify,default<O2>" : "-passes=verify";
      const optRes = await runWasiModule(optMod, {
        argv: ["opt", passes, "/work/module.ll", "-o", "/work/module.bc"],
        initialFiles: vfsFiles,
        maxVfsBytes: options.maxVfsBytes,
        randomSeed: options.randomSeed,
      });
      if (signal.aborted) throw new Error("Build Wasm cancelled");
      if (optRes.exitCode !== 0) {
        throw new Error(formatToolFailure("opt", optRes.exitCode, optRes.stderr, optRes.stdout));
      }
      codegenMs += optRes.runMs;
      vfsFiles = optRes.files;
      llcInput = "/work/module.bc";
    }

    const optFlag = profile === "release" ? "-O2" : "-O0";
    const llcRes = await runWasiModule(llcMod!, {
      argv: ["llc", "-mtriple=wasm32-unknown-unknown", "-filetype=obj", optFlag, llcInput, "-o", "/work/module.o"],
      initialFiles: vfsFiles,
      maxVfsBytes: options.maxVfsBytes,
      randomSeed: options.randomSeed,
    });
    if (signal.aborted) throw new Error("Build Wasm cancelled");
    if (llcRes.exitCode !== 0) {
      throw new Error(formatToolFailure("llc", llcRes.exitCode, llcRes.stderr, llcRes.stdout));
    }
    codegenMs += llcRes.runMs;

    const ldArgs: Array<string> = [
      "wasm-ld",
      "--no-entry",
      "--gc-sections",
      "--strip-all",
      ...(hasWasmImports ? ["--allow-undefined"] : []),
      ...exports.map((e) => `--export=${e}`),
      "/work/module.o",
      ...mountedArchivePaths,
      "-o",
      "/work/module.wasm",
    ];
    const ldRes = await runWasiModule(lldMod!, {
      argv: ldArgs,
      initialFiles: llcRes.files,
      maxVfsBytes: options.maxVfsBytes,
      randomSeed: options.randomSeed,
    });
    if (signal.aborted) throw new Error("Build Wasm cancelled");
    if (ldRes.exitCode !== 0) {
      throw new Error(formatToolFailure("wasm-ld", ldRes.exitCode, ldRes.stderr, ldRes.stdout));
    }
    const wasmBytes = ldRes.files.get("/work/module.wasm");
    if (!wasmBytes || wasmBytes.byteLength === 0) {
      throw new Error("wasm-ld succeeded without emitting /work/module.wasm");
    }
    return { wasmBytes, codegenMs, linkMs: ldRes.runMs };
  },
});

// ---------------------------------------------------------------------------
// Dedicated Web Worker message loop (guarded so Node tests can import safely)
// ---------------------------------------------------------------------------

let pipeline: WasmExportPipeline | undefined;
let configuredManifestUrl: string | undefined;

const createWorkerPipeline = (assets: ReadonlyArray<PinnedToolAsset>): WasmExportPipeline =>
  new WasmExportPipeline({
    assets,
    adapter: createBrowserWasiLlvmAdapter(),
    persistentCache: browserCacheStorageBacking(),
  });

const ensurePipeline = async (): Promise<WasmExportPipeline> => {
  if (pipeline) return pipeline;
  if (configuredManifestUrl) {
    const response = await fetch(configuredManifestUrl, { credentials: "omit" });
    if (!response.ok) {
      throw new Error(
        `Failed to fetch browser LLVM manifest at ${configuredManifestUrl} (HTTP ${response.status})`,
      );
    }
    const manifestJson: unknown = await response.json();
    const assets = parseBrowserLlvmManifest(manifestJson, configuredManifestUrl);
    pipeline = createWorkerPipeline(assets);
    return pipeline;
  }
  pipeline = createWorkerPipeline([]);
  return pipeline;
};

const isWorkerScope =
  typeof self !== "undefined" &&
  typeof (self as unknown as { addEventListener?: unknown }).addEventListener === "function" &&
  typeof (self as unknown as { postMessage?: unknown }).postMessage === "function" &&
  typeof (globalThis as unknown as { document?: unknown }).document === "undefined";

if (isWorkerScope) {
  self.addEventListener("message", async (event: MessageEvent<WasmExportWorkerRequest>) => {
    const msg = event.data;
    if (msg.action === "configure") {
      configuredManifestUrl = undefined;
      pipeline?.dispose();
      pipeline = createWorkerPipeline(msg.assets);
      return;
    }
    if (msg.action === "configure-manifest") {
      configuredManifestUrl = msg.manifestUrl;
      pipeline?.dispose();
      pipeline = undefined;
      return;
    }
    if (msg.action === "cancel") {
      pipeline?.cancel(msg.revision);
      return;
    }
    if (msg.action === "dispose") {
      configuredManifestUrl = undefined;
      pipeline?.dispose();
      pipeline = undefined;
      return;
    }

    try {
      const active = await ensurePipeline();
      const outcome = await active.build(msg.source, msg.profile, msg.revision);
      const transfer: Array<Transferable> = [];
      if (outcome.wasmBytes !== undefined) {
        const copy = outcome.wasmBytes.slice();
        transfer.push(copy.buffer);
        postMessage(
          { revision: msg.revision, outcome: { ...outcome, wasmBytes: copy } } satisfies WasmExportWorkerReply,
          { transfer },
        );
        return;
      }
      postMessage({ revision: msg.revision, outcome } satisfies WasmExportWorkerReply);
    } catch (error) {
      const message = error instanceof Error ? error.message : String(error);
      postMessage({
        revision: msg.revision,
        outcome: {
          status: "error",
          revision: msg.revision,
          exports: [],
          imports: [],
          timings: {
            frontendMs: 0,
            toolLoadMs: 0,
            codegenMs: 0,
            linkMs: 0,
            validateMs: 0,
            instantiateMs: 0,
            wasmBytes: 0,
            networkTransferBytes: 0,
            fromCache: false,
          },
          diagnostics: [
            {
              code: "FLICK-P013",
              severity: "error",
              message,
              at: "Main.fl",
              start: 0,
              end: 0,
              hints: [],
              fixes: [],
              related: [],
            },
          ],
          error: message,
        },
      } satisfies WasmExportWorkerReply);
    }
  });
}
