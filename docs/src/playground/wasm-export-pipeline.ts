// Isolated browser Wasm export pipeline (#2538, #2536).
//
// Manages digest-verified lazy loading of pinned LLVM/LLD Wasm modules and
// precompiled freestanding wasm32 runtime static archives (`.a`), tool caching
// keyed by (toolId, abiVersion, sha256), per-job mutable state isolation,
// strict bounds, cancellation, stale-edit rejection, timeout, disposal,
// validation, and granular stage timings.
import {
  assetKindOf,
  cacheKeyOf,
  hasArMagic,
  hasWasmMagic,
  parseBrowserLlvmManifest,
  sha256Hex,
  type BrowserLlvmManifest,
  type BrowserLlvmManifestAsset,
  type PinnedToolAsset,
  type PinnedToolKind,
  type WasmToolId,
} from "./wasm-export-manifest.ts";

export {
  assetKindOf,
  cacheKeyOf,
  hasArMagic,
  hasWasmMagic,
  parseBrowserLlvmManifest,
  sha256Hex,
  type BrowserLlvmManifest,
  type BrowserLlvmManifestAsset,
  type PinnedToolAsset,
  type PinnedToolKind,
  type WasmToolId,
};

export interface WasmExportTimings {
  readonly frontendMs: number;
  readonly toolLoadMs: number;
  readonly codegenMs: number;
  readonly linkMs: number;
  readonly validateMs: number;
  readonly instantiateMs: number;
  readonly wasmBytes: number;
  readonly networkTransferBytes: number;
  readonly fromCache: boolean;
}

export interface WasmExportDiagnostic {
  readonly code: string;
  readonly severity: "error" | "warning" | "info";
  readonly message: string;
  readonly at: string;
  readonly start: number;
  readonly end: number;
  readonly hints: ReadonlyArray<string>;
  readonly fixes: ReadonlyArray<never>;
  readonly related: ReadonlyArray<never>;
}

export interface WasmExportOutcome {
  readonly status: "ready" | "error" | "cancelled" | "stale";
  readonly revision: number;
  readonly wasmBytes?: Uint8Array;
  readonly llvmIr?: string;
  readonly exports: ReadonlyArray<string>;
  readonly imports: ReadonlyArray<string>;
  readonly timings: WasmExportTimings;
  readonly diagnostics: ReadonlyArray<WasmExportDiagnostic>;
  readonly error: string;
}

export interface WasmToolAdapter {
  /** Lowers a typed browser build request into verified LLVM IR (`ir-only`). */
  emitLlvmIr(
    source: string,
    profile: "debug" | "release",
    modules: ReadonlyMap<WasmToolId, WebAssembly.Module>,
    signal: AbortSignal,
  ): Promise<{ readonly llvmIr: string; readonly exports: ReadonlyArray<string>; readonly frontendMs: number }>;

  /** Runs pinned LLVM/LLD Wasm tools (+ optional precompiled runtime `.a` archives) to emit core `module.wasm`. */
  compileAndLink(
    llvmIr: string,
    exports: ReadonlyArray<string>,
    profile: "debug" | "release",
    modules: ReadonlyMap<WasmToolId, WebAssembly.Module>,
    signal: AbortSignal,
    archives?: ReadonlyMap<WasmToolId, Uint8Array>,
  ): Promise<{ readonly wasmBytes: Uint8Array; readonly codegenMs: number; readonly linkMs: number }>;
}

export interface CacheBacking {
  match(key: string): Promise<Uint8Array | undefined>;
  put(key: string, bytes: Uint8Array): Promise<void>;
}

export interface PipelineOptions {
  readonly assets: ReadonlyArray<PinnedToolAsset>;
  readonly adapter: WasmToolAdapter;
  readonly fetcher?: (
    url: string,
    signal: AbortSignal,
  ) => Promise<{ readonly ok: boolean; readonly status: number; readonly bytes: Uint8Array }>;
  readonly persistentCache?: CacheBacking;
  readonly timeoutMs?: number;
  readonly maxOutputBytes?: number;
  readonly now?: () => number;
}

export const DEFAULT_MAX_OUTPUT_BYTES = 16 * 1024 * 1024;
export const DEFAULT_TIMEOUT_MS = 15_000;

const emptyTimings = (): WasmExportTimings => ({
  frontendMs: 0,
  toolLoadMs: 0,
  codegenMs: 0,
  linkMs: 0,
  validateMs: 0,
  instantiateMs: 0,
  wasmBytes: 0,
  networkTransferBytes: 0,
  fromCache: false,
});

const defaultFetcher = async (
  url: string,
  signal: AbortSignal,
): Promise<{ readonly ok: boolean; readonly status: number; readonly bytes: Uint8Array }> => {
  const response = await fetch(url, { signal, credentials: "omit" });
  const bytes = response.ok ? new Uint8Array(await response.arrayBuffer()) : new Uint8Array(0);
  return { ok: response.ok, status: response.status, bytes };
};

export const browserCacheStorageBacking = (cacheName = "flick-wasm-tools-v1"): CacheBacking | undefined => {
  if (typeof caches === "undefined") return undefined;
  return {
    async match(key: string): Promise<Uint8Array | undefined> {
      try {
        const cache = await caches.open(cacheName);
        const res = await cache.match(`https://flick-tools.local/${encodeURIComponent(key)}`);
        if (!res) return undefined;
        return new Uint8Array(await res.arrayBuffer());
      } catch {
        return undefined;
      }
    },
    async put(key: string, bytes: Uint8Array): Promise<void> {
      try {
        const cache = await caches.open(cacheName);
        const copy = new Uint8Array(bytes.byteLength);
        copy.set(bytes);
        await cache.put(
          `https://flick-tools.local/${encodeURIComponent(key)}`,
          new Response(copy.buffer, { headers: { "content-type": "application/octet-stream" } }),
        );
      } catch {
        // Private browsing or quota errors keep execution working via in-memory cache.
      }
    },
  };
};

export class WasmExportPipeline {
  private readonly assets: ReadonlyArray<PinnedToolAsset>;
  private readonly adapter: WasmToolAdapter;
  private readonly fetcher: NonNullable<PipelineOptions["fetcher"]>;
  private readonly persistentCache?: CacheBacking;
  private readonly timeoutMs: number;
  private readonly maxOutputBytes: number;
  private readonly now: () => number;

  private readonly compiledModules = new Map<string, WebAssembly.Module>();
  private readonly loadedArchives = new Map<string, Uint8Array>();
  private latestRevision = 0;
  private activeJob: { readonly revision: number; readonly controller: AbortController } | undefined;
  private disposed = false;

  constructor(options: PipelineOptions) {
    this.assets = options.assets;
    this.adapter = options.adapter;
    this.fetcher = options.fetcher ?? defaultFetcher;
    this.persistentCache = options.persistentCache;
    this.timeoutMs = options.timeoutMs ?? DEFAULT_TIMEOUT_MS;
    this.maxOutputBytes = options.maxOutputBytes ?? DEFAULT_MAX_OUTPUT_BYTES;
    this.now = options.now ?? (() => performance.now());
  }

  public cancel(revision?: number): void {
    if (!this.activeJob) return;
    if (revision !== undefined && this.activeJob.revision !== revision) return;
    this.activeJob.controller.abort(new Error("Build Wasm cancelled"));
    this.activeJob = undefined;
  }

  public dispose(): void {
    this.disposed = true;
    this.cancel();
    this.compiledModules.clear();
    this.loadedArchives.clear();
  }

  public cachedToolKeys(): ReadonlyArray<string> {
    return [...this.compiledModules.keys(), ...this.loadedArchives.keys()];
  }

  private async loadPinnedTools(
    signal: AbortSignal,
  ): Promise<{
    readonly modules: Map<WasmToolId, WebAssembly.Module>;
    readonly archives: Map<WasmToolId, Uint8Array>;
    readonly toolLoadMs: number;
    readonly networkTransferBytes: number;
    readonly fromCache: boolean;
  }> {
    const start = this.now();
    const modules = new Map<WasmToolId, WebAssembly.Module>();
    const archives = new Map<WasmToolId, Uint8Array>();
    let networkTransferBytes = 0;
    let allCached = this.assets.length > 0;

    for (const asset of this.assets) {
      if (signal.aborted) throw new Error("Build Wasm cancelled");
      const key = cacheKeyOf(asset);
      const kind = assetKindOf(asset);

      if (kind === "static-archive") {
        const memArchive = this.loadedArchives.get(key);
        if (memArchive) {
          archives.set(asset.toolId, memArchive);
          continue;
        }
      } else {
        const memCached = this.compiledModules.get(key);
        if (memCached) {
          modules.set(asset.toolId, memCached);
          continue;
        }
      }

      let bytes = this.persistentCache ? await this.persistentCache.match(key) : undefined;
      if (bytes !== undefined) {
        const digest = await sha256Hex(bytes);
        if (digest !== asset.sha256 || bytes.byteLength > asset.maxBytes) {
          bytes = undefined;
        }
      }
      if (bytes === undefined) {
        allCached = false;
        const fetched = await this.fetcher(asset.url, signal);
        if (!fetched.ok) {
          throw new Error(`Failed to fetch pinned tool ${asset.toolId} (HTTP ${fetched.status})`);
        }
        bytes = fetched.bytes;
        networkTransferBytes += bytes.byteLength;
        if (bytes.byteLength > asset.maxBytes) {
          throw new Error(
            `Pinned tool ${asset.toolId} exceeds size bound (${bytes.byteLength} > ${asset.maxBytes} bytes)`,
          );
        }
        const digest = await sha256Hex(bytes);
        if (digest !== asset.sha256) {
          throw new Error(
            `SHA-256 mismatch for pinned tool ${asset.toolId}: expected ${asset.sha256}, got ${digest}`,
          );
        }
        if (this.persistentCache) {
          await this.persistentCache.put(key, bytes);
        }
      }

      if (kind === "static-archive") {
        if (!hasArMagic(bytes)) {
          throw new Error(`Pinned runtime archive ${asset.toolId} is not a valid ar static archive`);
        }
        const frozen = bytes.slice();
        this.loadedArchives.set(key, frozen);
        archives.set(asset.toolId, frozen);
      } else {
        if (!hasWasmMagic(bytes)) {
          throw new Error(`Pinned tool ${asset.toolId} is not a valid WebAssembly binary`);
        }
        const mod = await WebAssembly.compile(bytes as BufferSource);
        this.compiledModules.set(key, mod);
        modules.set(asset.toolId, mod);
      }
    }

    return {
      modules,
      archives,
      toolLoadMs: Math.max(0, this.now() - start),
      networkTransferBytes,
      fromCache: allCached,
    };
  }

  public async build(
    source: string,
    profile: "debug" | "release",
    revision: number,
  ): Promise<WasmExportOutcome> {
    if (this.disposed) {
      return {
        status: "error",
        revision,
        exports: [],
        imports: [],
        timings: emptyTimings(),
        diagnostics: [],
        error: "Wasm export pipeline was disposed",
      };
    }
    if (revision < this.latestRevision) {
      return {
        status: "stale",
        revision,
        exports: [],
        imports: [],
        timings: emptyTimings(),
        diagnostics: [],
        error: "",
      };
    }
    this.latestRevision = revision;
    this.cancel();

    const controller = new AbortController();
    this.activeJob = { revision, controller };
    const timer = setTimeout(() => {
      controller.abort(new Error(`Build Wasm timed out after ${this.timeoutMs} ms`));
    }, this.timeoutMs);

    try {
      const loaded = await this.loadPinnedTools(controller.signal);
      if (this.isSuperseded(revision, controller.signal)) {
        return this.abortedOutcome(revision, controller.signal);
      }

      const irOut = await this.adapter.emitLlvmIr(source, profile, loaded.modules, controller.signal);
      if (this.isSuperseded(revision, controller.signal)) {
        return this.abortedOutcome(revision, controller.signal);
      }

      const linked = await this.adapter.compileAndLink(
        irOut.llvmIr,
        irOut.exports,
        profile,
        loaded.modules,
        controller.signal,
        loaded.archives,
      );
      if (this.isSuperseded(revision, controller.signal)) {
        return this.abortedOutcome(revision, controller.signal);
      }

      if (linked.wasmBytes.byteLength > this.maxOutputBytes) {
        throw new Error(
          `Compiled Wasm module exceeds browser limit (${linked.wasmBytes.byteLength} > ${this.maxOutputBytes} bytes)`,
        );
      }
      if (!hasWasmMagic(linked.wasmBytes)) {
        throw new Error("Compiled Wasm artifact is missing WebAssembly binary header");
      }

      const validateStart = this.now();
      if (!WebAssembly.validate(linked.wasmBytes as BufferSource)) {
        throw new Error("Compiled Wasm artifact failed WebAssembly.validate()");
      }
      const mod = new WebAssembly.Module(linked.wasmBytes as BufferSource);
      const validateMs = Math.max(0, this.now() - validateStart);

      const exports = WebAssembly.Module.exports(mod).map((e) => e.name);
      const imports = WebAssembly.Module.imports(mod).map((i) => `${i.module}.${i.name}`);

      return {
        status: "ready",
        revision,
        wasmBytes: linked.wasmBytes,
        llvmIr: irOut.llvmIr,
        exports,
        imports,
        timings: {
          frontendMs: irOut.frontendMs,
          toolLoadMs: loaded.toolLoadMs,
          codegenMs: linked.codegenMs,
          linkMs: linked.linkMs,
          validateMs,
          instantiateMs: 0,
          wasmBytes: linked.wasmBytes.byteLength,
          networkTransferBytes: loaded.networkTransferBytes,
          fromCache: loaded.fromCache,
        },
        diagnostics: [],
        error: "",
      };
    } catch (error) {
      if (controller.signal.aborted && revision === this.latestRevision) {
        const reason = controller.signal.reason;
        const msg = reason instanceof Error ? reason.message : String(reason ?? "Build Wasm cancelled");
        if (msg.includes("timed out")) {
          return {
            status: "error",
            revision,
            exports: [],
            imports: [],
            timings: emptyTimings(),
            diagnostics: [],
            error: msg,
          };
        }
        return {
          status: "cancelled",
          revision,
          exports: [],
          imports: [],
          timings: emptyTimings(),
          diagnostics: [],
          error: "",
        };
      }
      if (revision < this.latestRevision) {
        return {
          status: "stale",
          revision,
          exports: [],
          imports: [],
          timings: emptyTimings(),
          diagnostics: [],
          error: "",
        };
      }
      const message = error instanceof Error ? error.message : String(error);
      return {
        status: "error",
        revision,
        exports: [],
        imports: [],
        timings: emptyTimings(),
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
      };
    } finally {
      clearTimeout(timer);
      if (this.activeJob?.controller === controller) {
        this.activeJob = undefined;
      }
    }
  }

  private isSuperseded(revision: number, signal: AbortSignal): boolean {
    return this.disposed || revision < this.latestRevision || signal.aborted;
  }

  private abortedOutcome(revision: number, signal: AbortSignal): WasmExportOutcome {
    const isStale = revision < this.latestRevision;
    return {
      status: isStale ? "stale" : "cancelled",
      revision,
      exports: [],
      imports: [],
      timings: emptyTimings(),
      diagnostics: [],
      error: signal.reason instanceof Error && !isStale ? signal.reason.message : "",
    };
  }
}

/** Explicit separate execution helper under preview policy (never auto-run). */
export const runValidatedWasmExport = async (
  wasmBytes: Uint8Array,
  exportName: string,
  args: ReadonlyArray<number>,
): Promise<{ readonly value: number; readonly instantiateMs: number }> => {
  const t0 = performance.now();
  const { instance } = await WebAssembly.instantiate(wasmBytes as BufferSource, {});
  const instantiateMs = Math.max(0, performance.now() - t0);
  const fn = instance.exports[exportName];
  if (typeof fn !== "function") {
    throw new Error(`Exported Wasm function \`${exportName}\` not found`);
  }
  const result = (fn as (...params: ReadonlyArray<number>) => unknown)(...args);
  return { value: Number(result), instantiateMs };
};
