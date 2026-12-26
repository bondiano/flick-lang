// Dedicated isolated Web Worker for deliberate "Build Wasm" exports (#2538).
// Never spawned on page load, editor typing, JS emit, or VM REPL sessions.
import {
  WasmExportPipeline,
  browserCacheStorageBacking,
  type PinnedToolAsset,
  type WasmExportOutcome,
  type WasmToolAdapter,
} from "./wasm-export-pipeline.ts";

export type WasmExportWorkerRequest =
  | {
      readonly action: "configure";
      readonly assets: ReadonlyArray<PinnedToolAsset>;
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

const unavailableBrowserLlvmAdapter: WasmToolAdapter = {
  async emitLlvmIr() {
    throw new Error(
      "Browser LLVM wasm32 toolchain assets (#2536) are not configured on this host; existing JS emit and VM REPL remain available",
    );
  },
  async compileAndLink() {
    throw new Error(
      "Browser LLVM wasm32 toolchain assets (#2536) are not configured on this host",
    );
  },
};

let pipeline: WasmExportPipeline | undefined;

const ensurePipeline = (assets: ReadonlyArray<PinnedToolAsset> = []): WasmExportPipeline => {
  pipeline ??= new WasmExportPipeline({
    assets,
    adapter: unavailableBrowserLlvmAdapter,
    persistentCache: browserCacheStorageBacking(),
  });
  return pipeline;
};

self.addEventListener("message", async (event: MessageEvent<WasmExportWorkerRequest>) => {
  const msg = event.data;
  if (msg.action === "configure") {
    pipeline?.dispose();
    pipeline = new WasmExportPipeline({
      assets: msg.assets,
      adapter: unavailableBrowserLlvmAdapter,
      persistentCache: browserCacheStorageBacking(),
    });
    return;
  }
  if (msg.action === "cancel") {
    pipeline?.cancel(msg.revision);
    return;
  }
  if (msg.action === "dispose") {
    pipeline?.dispose();
    pipeline = undefined;
    return;
  }
  const active = ensurePipeline();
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
});
