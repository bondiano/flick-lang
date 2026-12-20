// Dedicated isolated Web Worker hosting the official `flick/js` WASM component.
// Loads `component.wasm` and its pinned `backend.json` lazily on the first emit
// request, verifies the SHA-256 before instantiation, and grants no authority
// beyond verified declared `inputs.read`.
import {
  BackendComponent,
  base64ToBytes,
  bytesToBase64,
  type BackendDiagnostic,
  type BackendPin,
  type BuildRequest,
  type BuildResult,
  type CompiledJsRequest,
  type Descriptor,
  type PhraseRequest,
} from "./backend-component.ts";

const textDecoder = new TextDecoder("utf-8", { fatal: true });

export type BackendWorkerRequest =
  | {
      readonly action: "attach_port";
      readonly id: number;
      readonly pinUrl?: string;
      readonly wasmUrl?: string;
    }
  | {
      readonly action: "configure";
      readonly id: number;
      readonly pinUrl: string;
      readonly wasmUrl: string;
    }
  | {
      readonly action?: "build";
      readonly id: number;
      readonly pin: BackendPin;
      readonly request: Omit<BuildRequest, "program"> & { readonly program: ReadonlyArray<number> };
      readonly blob: ArrayBuffer;
      readonly programRange: readonly [number, number];
      readonly inputRanges: Readonly<Record<string, readonly [number, number]>>;
    }
  | {
      readonly action: "build_b64";
      readonly id: number;
      readonly pin: BackendPin;
      readonly request: Omit<BuildRequest, "program"> & { readonly program: ReadonlyArray<number> };
      readonly program_b64: string;
      readonly inputs: Readonly<Record<string, string>>;
    }
  | {
      readonly action: "emit_phrase";
      readonly id: number;
      readonly request: CompiledJsRequest;
    };

export interface EmittedPhraseChunk {
  readonly module: string;
  readonly path: string;
  readonly code: string;
  readonly imports: ReadonlyArray<string>;
  readonly entry_symbol: string | null;
  readonly builtins: Readonly<Record<string, string>>;
}

export type BackendWorkerPayload =
  | {
      readonly status: "ok";
      readonly descriptor: Descriptor;
      readonly result: Omit<BuildResult, "artifacts"> & {
        readonly artifacts: ReadonlyArray<Omit<BuildResult["artifacts"][number], "bytes"> & { readonly bytes: ReadonlyArray<number> }>;
      };
      readonly artifact_ranges?: ReadonlyArray<readonly [number, number]>;
      readonly artifact_bytes_b64?: ReadonlyArray<string>;
    }
  | {
      readonly status: "phrase_ok";
      readonly chunk: EmittedPhraseChunk;
    }
  | {
      readonly status: "err";
      readonly descriptor: Descriptor;
      readonly diagnostics: ReadonlyArray<BackendDiagnostic>;
    }
  | {
      readonly status: "transport_error";
      readonly message: string;
    };

export type BackendWorkerReply =
  | { readonly id: number; readonly payload: BackendWorkerPayload; readonly blob?: ArrayBuffer }
  | { readonly id: number; readonly error: string };

let loaded: Promise<BackendComponent> | undefined;
let pinAssetUrl: string | URL = new URL("./wasm/backend.json", import.meta.url);
let wasmAssetUrl: string | URL = new URL("./wasm/component.wasm", import.meta.url);

const assetStatusDetail = (label: string, status: number): string =>
  status === 404
    ? `Failed to fetch ${label} (HTTP 404: the site was updated while this tab was open; reload the page to continue)`
    : `Failed to fetch ${label} (HTTP ${status})`;

const loadComponent = async (): Promise<BackendComponent> => {
  const [pinResponse, wasmResponse] = await Promise.all([
    fetch(pinAssetUrl),
    fetch(wasmAssetUrl),
  ]);
  if (!pinResponse.ok) {
    throw new Error(assetStatusDetail("backend pin", pinResponse.status));
  }
  if (!wasmResponse.ok) {
    throw new Error(assetStatusDetail("backend component", wasmResponse.status));
  }
  const pin = (await pinResponse.json()) as BackendPin;
  const bytes = new Uint8Array(await wasmResponse.arrayBuffer());
  return BackendComponent.load(bytes, pin);
};

const component = async (): Promise<BackendComponent> => {
  const current = loaded ??= loadComponent();
  try {
    return await current;
  } catch (error) {
    if (loaded === current) loaded = undefined;
    throw error;
  }
};

const sliceBlob = (blob: ArrayBuffer, range: readonly [number, number], label: string): Uint8Array => {
  const [start, len] = range;
  if (start < 0 || len < 0 || start + len > blob.byteLength) {
    throw new Error(`Prepared ${label} range [${start}, ${len}] exceeds blob length ${blob.byteLength}`);
  }
  return new Uint8Array(blob, start, len);
};

type Responder = (reply: BackendWorkerReply, transfer?: Array<Transferable>) => void;

const selfRespond: Responder = (reply, transfer) => {
  if (transfer !== undefined) postMessage(reply, { transfer });
  else postMessage(reply);
};

let activeRespond: Responder = selfRespond;

const reportFatal = (error: unknown): void => {
  const message = error instanceof Error ? error.message : String(error);
  try {
    activeRespond({ id: 0, error: message || "Backend component worker failed" });
  } catch {
    // channel already closed
  }
};

self.addEventListener("error", (event: ErrorEvent) => {
  const message = event.error instanceof Error ? event.error.message : event.message;
  if (message) reportFatal(message);
});

self.addEventListener("unhandledrejection", (event: PromiseRejectionEvent) => {
  reportFatal(event.reason);
});

const handleMessage = async (message: BackendWorkerRequest, respond: Responder): Promise<void> => {
  if (message.action === "attach_port") return;
  if (message.action === "configure") {
    pinAssetUrl = message.pinUrl;
    wasmAssetUrl = message.wasmUrl;
    loaded = undefined;
    return;
  }
  try {
    const backend = await component();
    if (message.action === "emit_phrase") {
      const req = message.request;
      const phraseRequest: PhraseRequest = {
        backend: req.backend,
        phrase_id: req.phrase_id,
        module: req.module,
        kind: req.kind,
        entry: req.entry,
        is_task: req.is_task,
        show_entry: req.show_entry,
        exports: req.exports,
        program: base64ToBytes(req.program_b64),
        prior_phrases: req.prior_phrases.map((prior) => ({
          id: prior.id,
          module: prior.module,
          exports: prior.exports,
          artifact_path: prior.artifact_path,
          interface: new Uint8Array(0),
        })),
        options: req.options,
      };
      const emitted = await backend.emitPhrase(phraseRequest);
      if (!emitted.ok) {
        respond({
          id: message.id,
          payload: {
            status: "err",
            descriptor: backend.descriptor,
            diagnostics: emitted.diagnostics,
          },
        });
        return;
      }
      if (emitted.value.diagnostics.some((d) => d.severity === "Error")) {
        respond({
          id: message.id,
          payload: {
            status: "err",
            descriptor: backend.descriptor,
            diagnostics: emitted.value.diagnostics,
          },
        });
        return;
      }
      let code = "";
      let foundEntry = false;
      const builtins: Record<string, string> = {};
      for (const artifact of emitted.value.artifacts) {
        if (artifact.path === emitted.value.entry_artifact) {
          code = textDecoder.decode(artifact.bytes);
          foundEntry = true;
        } else if (artifact.kind === "Source") {
          builtins[artifact.path] = textDecoder.decode(artifact.bytes);
        }
      }
      if (!foundEntry) {
        respond({
          id: message.id,
          payload: {
            status: "transport_error",
            message: `Phrase output entry artifact \`${emitted.value.entry_artifact}\` missing`,
          },
        });
        return;
      }
      respond({
        id: message.id,
        payload: {
          status: "phrase_ok",
          chunk: {
            module: req.module,
            path: emitted.value.entry_artifact,
            code,
            imports: [],
            entry_symbol: emitted.value.entry_symbol,
            builtins,
          },
        },
      });
      return;
    }

    if (message.action === "build_b64") {
      const request: BuildRequest = {
        ...message.request,
        program: base64ToBytes(message.program_b64),
      };
      const inputs = new Map<string, Uint8Array>();
      for (const [id, b64] of Object.entries(message.inputs)) {
        inputs.set(id, base64ToBytes(b64));
      }
      const checked = await backend.checkTarget(request, inputs);
      if (!checked.ok) {
        respond({
          id: message.id,
          payload: {
            status: "err",
            descriptor: backend.descriptor,
            diagnostics: checked.diagnostics,
          },
        });
        return;
      }
      const generated = await backend.generate(request, inputs);
      if (!generated.ok) {
        respond({
          id: message.id,
          payload: {
            status: "err",
            descriptor: backend.descriptor,
            diagnostics: generated.diagnostics,
          },
        });
        return;
      }
      const artifacts = generated.value.artifacts;
      const artifactBytes = artifacts.map((artifact) => bytesToBase64(artifact.bytes));
      const wireResult = {
        ...generated.value,
        artifacts: artifacts.map((artifact) => ({
          id: artifact.id,
          path: artifact.path,
          kind: artifact.kind,
          bytes: [],
        })),
      };
      respond({
        id: message.id,
        payload: {
          status: "ok",
          descriptor: backend.descriptor,
          result: wireResult,
          artifact_bytes_b64: artifactBytes,
        },
      });
      return;
    }

    const request: BuildRequest = {
      ...message.request,
      program: sliceBlob(message.blob, message.programRange, "program"),
    };
    const inputs = new Map<string, Uint8Array>();
    for (const [id, range] of Object.entries(message.inputRanges)) {
      inputs.set(id, sliceBlob(message.blob, range, `input \`${id}\``));
    }
    const checked = await backend.checkTarget(request, inputs);
    if (!checked.ok) {
      respond({
        id: message.id,
        payload: {
          status: "err",
          descriptor: backend.descriptor,
          diagnostics: checked.diagnostics,
        },
      });
      return;
    }
    const generated = await backend.generate(request, inputs);
    if (!generated.ok) {
      respond({
        id: message.id,
        payload: {
          status: "err",
          descriptor: backend.descriptor,
          diagnostics: generated.diagnostics,
        },
      });
      return;
    }
    const artifacts = generated.value.artifacts;
    let total = 0;
    for (const artifact of artifacts) total += artifact.bytes.byteLength;
    const outBlob = new Uint8Array(total);
    const artifactRanges: Array<readonly [number, number]> = [];
    let offset = 0;
    for (const artifact of artifacts) {
      const len = artifact.bytes.byteLength;
      outBlob.set(artifact.bytes, offset);
      artifactRanges.push([offset, len]);
      offset += len;
    }
    const wireResult = {
      ...generated.value,
      artifacts: artifacts.map((artifact) => ({
        id: artifact.id,
        path: artifact.path,
        kind: artifact.kind,
        bytes: [],
      })),
    };
    respond(
      {
        id: message.id,
        payload: {
          status: "ok",
          descriptor: backend.descriptor,
          result: wireResult,
          artifact_ranges: artifactRanges,
        },
        blob: outBlob.buffer,
      },
      [outBlob.buffer],
    );
  } catch (error) {
    respond({
      id: message.id,
      payload: {
        status: "transport_error",
        message: error instanceof Error ? error.message : String(error),
      },
    });
  }
};

onmessage = (event: MessageEvent<BackendWorkerRequest>) => {
  const message = event.data;
  if (message.action === "attach_port") {
    if (message.pinUrl !== undefined && message.wasmUrl !== undefined) {
      pinAssetUrl = message.pinUrl;
      wasmAssetUrl = message.wasmUrl;
      loaded = undefined;
    }
    const port = event.ports[0];
    if (port === undefined) return;
    const portRespond: Responder = (reply, transfer) => {
      if (transfer !== undefined) port.postMessage(reply, transfer);
      else port.postMessage(reply);
    };
    activeRespond = portRespond;
    port.onmessage = (portEvent: MessageEvent<BackendWorkerRequest>) => {
      void handleMessage(portEvent.data, portRespond);
    };
    port.onmessageerror = () => {
      portRespond({ id: 0, error: "The backend worker received an unreadable message" });
    };
    port.start();
    return;
  }
  activeRespond = selfRespond;
  void handleMessage(message, selfRespond);
};

onmessageerror = () => {
  activeRespond({ id: 0, error: "The backend worker received an unreadable message" });
};
