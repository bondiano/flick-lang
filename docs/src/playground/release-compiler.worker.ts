// Lazy persistent worker for the latest tagged release browser compiler.
// Loads `/compiler/release/manifest.json` + its wasm-bindgen JS glue and WASM
// only when the visitor switches the compiler channel from `main` to release.
import type { BackendPin, BuildRequest } from "./backend-component.ts";
import type { BackendWorkerPayload, BackendWorkerReply, BackendWorkerRequest } from "./backend.worker.ts";
import type {
  BackendPortRequest,
  CompiledExercise,
  Completion,
  DefinitionTarget,
  Generated,
  HostControlMessage,
  Hover,
  InlayHint,
  Reply,
  Request,
  Result,
  TestEntry,
  VmBuilt,
} from "./compiler.worker.ts";
import type { Action, Signature, Tokens } from "./ide-worker.ts";
import { diagnostics, type DiagnosticEvent } from "./diagnostics.ts";

interface ReleaseManifest {
  readonly tag: string;
  readonly version: string;
  readonly protocol: "b64" | "blob";
  readonly wasm: string;
  readonly glue: string;
  readonly backendWasm: string;
  readonly backendPin: string;
}

interface ReleaseSession {
  select_packages?(names: Array<string>): Array<string>;
  update(source: string): string;
  prepare_emit(profile: string, include_declarations: boolean): string;
  take_prepared_blob?(): Uint8Array;
  finish_emit?(profile: string, include_declarations: boolean, result_json: string): string;
  finish_emit_with_bytes?(
    profile: string,
    include_declarations: boolean,
    result_json: string,
    reply_blob: Uint8Array,
  ): string;
  build_vm?(profile: string, mode: string): string;
  take_prepared_vm_blob?(): Uint8Array;
  hover(at: number): string;
  hover_with_budget?(at: number, max_steps: number): string;
  definition?(at: number): string;
  complete(at: number, dotted: boolean): string;
  semantic_tokens?(): string;
  inlay_hints?(): string;
  signature_help?(at: number): string;
  code_actions?(from: number, to: number): string;
  format(source: string): string;
}

interface ReleaseModule {
  readonly default: (input: { readonly module_or_path: string }) => Promise<unknown>;
  readonly Session: new () => ReleaseSession;
  readonly compiler_version: () => string;
  readonly offered_packages?: (target: string) => Array<string>;
}

interface Emitted {
  readonly js: string | null;
  readonly dts: string | null;
  readonly declarations?: Record<string, string>;
  readonly declaration_entry?: string;
  readonly files: Record<string, string> | null;
  readonly entry: string | null;
  readonly tests: TestEntry | null;
  readonly diagnostics: Array<DiagnosticEvent>;
}

interface RawVmBuild {
  readonly ok: boolean;
  readonly module: string | null;
  readonly entry: string | null;
  readonly rootModule: string | null;
  readonly rootName: string | null;
  readonly mode: string;
  readonly diagnostics: Array<DiagnosticEvent>;
  readonly unsupportedReason: string | null;
}

type PrepareReply =
  | { readonly status: "done"; readonly emitted: Emitted }
  | {
      readonly status: "ready";
      readonly pin: BackendPin;
      readonly request: Omit<BuildRequest, "program"> & { readonly program: ReadonlyArray<number> };
      readonly program_b64?: string;
      readonly inputs?: Readonly<Record<string, string>>;
      readonly program_range?: readonly [number, number];
      readonly input_ranges?: Readonly<Record<string, readonly [number, number]>>;
    };

interface LoadedRelease {
  readonly manifest: ReleaseManifest;
  readonly mod: ReleaseModule;
  readonly version: string;
  readonly pinUrl: string;
  readonly wasmUrl: string;
}

interface BackendWorkerResponse {
  readonly payload: BackendWorkerPayload;
  readonly blob?: ArrayBuffer;
}

let loaded: Promise<LoadedRelease> | undefined;
let session: ReleaseSession | undefined;
let selected = "std";
let backendPort: MessagePort | undefined;
let backendPortSeq = 0;
let backendPortPending:
  | {
      readonly id: number;
      readonly promise: Promise<MessagePort>;
      readonly resolve: (port: MessagePort) => void;
      readonly reject: (error: Error) => void;
    }
  | undefined;
let backendSeq = 0;
const backendPending = new Map<
  number,
  { readonly resolve: (reply: BackendWorkerResponse) => void; readonly reject: (error: Error) => void }
>();

const basePrefix = (): string => {
  const envBase = (import.meta as { readonly env?: { readonly BASE_URL?: string } }).env?.BASE_URL ?? "/";
  return envBase.replace(/\/$/, "");
};

const releaseAssetUrl = (file: string): string =>
  new URL(`${basePrefix()}/compiler/release/${file}`, self.location.origin).href;

const initRelease = async (): Promise<LoadedRelease> => {
  const manifestUrl = releaseAssetUrl("manifest.json");
  const response = await fetch(manifestUrl);
  if (!response.ok) {
    throw new Error(`Failed to fetch release compiler manifest (${response.status})`);
  }
  const manifest = (await response.json()) as ReleaseManifest;
  const glueUrl = releaseAssetUrl(manifest.glue);
  const wasmUrl = releaseAssetUrl(manifest.wasm);
  const mod = (await import(/* @vite-ignore */ glueUrl)) as ReleaseModule;
  await mod.default({ module_or_path: wasmUrl });
  const version = mod.compiler_version();
  return {
    manifest,
    mod,
    version,
    pinUrl: releaseAssetUrl(manifest.backendPin),
    wasmUrl: releaseAssetUrl(manifest.backendWasm),
  };
};

const ensureLoaded = async (): Promise<LoadedRelease> => {
  const current = loaded ??= initRelease();
  try {
    return await current;
  } catch (error) {
    if (loaded === current) loaded = undefined;
    throw error;
  }
};

const resetBackendPort = (error: Error, expected?: MessagePort): void => {
  if (expected !== undefined && backendPort !== expected) return;
  if (backendPort !== undefined) {
    backendPort.close();
    backendPort = undefined;
  }
  if (backendPortPending !== undefined) {
    const pending = backendPortPending;
    backendPortPending = undefined;
    pending.reject(error);
  }
  for (const call of backendPending.values()) call.reject(error);
  backendPending.clear();
};

const attachBackendPort = (requestId: number, port: MessagePort | undefined): void => {
  if (backendPortPending === undefined || backendPortPending.id !== requestId) {
    port?.close();
    return;
  }
  const pending = backendPortPending;
  backendPortPending = undefined;
  if (port === undefined) {
    pending.reject(new Error("Release backend component worker channel was not provided"));
    return;
  }
  backendPort = port;
  port.onmessage = (event: MessageEvent<BackendWorkerReply>) => {
    if (backendPort !== port) return;
    const reply = event.data;
    if ("error" in reply) {
      resetBackendPort(new Error(reply.error), port);
      return;
    }
    const call = backendPending.get(reply.id);
    if (call !== undefined) {
      backendPending.delete(reply.id);
      call.resolve({ payload: reply.payload, blob: reply.blob });
    }
  };
  port.onmessageerror = () => {
    resetBackendPort(new Error("Release backend component worker returned an unreadable message"), port);
  };
  port.start();
  pending.resolve(port);
};

const getBackendPort = (release: LoadedRelease): Promise<MessagePort> => {
  if (backendPort !== undefined) return Promise.resolve(backendPort);
  if (backendPortPending !== undefined) return backendPortPending.promise;
  const id = ++backendPortSeq;
  const { promise, resolve, reject } = Promise.withResolvers<MessagePort>();
  backendPortPending = { id, promise, resolve, reject };
  postMessage({
    backendPortRequest: id,
    pinUrl: release.pinUrl,
    wasmUrl: release.wasmUrl,
  } satisfies BackendPortRequest);
  return promise;
};

const invokeBackendBlob = async (
  release: LoadedRelease,
  prepared: Extract<PrepareReply, { readonly status: "ready" }>,
  blob: Uint8Array,
): Promise<BackendWorkerResponse> => {
  const port = await getBackendPort(release);
  const id = ++backendSeq;
  const { promise, resolve, reject } = Promise.withResolvers<BackendWorkerResponse>();
  backendPending.set(id, { resolve, reject });
  const buf =
    blob.byteOffset === 0 && blob.byteLength === blob.buffer.byteLength
      ? (blob.buffer as ArrayBuffer)
      : blob.slice().buffer;
  const message: BackendWorkerRequest = {
    action: "build",
    id,
    pin: prepared.pin,
    request: prepared.request,
    blob: buf,
    programRange: prepared.program_range ?? [0, 0],
    inputRanges: prepared.input_ranges ?? {},
  };
  try {
    port.postMessage(message, [buf]);
  } catch (error) {
    resetBackendPort(error instanceof Error ? error : new Error(String(error)), port);
  }
  return promise;
};

const invokeBackendB64 = async (
  release: LoadedRelease,
  prepared: Extract<PrepareReply, { readonly status: "ready" }>,
): Promise<BackendWorkerResponse> => {
  const port = await getBackendPort(release);
  const id = ++backendSeq;
  const { promise, resolve, reject } = Promise.withResolvers<BackendWorkerResponse>();
  backendPending.set(id, { resolve, reject });
  const message: BackendWorkerRequest = {
    action: "build_b64",
    id,
    pin: prepared.pin,
    request: prepared.request,
    program_b64: prepared.program_b64 ?? "",
    inputs: prepared.inputs ?? {},
  };
  try {
    port.postMessage(message);
  } catch (error) {
    resetBackendPort(error instanceof Error ? error : new Error(String(error)), port);
  }
  return promise;
};

const select = (release: LoadedRelease, packages: ReadonlyArray<string> = ["std"]): ReleaseSession => {
  session ??= new release.mod.Session();
  const key = packages.join(",");
  if (key !== selected && typeof session.select_packages === "function") {
    session.select_packages([...packages]);
    selected = key;
  }
  return session;
};

const analysed = (release: LoadedRelease, source: string, packages?: ReadonlyArray<string>): Array<DiagnosticEvent> =>
  JSON.parse(select(release, packages).update(source)) as Array<DiagnosticEvent>;

const emitted = async (
  release: LoadedRelease,
  source: string,
  packages: ReadonlyArray<string> | undefined,
  profile: string,
  declarations = false,
): Promise<Emitted> => {
  analysed(release, source, packages);
  const current = session as ReleaseSession;
  const prepared = JSON.parse(current.prepare_emit(profile, declarations)) as PrepareReply;
  if (prepared.status === "done") return prepared.emitted;

  if (release.manifest.protocol === "blob" && current.take_prepared_blob && current.finish_emit_with_bytes) {
    const preparedBlob = current.take_prepared_blob();
    let payload: BackendWorkerPayload;
    let replyBlob: Uint8Array;
    try {
      const reply = await invokeBackendBlob(release, prepared, preparedBlob);
      payload = reply.payload;
      replyBlob = reply.blob !== undefined ? new Uint8Array(reply.blob) : new Uint8Array(0);
    } catch (error) {
      payload = {
        status: "transport_error",
        message: error instanceof Error ? error.message : String(error),
      };
      replyBlob = new Uint8Array(0);
    }
    return JSON.parse(
      current.finish_emit_with_bytes(profile, declarations, JSON.stringify(payload), replyBlob),
    ) as Emitted;
  }

  let payload: BackendWorkerPayload;
  try {
    const reply = await invokeBackendB64(release, prepared);
    payload = reply.payload;
  } catch (error) {
    payload = {
      status: "transport_error",
      message: error instanceof Error ? error.message : String(error),
    };
  }
  if (!current.finish_emit) {
    throw new Error(`Release compiler ${release.manifest.tag} does not expose finish_emit`);
  }
  return JSON.parse(current.finish_emit(profile, declarations, JSON.stringify(payload))) as Emitted;
};

const generated = async (
  release: LoadedRelease,
  source: string,
  packages: ReadonlyArray<string> | undefined,
  profile: string,
  declarations = false,
): Promise<Generated | CompiledExercise> => {
  const result = await emitted(release, source, packages, profile, declarations);
  const out: Generated = {
    code: result.js ?? "",
    dts: result.dts ?? "",
    declarations: result.declarations,
    declarationEntry: result.declaration_entry,
    diagnostics: diagnostics(source, result.diagnostics),
  };
  return declarations
    ? { ...out, built: { files: result.files, entry: result.entry, tests: result.tests, diagnostics: out.diagnostics } }
    : out;
};

onmessage = async (event: MessageEvent<Request | HostControlMessage>) => {
  const data = event.data;
  if ("backendPortReady" in data) {
    attachBackendPort(data.backendPortReady, event.ports[0]);
    return;
  }
  if ("backendPortError" in data) {
    resetBackendPort(new Error(data.backendPortError));
    return;
  }
  const request = data;
  try {
    const release = await ensureLoaded();
    let result: Result;
    switch (request.action) {
      case "load":
        result = release.version;
        break;
      case "offered":
        result = typeof release.mod.offered_packages === "function" ? release.mod.offered_packages("js") : [];
        break;
      case "check":
        result = diagnostics(request.source, analysed(release, request.source, request.packages));
        break;
      case "compile":
        result = await generated(release, request.source, request.packages, request.profile, request.declarations);
        break;
      case "build": {
        const built = await emitted(release, request.source, request.packages, request.profile);
        result = {
          files: built.files,
          entry: built.entry,
          tests: built.tests,
          diagnostics: diagnostics(request.source, built.diagnostics),
        };
        break;
      }
      case "build_vm": {
        analysed(release, request.source, request.packages);
        const current = session as ReleaseSession;
        if (typeof current.build_vm !== "function" || typeof current.take_prepared_vm_blob !== "function") {
          result = {
            ok: false,
            module: null,
            entry: null,
            rootModule: null,
            rootName: null,
            mode: request.mode,
            diagnostics: [],
            unsupportedReason: `Flick ${release.manifest.tag} does not support whole-program Flick VM execution in the playground. Switch Compiler to main or Engine to JS.`,
          } satisfies VmBuilt;
          break;
        }
        const raw = JSON.parse(current.build_vm(request.profile, request.mode)) as RawVmBuild;
        const diags = diagnostics(request.source, raw.diagnostics);
        if (raw.ok) {
          const bytes = current.take_prepared_vm_blob();
          const buf =
            bytes.byteOffset === 0 && bytes.byteLength === bytes.buffer.byteLength
              ? (bytes.buffer as ArrayBuffer)
              : bytes.slice().buffer;
          const vmBuilt: VmBuilt = {
            ok: true,
            module: raw.module,
            entry: raw.entry,
            rootModule: raw.rootModule,
            rootName: raw.rootName,
            mode: raw.mode === "tests" ? "tests" : "main",
            diagnostics: diags,
            unsupportedReason: null,
            blob: buf,
          };
          postMessage({ id: request.id, result: vmBuilt } satisfies Reply, { transfer: [buf] });
          return;
        }
        result = {
          ok: false,
          module: raw.module,
          entry: raw.entry,
          rootModule: raw.rootModule,
          rootName: raw.rootName,
          mode: raw.mode === "tests" ? "tests" : "main",
          diagnostics: diags,
          unsupportedReason: raw.unsupportedReason,
        } satisfies VmBuilt;
        break;
      }
      case "hover": {
        analysed(release, request.source, request.packages);
        const current = session as ReleaseSession;
        const raw =
          request.maxSteps !== undefined && typeof current.hover_with_budget === "function"
            ? current.hover_with_budget(request.at, request.maxSteps)
            : current.hover(request.at);
        result = JSON.parse(raw) as Hover | null;
        break;
      }
      case "definition": {
        analysed(release, request.source, request.packages);
        const current = session as ReleaseSession;
        result =
          typeof current.definition === "function"
            ? (JSON.parse(current.definition(request.at)) as DefinitionTarget | null)
            : null;
        break;
      }
      case "complete":
        analysed(release, request.source, request.packages);
        result = JSON.parse((session as ReleaseSession).complete(request.at, request.dotted)) as Array<Completion>;
        break;
      case "tokens": {
        analysed(release, request.source, request.packages);
        const current = session as ReleaseSession;
        result =
          typeof current.semantic_tokens === "function"
            ? (JSON.parse(current.semantic_tokens()) as Tokens)
            : { types: [], tokens: [] };
        break;
      }
      case "inlay_hints": {
        analysed(release, request.source, request.packages);
        const current = session as ReleaseSession;
        result =
          typeof current.inlay_hints === "function"
            ? (JSON.parse(current.inlay_hints()) as Array<InlayHint>)
            : [];
        break;
      }
      case "signature": {
        analysed(release, request.source, request.packages);
        const current = session as ReleaseSession;
        result =
          typeof current.signature_help === "function"
            ? (JSON.parse(current.signature_help(request.at)) as Signature | null)
            : null;
        break;
      }
      case "actions": {
        analysed(release, request.source, request.packages);
        const current = session as ReleaseSession;
        result =
          typeof current.code_actions === "function"
            ? (JSON.parse(current.code_actions(request.from, request.to)) as ReadonlyArray<Action>)
            : [];
        break;
      }
      case "format":
        session ??= new release.mod.Session();
        result = JSON.parse(session.format(request.source)) as { readonly text?: string };
        break;
      case "register_plugin":
        throw new Error("Dynamic compiler plugin registration requires the current compiler");
      case "machines":
      case "simulate":
        throw new Error("The released compiler has no reader of machines");
    }
    postMessage({ id: request.id, result } satisfies Reply);
  } catch (error) {
    postMessage({ error: error instanceof Error ? (error.stack ?? error.message) : String(error) } satisfies Reply);
  }
};

onmessageerror = () => postMessage({ error: "The release compiler received an unreadable message" } satisfies Reply);
