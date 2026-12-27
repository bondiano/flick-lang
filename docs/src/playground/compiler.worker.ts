// The compiler's JS glue and WASM are loaded only inside this persistent worker.
// Code generation runs in a separate isolated worker hosting the pinned official
// `flick/js` WebAssembly component (`backend.worker.ts`), spawned lazily on the
// main thread on first emit and connected directly via a transferred MessagePort.
import init, { Session, compiler_version, offered_packages } from "./wasm/flick_wasm.js";
import { loadCompiler } from "./builtin-interfaces.ts";
import type { BackendPin, BuildRequest } from "./backend-component.ts";
import type { BackendWorkerPayload, BackendWorkerReply, BackendWorkerRequest } from "./backend.worker.ts";
import type { Action, Signature, Tokens } from "./ide-worker.ts";
import { diagnostics, PROJECT, type Diagnostic, type DiagnosticEvent } from "./diagnostics.ts";
import { PluginComponent } from "./plugin-component.ts";

export type { Diagnostic, Edit, Fix } from "./diagnostics.ts";

export interface BackendPortRequest {
  readonly backendPortRequest: number;
  readonly pinUrl?: string;
  readonly wasmUrl?: string;
}

export type HostControlMessage =
  | { readonly backendPortReady: number }
  | { readonly backendPortError: string };

export interface Hover {
  readonly text: string;
  readonly from: number;
  readonly to: number;
}

export type DefinitionTarget =
  | { readonly kind: "local"; readonly from: number; readonly to: number }
  | { readonly kind: "builtin"; readonly module: string; readonly line: number; readonly preview: string };

export interface Completion {
  readonly label: string;
  readonly kind: string;
  readonly detail: string | null;
}

export interface InlayHint {
  readonly at: number;
  readonly label: string;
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

type PrepareReply =
  | { readonly status: "done"; readonly emitted: Emitted }
  | {
      readonly status: "ready";
      readonly pin: BackendPin;
      readonly request: Omit<BuildRequest, "program"> & { readonly program: ReadonlyArray<number> };
      readonly program_range: readonly [number, number];
      readonly input_ranges: Readonly<Record<string, readonly [number, number]>>;
    };

/** One profile's JavaScript and TypeScript declarations, with its diagnostics. */
export interface Generated {
  readonly code: string;
  readonly dts: string;
  readonly declarations?: Readonly<Record<string, string>>;
  readonly declarationEntry?: string;
  readonly diagnostics: Array<Diagnostic>;
}

export interface Built {
  readonly files: Record<string, string> | null;
  readonly entry: string | null;
  readonly diagnostics: Array<Diagnostic>;
  readonly tests?: TestEntry | null;
}

export interface TestEntry {
  readonly module: string;
  readonly entry: string;
}

export interface VmBuilt {
  readonly ok: boolean;
  readonly module: string | null;
  readonly entry: string | null;
  readonly rootModule: string | null;
  readonly rootName: string | null;
  readonly mode: "main" | "tests";
  readonly diagnostics: Array<Diagnostic>;
  readonly unsupportedReason: string | null;
  readonly blob?: ArrayBuffer;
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

/** An explicit exercise check receives declarations and the same runnable emit. */
export interface CompiledExercise extends Generated {
  readonly built: Built;
}

export type Operation =
  | { readonly action: "load" }
  | { readonly action: "offered" }
  | { readonly action: "check"; readonly source: string }
  | { readonly action: "compile"; readonly source: string; readonly profile: string; readonly declarations?: boolean }
  | { readonly action: "build"; readonly source: string; readonly profile: string }
  | { readonly action: "build_vm"; readonly source: string; readonly profile: string; readonly mode: "main" | "tests" }
  | { readonly action: "hover"; readonly source: string; readonly at: number; readonly maxSteps?: number }
  | { readonly action: "definition"; readonly source: string; readonly at: number }
  | { readonly action: "complete"; readonly source: string; readonly at: number; readonly dotted: boolean }
  | { readonly action: "tokens"; readonly source: string }
  | { readonly action: "inlay_hints"; readonly source: string }
  | { readonly action: "signature"; readonly source: string; readonly at: number }
  | { readonly action: "actions"; readonly source: string; readonly from: number; readonly to: number }
  | { readonly action: "format"; readonly source: string }
  | {
      readonly action: "register_plugin";
      readonly package: string;
      readonly sources?: Readonly<Record<string, string>>;
      readonly wasm?: Uint8Array;
      readonly sha256?: string;
    };

/**
 * Each request names the official packages its module sees, so that a
 * respawned worker sees them too; one that names none, as a caller from before
 * the picker, sees `std`. `modules` are the other modules of a project, by path.
 */
export type Request = Operation & {
  readonly id: number;
  readonly packages?: ReadonlyArray<string>;
  readonly modules?: Readonly<Record<string, string>>;
};
export type Result =
  | string
  | Array<Diagnostic>
  | Generated
  | Built
  | VmBuilt
  | Hover
  | DefinitionTarget
  | null
  | Array<Completion>
  | Array<string>
  | Array<InlayHint>
  | Tokens
  | Signature
  | ReadonlyArray<Action>
  | { readonly text?: string };
export type Reply = { readonly id: number; readonly result: Result } | { readonly error: string };

let ready: Promise<string> | undefined;
// one analysis of each edit serves its check, the emits of either profile and a run
let session: Session | undefined;

interface BackendWorkerResponse {
  readonly payload: BackendWorkerPayload;
  readonly blob?: ArrayBuffer;
}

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
    pending.reject(new Error("Backend component worker channel was not provided"));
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
    resetBackendPort(new Error("Backend component worker returned an unreadable message"), port);
  };
  port.start();
  pending.resolve(port);
};

const getBackendPort = (): Promise<MessagePort> => {
  if (backendPort !== undefined) return Promise.resolve(backendPort);
  if (backendPortPending !== undefined) return backendPortPending.promise;
  const id = ++backendPortSeq;
  const { promise, resolve, reject } = Promise.withResolvers<MessagePort>();
  backendPortPending = { id, promise, resolve, reject };
  postMessage({ backendPortRequest: id } satisfies BackendPortRequest);
  return promise;
};

const invokeBackend = async (
  prepared: Extract<PrepareReply, { readonly status: "ready" }>,
  blob: Uint8Array,
): Promise<BackendWorkerResponse> => {
  const port = await getBackendPort();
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
    programRange: prepared.program_range,
    inputRanges: prepared.input_ranges,
  };
  try {
    port.postMessage(message, [buf]);
  } catch (error) {
    resetBackendPort(error instanceof Error ? error : new Error(String(error)), port);
  }
  return promise;
};

// the selection the session has, as the requests name it
let selected = "std";
// and the modules around the analysed one
let around = "{}";

interface BundledPluginAssets {
  readonly sourcesJson: string;
  readonly plugin: PluginComponent;
}

const uiSourcesUrl = new URL("./wasm/ui-sources.json", import.meta.url);
const uiManifestUrl = new URL("./wasm/ui-manifest.json", import.meta.url);
const uiPluginUrl = new URL("./wasm/ui-plugin.wasm", import.meta.url);
let uiAssetsPromise: Promise<BundledPluginAssets> | undefined;
let uiRegisteredOn: Session | undefined;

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

const ensureUiRegistered = async (current: Session): Promise<void> => {
  if (uiRegisteredOn === current) return;
  const assets = await (uiAssetsPromise ??= loadUiAssets().catch((error) => {
    uiAssetsPromise = undefined;
    throw error;
  }));
  current.register_package("ui", assets.sourcesJson);
  current.register_plugin("ui", assets.plugin);
  uiRegisteredOn = current;
};

/** The session, seeing the official packages `packages`: one selection serves its check, queries and emit. */
const select = async (packages: ReadonlyArray<string> = ["std"]): Promise<Session> => {
  session ??= new Session();
  if (packages.includes("ui")) {
    await ensureUiRegistered(session);
  }
  const key = packages.join(",");
  if (key !== selected) {
    session.select_packages([...packages]);
    selected = key;
  }
  return session;
};

const analysed = async (source: string, packages?: ReadonlyArray<string>): Promise<Array<DiagnosticEvent>> =>
  JSON.parse((await select(packages)).update(source)) as Array<DiagnosticEvent>;

const emitted = async (source: string, packages: ReadonlyArray<string> | undefined, profile: string, declarations = false): Promise<Emitted> => {
  await analysed(source, packages);
  const current = session as Session;
  const prepared = JSON.parse(current.prepare_emit(profile, declarations)) as PrepareReply;
  if (prepared.status === "done") return prepared.emitted;
  const preparedBlob = current.take_prepared_blob();
  let payload: BackendWorkerPayload;
  let replyBlob: Uint8Array;
  try {
    const reply = await invokeBackend(prepared, preparedBlob);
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
};

const generated = async (source: string, packages: ReadonlyArray<string> | undefined, profile: string, declarations = false): Promise<Generated | CompiledExercise> => {
  const result = await emitted(source, packages, profile, declarations);
  const generated: Generated = { code: result.js ?? "", dts: result.dts ?? "", declarations: result.declarations, declarationEntry: result.declaration_entry, diagnostics: diagnostics(source, result.diagnostics) };
  return declarations
    ? { ...generated, built: { files: result.files, entry: result.entry, tests: result.tests, diagnostics: generated.diagnostics } }
    : generated;
};

/** Gives the session the modules a project's module can import: they are a package of their own to it. */
const surround = (modules: Readonly<Record<string, string>> = {}): void => {
  const next = JSON.stringify(modules);
  if (next === around) return;
  (session ??= new Session()).register_package(PROJECT, next);
  around = next;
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
    const version = await (ready ??= loadCompiler(init).then(() => compiler_version()));
    surround(request.modules);
    let result: Result;
    switch (request.action) {
      case "load":
        result = version;
        break;
      case "offered":
        result = offered_packages("js");
        break;
      case "check":
        result = diagnostics(request.source, await analysed(request.source, request.packages));
        break;
      case "compile":
        result = await generated(request.source, request.packages, request.profile, request.declarations);
        break;
      case "build": {
        const built = await emitted(request.source, request.packages, request.profile);
        result = { files: built.files, entry: built.entry, tests: built.tests, diagnostics: diagnostics(request.source, built.diagnostics) };
        break;
      }
      case "build_vm": {
        await analysed(request.source, request.packages);
        const current = session as Session;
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
        await analysed(request.source, request.packages);
        const current = session as Session;
        const raw =
          request.maxSteps !== undefined
            ? current.hover_with_budget(request.at, request.maxSteps)
            : current.hover(request.at);
        result = JSON.parse(raw) as Hover | null;
        break;
      }
      case "definition":
        await analysed(request.source, request.packages);
        result = JSON.parse((session as Session).definition(request.at)) as DefinitionTarget | null;
        break;
      case "complete":
        await analysed(request.source, request.packages);
        result = JSON.parse((session as Session).complete(request.at, request.dotted)) as Array<Completion>;
        break;
      case "tokens":
        await analysed(request.source, request.packages);
        result = JSON.parse((session as Session).semantic_tokens()) as Tokens;
        break;
      case "inlay_hints":
        await analysed(request.source, request.packages);
        result = JSON.parse((session as Session).inlay_hints()) as Array<InlayHint>;
        break;
      case "signature":
        await analysed(request.source, request.packages);
        result = JSON.parse((session as Session).signature_help(request.at)) as Signature | null;
        break;
      case "actions":
        await analysed(request.source, request.packages);
        result = JSON.parse((session as Session).code_actions(request.from, request.to)) as ReadonlyArray<Action>;
        break;
      case "format": {
        // the canonical function forms the session verifies, then the layout
        const current = await select(request.packages);
        result = JSON.parse(current.format(request.source)) as { readonly text?: string };
        break;
      }
      case "register_plugin": {
        session ??= new Session();
        if (request.sources !== undefined) {
          session.register_package(request.package, JSON.stringify(request.sources));
        }
        if (request.wasm !== undefined) {
          const plugin = await PluginComponent.load(request.package, request.wasm, request.sha256);
          session.register_plugin(request.package, plugin);
        }
        result = "ok";
        break;
      }
    }
    postMessage({ id: request.id, result } satisfies Reply);
  } catch (error) {
    postMessage({ error: error instanceof Error ? (error.stack ?? error.message) : String(error) } satisfies Reply);
  }
};

onmessageerror = () => postMessage({ error: "The compiler received an unreadable message" } satisfies Reply);
