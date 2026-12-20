// The compiler's JS glue and WASM are loaded only inside this persistent worker.
// Code generation runs in a separate isolated worker hosting the pinned official
// `flick/js` WebAssembly component (`backend.worker.ts`), spawned lazily on the
// main thread on first emit and connected directly via a transferred MessagePort.
import init, { Session, compiler_version, offered_packages } from "./wasm/flick_wasm.js";
import type { BackendPin, BuildRequest } from "./backend-component.ts";
import type { BackendWorkerPayload, BackendWorkerReply, BackendWorkerRequest } from "./backend.worker.ts";
import type { Action, Signature, Tokens } from "./ide-worker.ts";

export interface BackendPortRequest {
  readonly backendPortRequest: number;
  readonly pinUrl?: string;
  readonly wasmUrl?: string;
}

export type HostControlMessage =
  | { readonly backendPortReady: number }
  | { readonly backendPortError: string };

/** A change a fix makes, in UTF-16 offsets of the module. */
export interface Edit {
  readonly start: number;
  readonly end: number;
  readonly insert: string;
}

export interface Fix {
  readonly message: string;
  readonly edits: Array<Edit>;
}

/** `start` and `end` are UTF-16 offsets of the module, or -1 for a place elsewhere. */
export interface Diagnostic {
  readonly code: string;
  readonly severity: string;
  readonly message: string;
  readonly at: string;
  readonly start: number;
  readonly end: number;
  readonly fixes: Array<Fix>;
}

interface Located {
  readonly from?: number;
  readonly to?: number;
}

interface Event extends Located {
  readonly code: string;
  readonly severity: string;
  readonly message: string;
  /** `line:column` in the module, from the compiler; absent elsewhere. */
  readonly at?: string;
  readonly fixes?: Array<{ readonly message: string; readonly edits: Array<Located & { readonly replacement: string }> }>;
}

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
  readonly diagnostics: Array<Event>;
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
  | { readonly action: "hover"; readonly source: string; readonly at: number; readonly maxSteps?: number }
  | { readonly action: "definition"; readonly source: string; readonly at: number }
  | { readonly action: "complete"; readonly source: string; readonly at: number; readonly dotted: boolean }
  | { readonly action: "tokens"; readonly source: string }
  | { readonly action: "inlay_hints"; readonly source: string }
  | { readonly action: "signature"; readonly source: string; readonly at: number }
  | { readonly action: "actions"; readonly source: string; readonly from: number; readonly to: number }
  | { readonly action: "format"; readonly source: string };

/**
 * Each request names the official packages its module sees, so that a
 * respawned worker sees them too; one that names none, as a caller from before
 * the picker, sees `std`.
 */
export type Request = Operation & { readonly id: number; readonly packages?: ReadonlyArray<string> };
export type Result =
  | string
  | Array<Diagnostic>
  | Generated
  | Built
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

/** The session, seeing the official packages `packages`: one selection serves its check, queries and emit. */
const select = (packages: ReadonlyArray<string> = ["std"]): Session => {
  session ??= new Session();
  const key = packages.join(",");
  if (key !== selected) {
    session.select_packages([...packages]);
    selected = key;
  }
  return session;
};

const analysed = (source: string, packages?: ReadonlyArray<string>): Array<Event> =>
  JSON.parse(select(packages).update(source)) as Array<Event>;

const diagnostics = (events: ReadonlyArray<Event>): Array<Diagnostic> => events.map((event) => ({
  code: event.code,
  severity: event.severity,
  message: event.message,
  at: event.at ?? "",
  start: event.from ?? -1,
  end: event.to ?? -1,
  // a fix that edits a built-in module cannot apply to the editor
  fixes: (event.fixes ?? [])
    .filter((fix) => fix.edits.every((edit) => edit.from !== undefined))
    .map((fix) => ({
      message: fix.message,
      edits: fix.edits.map((edit) => ({ start: edit.from ?? 0, end: edit.to ?? 0, insert: edit.replacement })),
    })),
}));

const emitted = async (source: string, packages: ReadonlyArray<string> | undefined, profile: string, declarations = false): Promise<Emitted> => {
  analysed(source, packages);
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
  const generated: Generated = { code: result.js ?? "", dts: result.dts ?? "", declarations: result.declarations, declarationEntry: result.declaration_entry, diagnostics: diagnostics(result.diagnostics) };
  return declarations
    ? { ...generated, built: { files: result.files, entry: result.entry, tests: result.tests, diagnostics: generated.diagnostics } }
    : generated;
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
    const version = await (ready ??= init().then(() => compiler_version()));
    let result: Result;
    switch (request.action) {
      case "load":
        result = version;
        break;
      case "offered":
        result = offered_packages("js");
        break;
      case "check":
        result = diagnostics(analysed(request.source, request.packages));
        break;
      case "compile":
        result = await generated(request.source, request.packages, request.profile, request.declarations);
        break;
      case "build": {
        const built = await emitted(request.source, request.packages, request.profile);
        result = { files: built.files, entry: built.entry, tests: built.tests, diagnostics: diagnostics(built.diagnostics) };
        break;
      }
      case "hover": {
        analysed(request.source, request.packages);
        const current = session as Session;
        const raw =
          request.maxSteps !== undefined
            ? current.hover_with_budget(request.at, request.maxSteps)
            : current.hover(request.at);
        result = JSON.parse(raw) as Hover | null;
        break;
      }
      case "definition":
        analysed(request.source, request.packages);
        result = JSON.parse((session as Session).definition(request.at)) as DefinitionTarget | null;
        break;
      case "complete":
        analysed(request.source, request.packages);
        result = JSON.parse((session as Session).complete(request.at, request.dotted)) as Array<Completion>;
        break;
      case "tokens":
        analysed(request.source, request.packages);
        result = JSON.parse((session as Session).semantic_tokens()) as Tokens;
        break;
      case "inlay_hints":
        analysed(request.source, request.packages);
        result = JSON.parse((session as Session).inlay_hints()) as Array<InlayHint>;
        break;
      case "signature":
        analysed(request.source, request.packages);
        result = JSON.parse((session as Session).signature_help(request.at)) as Signature | null;
        break;
      case "actions":
        analysed(request.source, request.packages);
        result = JSON.parse((session as Session).code_actions(request.from, request.to)) as ReadonlyArray<Action>;
        break;
      case "format":
        // the canonical function forms the session verifies, then the layout
        session ??= new Session();
        result = JSON.parse(session.format(request.source)) as { readonly text?: string };
        break;
    }
    postMessage({ id: request.id, result } satisfies Reply);
  } catch (error) {
    postMessage({ error: error instanceof Error ? (error.stack ?? error.message) : String(error) } satisfies Reply);
  }
};

onmessageerror = () => postMessage({ error: "The compiler received an unreadable message" } satisfies Reply);
