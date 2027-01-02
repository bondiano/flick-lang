// Compiler/worker interoperability only. Widget state and presentation live in Flick.
import type { BackendPortRequest, Built, CompiledExercise, Completion, DefinitionTarget, Diagnostic, Generated, HostControlMessage, Hover, InlayHint, Operation, Reply, Request, Result, VmBuilt } from "./compiler.worker.ts";
import type { BackendWorkerRequest } from "./backend.worker.ts";
import type { Action, Signature, Tokens } from "./ide-worker.ts";
import { needsPreview } from "./loader.ts";
import type { BrowserTestOptions, Message, Program } from "./runtime.ts";
import type { VmRunnerReply, VmRunnerRequest } from "./vm-runner.worker.ts";
import { notify } from "./dom.ts";

export type CompilerChannel = "main" | "release";

interface Line {
  readonly stream: string;
  readonly text: string;
}

interface Pending {
  readonly message: Request;
  readonly resolve: (result: Result) => void;
  readonly reject: (error: unknown) => void;
}
interface Execution {
  readonly lines: Array<Line>;
  readonly status: string;
  readonly detail: string;
  readonly diagnostics: Array<Diagnostic>;
}

interface ChannelSlot {
  worker: Worker | undefined;
  backendWorker: Worker | undefined;
  ready: Promise<string> | undefined;
  sequence: number;
  active: number | undefined;
  readonly pending: Map<number, Pending>;
}

const createSlot = (): ChannelSlot => ({
  worker: undefined,
  backendWorker: undefined,
  ready: undefined,
  sequence: 0,
  active: undefined,
  pending: new Map<number, Pending>(),
});

/** The reader of machines is a worker beside the compilers, with a queue of its own. */
type Slot = CompilerChannel | "machines";

const channels: Record<Slot, ChannelSlot> = {
  main: createSlot(),
  release: createSlot(),
  machines: createSlot(),
};

let activeChannel: CompilerChannel = "main";
// the official packages the module sees, which every request names
let selectedPackages: ReadonlyArray<string> = ["std"];

/** A file of a project, by its path from the project's root. */
export interface ProjectFile {
  readonly path: string;
  readonly text: string;
}
// a project's files with the one in the editor; none for a single module
let project: { readonly files: ReadonlyArray<ProjectFile>; readonly active: string } = { files: [], active: "" };

/** The modules a request about `path` sees beside it; every module for a path the project has not. */
const beside = (path: string): Record<string, string> =>
  Object.fromEntries(project.files
    .filter((file) => file.path !== path && file.path.startsWith("src/") && file.path.endsWith(".fl"))
    .map((file) => [file.path.slice("src/".length), file.text]));

const normalizeChannel = (channel: string): CompilerChannel => (channel === "release" ? "release" : "main");

const detail = (error: unknown): string => error instanceof Error ? (error.stack ?? error.message) : String(error);

const terminateBackend = (slot: ChannelSlot): void => {
  const backend = slot.backendWorker;
  slot.backendWorker = undefined;
  backend?.terminate();
};

const spawnBackendWorker = (): { readonly worker: Worker; readonly url: string } => {
  const Base = globalThis.Worker;
  let url = "";
  const Worker = function (scriptUrl: string | URL, options?: WorkerOptions): Worker {
    url = String(scriptUrl);
    return new Base(scriptUrl, options);
  } as unknown as typeof globalThis.Worker;
  const worker = new Worker(new URL("./backend.worker.ts", import.meta.url), { type: "module" });
  return { worker, url };
};

const describeBackendWorkerError = async (event: ErrorEvent, workerUrl: string): Promise<string> => {
  if (event.error instanceof Error && event.error.message) return event.error.message;
  if (event.message) return event.message;
  const probeUrl = event.filename || workerUrl;
  if (probeUrl && typeof globalThis.fetch === "function") {
    try {
      const response = await fetch(probeUrl, { method: "HEAD", cache: "no-store" });
      if (response.status === 404) {
        return "Backend component worker script returned HTTP 404 (the site was updated while this tab was open; reload the page to continue)";
      }
      if (!response.ok) {
        return `Failed to load backend component worker (HTTP ${response.status})`;
      }
    } catch {
      return "Failed to load backend component worker (network error; check your connection and retry)";
    }
  }
  return "Backend component worker crashed (reload the page to retry)";
};

const openBackendPort = (
  slot: ChannelSlot,
  compilerWorker: Worker,
  request: BackendPortRequest,
): void => {
  terminateBackend(slot);
  let backend: Worker;
  let backendUrl: string;
  try {
    ({ worker: backend, url: backendUrl } = spawnBackendWorker());
  } catch (error) {
    compilerWorker.postMessage({ backendPortError: detail(error) } satisfies HostControlMessage);
    return;
  }
  slot.backendWorker = backend;
  backend.onerror = (event) => {
    if (slot.backendWorker !== backend) return;
    slot.backendWorker = undefined;
    backend.terminate();
    void describeBackendWorkerError(event, backendUrl).then((message) => {
      if (slot.worker === compilerWorker) {
        compilerWorker.postMessage({ backendPortError: message } satisfies HostControlMessage);
      }
    });
  };
  backend.onmessageerror = () => {
    if (slot.backendWorker !== backend) return;
    slot.backendWorker = undefined;
    backend.terminate();
    if (slot.worker === compilerWorker) {
      compilerWorker.postMessage({
        backendPortError: "Backend component worker returned an unreadable message",
      } satisfies HostControlMessage);
    }
  };
  try {
    const channel = new MessageChannel();
    const attach: BackendWorkerRequest = {
      action: "attach_port",
      id: 0,
      ...(request.pinUrl !== undefined ? { pinUrl: request.pinUrl } : {}),
      ...(request.wasmUrl !== undefined ? { wasmUrl: request.wasmUrl } : {}),
    };
    backend.postMessage(attach, [channel.port2]);
    compilerWorker.postMessage(
      { backendPortReady: request.backendPortRequest } satisfies HostControlMessage,
      [channel.port1],
    );
  } catch (error) {
    terminateBackend(slot);
    compilerWorker.postMessage({ backendPortError: detail(error) } satisfies HostControlMessage);
  }
};

/** Discard a failed instance so the next explicit request can initialize afresh. */
const fail = (slot: ChannelSlot, worker: Worker, error: Error): void => {
  if (slot.worker !== worker) return;
  slot.worker = undefined;
  slot.ready = undefined;
  slot.active = undefined;
  terminateBackend(slot);
  worker.terminate();
  for (const call of slot.pending.values()) call.reject(error);
  slot.pending.clear();
};

/** Backpressure keeps canceled queued work out of the worker entirely. */
const dispatch = (slot: ChannelSlot, worker: Worker): void => {
  if (slot.active !== undefined) return;
  const next = slot.pending.entries().next().value;
  if (next === undefined) return;
  const [id, call] = next;
  slot.active = id;
  try {
    worker.postMessage(call.message);
  } catch (error) {
    fail(slot, worker, new Error(detail(error)));
  }
};

const SPAWN: Readonly<Record<Slot, () => Worker>> = {
  main: () => new Worker(new URL("./compiler.worker.ts", import.meta.url), { type: "module" }),
  release: () => new Worker(new URL("./release-compiler.worker.ts", import.meta.url), { type: "module" }),
  machines: () => new Worker(new URL("./machines.worker.ts", import.meta.url), { type: "module" }),
};

const instance = (channel: Slot): Worker => {
  const slot = channels[channel];
  if (slot.worker !== undefined) return slot.worker;
  const worker = SPAWN[channel]();
  slot.worker = worker;
  worker.onmessage = (event: MessageEvent<Reply | BackendPortRequest>) => {
    if (slot.worker !== worker) return;
    const reply = event.data;
    if ("backendPortRequest" in reply) {
      openBackendPort(slot, worker, reply);
      return;
    }
    if ("error" in reply) fail(slot, worker, new Error(reply.error));
    else {
      if (slot.active === reply.id) slot.active = undefined;
      slot.pending.get(reply.id)?.resolve(reply.result);
      dispatch(slot, worker);
    }
  };
  worker.onerror = (event) => fail(slot, worker, new Error(event.error instanceof Error ? detail(event.error) : event.message || "Its worker could not be loaded"));
  worker.onmessageerror = () => fail(slot, worker, new Error("The compiler returned an unreadable message"));
  return worker;
};

const requestOn = <T>(channel: Slot, operation: Operation, signal?: AbortSignal, path = project.active): Promise<T> => {
  if (signal?.aborted) return Promise.reject(signal.reason ?? new DOMException("The operation was aborted", "AbortError"));
  const slot = channels[channel];
  let worker: Worker;
  try {
    worker = instance(channel);
  } catch (error) {
    return Promise.reject(error);
  }
  const { promise, resolve, reject } = Promise.withResolvers<T>();
  const id = ++slot.sequence;
  const cleanup = (): void => {
    slot.pending.delete(id);
    signal?.removeEventListener("abort", abort);
  };
  const abort = (): void => {
    const wasActive = slot.active === id;
    cleanup();
    // An active WASM hover reduction runs synchronously on the worker thread:
    // terminate the stuck worker and respawn it so remaining queued operations continue.
    if (wasActive && operation.action === "hover" && slot.worker === worker) {
      slot.worker = undefined;
      slot.ready = undefined;
      slot.active = undefined;
      terminateBackend(slot);
      worker.terminate();
      if (slot.pending.size > 0) {
        try {
          dispatch(slot, instance(channel));
        } catch {
          // next explicit request will initialize afresh
        }
      }
    }
    reject(signal?.reason ?? new DOMException("The operation was aborted", "AbortError"));
  };
  slot.pending.set(id, {
    message: { ...operation, id, packages: selectedPackages, ...(project.files.length > 0 ? { modules: beside(path) } : {}) },
    resolve: (result) => { cleanup(); resolve(result as T); },
    reject: (error) => { cleanup(); reject(error); },
  });
  signal?.addEventListener("abort", abort, { once: true });
  dispatch(slot, worker);
  return promise;
};

const request = <T>(operation: Operation, signal?: AbortSignal, path?: string): Promise<T> =>
  requestOn<T>(activeChannel, operation, signal, path);

/** Selects which compiler worker (`main` or `release`) subsequent calls use. */
export const setCompilerChannel = (channel: string): void => {
  const next = normalizeChannel(channel);
  if (next !== activeChannel) {
    activeChannel = next;
    closePreview();
  }
};

/** The currently selected compiler channel (`main` or `release`). */
export const compilerChannel = (): CompilerChannel => activeChannel;

/** Initialization and its language version are shared per channel; a failure permits Retry. */
export const loadChannel = async (channel: string): Promise<string> => {
  const target = normalizeChannel(channel);
  setCompilerChannel(target);
  const slot = channels[target];
  const loading = slot.ready ??= requestOn<string>(target, { action: "load" });
  try {
    return await loading;
  } catch (error) {
    if (slot.ready === loading) slot.ready = undefined;
    throw error;
  }
};

/** Initialization of the currently active compiler channel. */
export const load = (): Promise<string> => loadChannel(activeChannel);

/** The official packages the picker offers, `std` first. */
export const offeredPackages = (): Promise<Array<string>> => request<Array<string>>({ action: "offered" });

/** Selects the official packages the module of every later request sees. */
export const selectPackages = (selected: ReadonlyArray<string>): void => {
  selectedPackages = [...selected];
};

/** The official packages that the editor's module sees, and whether it has no other modules beside it. */
export const surroundings = (): { readonly packages: ReadonlyArray<string>; readonly alone: boolean } =>
  ({ packages: selectedPackages, alone: project.files.length === 0 });

/** Whether the editor has a file of the project that is no module. */
const isData = (): boolean => project.active !== "" && !project.active.endsWith(".fl");

/** Selects a project's files and the one in the editor, whose text later requests carry themselves. */
export const selectProject = (files: ReadonlyArray<ProjectFile>, active: string): void => {
  project = { files, active };
};

/** The diagnostics of each module of the selected project, with its path. */
export const checkProject = async (signal: AbortSignal): Promise<ReadonlyArray<{ readonly path: string; readonly diagnostics: ReadonlyArray<Diagnostic> }>> => {
  const modules = project.files.filter((file) => file.path.startsWith("src/") && file.path.endsWith(".fl"));
  const checked = [];
  // one after another: the worker has one session, which each of them changes
  for (const { path, text } of modules) {
    checked.push({ path, diagnostics: await request<Array<Diagnostic>>({ action: "check", source: text }, signal, path) });
  }
  return checked;
};

/** The diagnostics of `source`: an analysis, which is quick, and no emit. */
export const check = async (source: string, signal: AbortSignal): Promise<Array<Diagnostic>> =>
  isData() ? [] : request<Array<Diagnostic>>({ action: "check", source }, signal);

/** What the compiler writes for `source` in `profile`: its JavaScript, `.d.ts` and diagnostics. */
export const compile = async (source: string, profile: string, signal: AbortSignal): Promise<Generated> =>
  isData() ? { code: "", dts: "", diagnostics: [] } : request<Generated>({ action: "compile", source, profile }, signal);

/** Declaration graph is requested only for explicit exercise checks. */
export const compileExercise = (source: string, signal: AbortSignal): Promise<CompiledExercise> =>
  request<CompiledExercise>({ action: "compile", source, profile: "debug", declarations: true }, signal);

/**
 * Markdown as plain text: a code block keeps its lines without its fences,
 * and the lines of a paragraph, which the compiler wraps, join.
 */
export const plain = (markdown: string): string =>
  markdown
    .split(/^```[^\n]*\n?/m)
    .map((part, i) => (i % 2 === 1 ? part : part.replace(/([^\n])\n(?![\n\s>#*-]|\d+\.)/g, "$1 ")))
    .join("")
    .trim();

/** Compiler Markdown at the UTF-16 offset `at` of `source`, or null. */
export const hover = (source: string, at: number, signal?: AbortSignal, maxSteps?: number): Promise<Hover | null> =>
  request<Hover | null>({ action: "hover", source, at, ...(maxSteps !== undefined ? { maxSteps } : {}) }, signal);

/** Definition target at the UTF-16 offset `at` of `source`, or null. */
export const definition = (source: string, at: number, signal?: AbortSignal): Promise<DefinitionTarget | null> =>
  request<DefinitionTarget | null>({ action: "definition", source, at }, signal);

/** What may stand at the UTF-16 offset `at` of `source`: the start of a name, or with `dotted` a `.` whose member is cut out of `source`. */
export const complete = (source: string, at: number, dotted: boolean, signal?: AbortSignal): Promise<Array<Completion>> =>
  request<Array<Completion>>({ action: "complete", source, at, dotted }, signal);

/** Resolved semantic tokens for `source`, in UTF-16 offsets. */
export const semanticTokens = (source: string, signal?: AbortSignal): Promise<Tokens> =>
  request<Tokens>({ action: "tokens", source }, signal);

/** Inferred inlay type hints for `source`, in UTF-16 offsets. */
export const inlayHints = (source: string, signal?: AbortSignal): Promise<Array<InlayHint>> =>
  request<Array<InlayHint>>({ action: "inlay_hints", source }, signal);

/** Signature help at UTF-16 offset `at` of `source`, or null. */
export const signatureHelp = (source: string, at: number, signal?: AbortSignal): Promise<Signature | null> =>
  request<Signature | null>({ action: "signature", source, at }, signal);

/** Rewrites offered for UTF-16 range `from..to` of `source`. */
export const codeActions = (source: string, from: number, to: number, signal?: AbortSignal): Promise<ReadonlyArray<Action>> =>
  request<ReadonlyArray<Action>>({ action: "actions", source, from, to }, signal);

/** `source` formatted, or the same text when it does not parse. */
export const formatSource = async (source: string): Promise<string> =>
  (await request<{ readonly text?: string }>({ action: "format", source })).text ?? source;

/** The state machines of `source` and of what it imports, as the JSON that `flick inspect` writes. */
export const machines = (source: string, signal: AbortSignal): Promise<string> =>
  requestOn<string>("machines", { action: "machines", source }, signal);

/** What one of these machines makes of the choices in `run`. */
export const simulate = (source: string, run: string, signal: AbortSignal): Promise<string> =>
  requestOn<string>("machines", { action: "simulate", source, run }, signal);

const EXPLAIN_SPELLING: Readonly<Record<string, string>> = {
  "E-AWAITABLE-MISSING": "E021",
};
const explainCache = new Map<string, Promise<string>>();

const fetchExplain = async (short: string, current: () => Promise<string>): Promise<string> => {
  try {
    const response = await fetch(`/explain/${short}.md`);
    if (response.status === 404) return "";
    if (!response.ok) throw new Error(`Failed to fetch explanation for ${short} (${response.status})`);
    return (await response.text()).trim();
  } catch (error) {
    if (explainCache.get(short) === current()) explainCache.delete(short);
    throw error;
  }
};

/** What the diagnostic `code` means, as compiler Markdown; empty for a code the compiler does not have. */
export const explainCode = (code: string): Promise<string> => {
  const stripped = code.replace(/^FLICK-/, "");
  const short = EXPLAIN_SPELLING[stripped] ?? stripped;
  if (!/^[A-Z]\d{3}$/.test(short)) return Promise.resolve("");
  const cached = explainCache.get(short);
  if (cached !== undefined) return cached;
  const pending = fetchExplain(short, () => pending);
  explainCache.set(short, pending);
  return pending;
};

let disposePreview: (() => void) | undefined;
let previewMessages: Array<Line> = [];
let previewGeneration = 0;

/** Removes the preview and its message listener. */
export const closePreview = (): void => {
  previewGeneration++;
  disposePreview?.();
  disposePreview = undefined;
  previewMessages = [];
  document.getElementById("fp-frame")?.replaceChildren();
};

/** Output sent after a UI program has mounted. */
export const takePreviewMessages = (): Array<Line> => previewMessages.splice(0);

/** A message of the frame, whose program may be anyone's: only the shapes `runtime.ts` posts. */
const fromFrame = (data: unknown): Message | undefined => {
  if (typeof data !== "object" || data === null) return undefined;
  const { stream, text, code } = data as Record<string, unknown>;
  if ((stream === "stdout" || stream === "stderr" || stream === "crash") && typeof text === "string") return { stream, text };
  if (stream === "exit" && typeof code === "number") return { stream, code };
  return stream === "ready" || stream === "mounted" ? { stream } : undefined;
};

/** A frame that allows scripts and nothing else, with a policy that lets it load only the runtime. */
const openFrame = async (generation: number): Promise<HTMLIFrameElement> => {
  const holder = document.getElementById("fp-frame");
  if (holder === null) throw new Error("The playground has no place for a preview");
  const { default: frameScript } = await import("./frame.ts?worker&url");
  if (generation !== previewGeneration) throw new DOMException("The preview was replaced", "AbortError");
  const script = new URL(frameScript, location.href);
  const dark = document.documentElement.dataset.theme !== "light";
  const policy = `default-src 'none'; script-src ${script.origin} blob:; style-src 'unsafe-inline'; img-src data: blob:`;
  const frame = document.createElement("iframe");
  frame.setAttribute("sandbox", "allow-scripts");
  frame.title = holder.dataset.title ?? "";
  frame.srcdoc = `<!doctype html><html lang="${document.documentElement.lang}"><meta charset="utf-8">`
    + `<meta http-equiv="Content-Security-Policy" content="${policy}">`
    + `<style>:root{color-scheme:${dark ? "dark" : "light"};font-family:system-ui,sans-serif}</style>`
    + `<div id="app"></div><script type="module" src="${script.href}"></script></html>`;
  holder.replaceChildren(frame);
  return frame;
};

/** A single compiled JS result and the preview generation that requested it. */
export interface PreparedJsRun {
  readonly engine?: "js";
  readonly built: Built;
  readonly generation: number;
  readonly tests?: BrowserTestOptions;
}

/** A single lowered Flick VM CBOR program and the preview generation that requested it. */
export interface PreparedVmRun {
  readonly engine: "vm";
  readonly built: VmBuilt;
  readonly generation: number;
  readonly filter?: string;
}

export type PreparedRun = PreparedJsRun | PreparedVmRun;

/** The file a project runs. */
const MAIN = "src/Main.fl";

let vmRunnerWorker: Worker | undefined;
let vmRunSeq = 0;
let activeVmRun:
  | {
      readonly revision: number;
      readonly onReply: (reply: VmRunnerReply) => void;
      readonly onError: (message: string) => void;
    }
  | undefined;

const resetVmRunner = (message?: string): void => {
  const worker = vmRunnerWorker;
  vmRunnerWorker = undefined;
  worker?.terminate();
  const active = activeVmRun;
  activeVmRun = undefined;
  if (message !== undefined) active?.onError(message);
};

const ensureVmRunner = (): Worker => {
  if (vmRunnerWorker !== undefined) return vmRunnerWorker;
  const worker = new Worker(new URL("./vm-runner.worker.ts", import.meta.url), { type: "module" });
  vmRunnerWorker = worker;
  worker.onmessage = (event: MessageEvent<VmRunnerReply>) => {
    if (vmRunnerWorker !== worker) return;
    const reply = event.data;
    if (activeVmRun === undefined || reply.revision !== activeVmRun.revision) return;
    activeVmRun.onReply(reply);
  };
  worker.onerror = (event) => {
    if (vmRunnerWorker !== worker) return;
    resetVmRunner(event.error instanceof Error ? detail(event.error) : (event.message || "VM worker crashed"));
  };
  worker.onmessageerror = () => {
    if (vmRunnerWorker !== worker) return;
    resetVmRunner("The VM worker returned an unreadable message");
  };
  return worker;
};

/** Preparation stays cancelable without spending the program's execution budget. */
export const prepareRun = async (source: string, profile: string, signal: AbortSignal): Promise<PreparedJsRun> => {
  closePreview();
  const generation = previewGeneration;
  const main = project.files.find((file) => file.path === MAIN);
  if (main === undefined || project.active === MAIN) return { built: await request<Built>({ action: "build", source, profile }, signal), generation };
  // the editor has another file of the project: what is wrong in the main one names it
  const built = await request<Built>({ action: "build", source: main.text, profile }, signal, MAIN);
  const diagnostics = built.diagnostics.map((one) => ({ ...one, at: one.start < 0 ? one.at : `${MAIN}:${one.at}`, start: -1, end: -1, fixes: [], related: [] }));
  return { built: { ...built, diagnostics }, generation };
};

/** Lower the current module to Flick VM CBOR without downloading LLVM or invoking the JS backend. */
export const prepareVmRun = async (source: string, profile: string, signal: AbortSignal): Promise<PreparedVmRun> => {
  closePreview();
  const generation = previewGeneration;
  const main = project.files.find((file) => file.path === MAIN);
  if (main === undefined || project.active === MAIN) {
    return {
      engine: "vm",
      built: await request<VmBuilt>({ action: "build_vm", source, profile, mode: "main" }, signal),
      generation,
    };
  }
  const built = await request<VmBuilt>({ action: "build_vm", source: main.text, profile, mode: "main" }, signal, MAIN);
  const diagnostics = built.diagnostics.map((one) => ({ ...one, at: one.start < 0 ? one.at : `${MAIN}:${one.at}`, start: -1, end: -1, fixes: [], related: [] }));
  return { engine: "vm", built: { ...built, diagnostics }, generation };
};

/** Lower the current module's test suites for Flick VM execution with optional substring filter. */
export const prepareVmTests = async (
  source: string,
  profile: string,
  filter: string,
  signal: AbortSignal,
): Promise<PreparedVmRun> => {
  closePreview();
  const generation = previewGeneration;
  const built = await request<VmBuilt>({ action: "build_vm", source, profile, mode: "tests" }, signal);
  return { engine: "vm", built, generation, filter };
};

const runPreparedVm = (prepared: PreparedVmRun, signal: AbortSignal): Promise<Execution> => {
  const { built: result, generation } = prepared;
  const problems = result.diagnostics;
  if (signal.aborted || generation !== previewGeneration) {
    return Promise.resolve({ lines: [], status: "stopped", detail: "", diagnostics: problems });
  }
  if (!result.ok) {
    if (result.unsupportedReason !== null) {
      return Promise.resolve({ lines: [], status: "unsupported", detail: result.unsupportedReason, diagnostics: problems });
    }
    if (problems.some((one) => one.severity === "error")) {
      return Promise.resolve({ lines: [], status: "invalid", detail: "", diagnostics: problems });
    }
    if (result.entry === null) {
      return Promise.resolve({
        lines: [],
        status: result.mode === "tests" ? "no-tests" : "no-main",
        detail: "",
        diagnostics: problems,
      });
    }
    return Promise.resolve({ lines: [], status: "failure", detail: "VM build failed", diagnostics: problems });
  }
  if (result.blob === undefined || result.module === null || result.entry === null) {
    return Promise.resolve({ lines: [], status: "failure", detail: "VM build produced no program blob", diagnostics: problems });
  }

  const lines: Array<Line> = [];
  const { promise, resolve } = Promise.withResolvers<Execution>();
  const revision = ++vmRunSeq;
  let settled = false;
  let stopTimer: ReturnType<typeof setTimeout> | undefined;

  const finish = (status: string, message: string): void => {
    if (settled) return;
    settled = true;
    if (stopTimer !== undefined) clearTimeout(stopTimer);
    signal.removeEventListener("abort", abort);
    if (activeVmRun?.revision === revision) activeVmRun = undefined;
    resolve({ lines, status, detail: message, diagnostics: problems });
  };

  const abort = (): void => {
    stopTimer = setTimeout(() => {
      resetVmRunner();
      finish("stopped", "cleanup did not finish within 1000 ms");
    }, 1000);
    try {
      vmRunnerWorker?.postMessage({ action: "cancel", revision } satisfies VmRunnerRequest);
    } catch {
      resetVmRunner();
      finish("stopped", "");
    }
  };

  signal.addEventListener("abort", abort, { once: true });
  try {
    const worker = ensureVmRunner();
    activeVmRun = {
      revision,
      onReply(reply) {
        if (reply.stream === "stdout" || reply.stream === "stderr") {
          lines.push({ stream: reply.stream, text: reply.text });
        } else {
          finish(reply.status, reply.detail);
        }
      },
      onError(message) {
        finish("failure", message);
      },
    };
    const msg: VmRunnerRequest = {
      action: "run",
      revision,
      blob: result.blob,
      module: result.module,
      entry: result.entry,
      rootModule: result.rootModule,
      rootName: result.rootName,
      mode: result.mode,
      ...(prepared.filter ? { filter: prepared.filter } : {}),
    };
    worker.postMessage(msg, [result.blob]);
  } catch (error) {
    resetVmRunner();
    finish("failure", detail(error));
  }
  return promise;
};

/** Execute one prepared result in the existing isolated, terminable runner or lazy VM worker. */
export const runPrepared = async (prepared: PreparedRun, signal: AbortSignal): Promise<Execution> => {
  if (prepared.engine === "vm") return runPreparedVm(prepared, signal);
  const { built: result, generation } = prepared;
  const problems = result.diagnostics;
  if (signal.aborted || generation !== previewGeneration) return { lines: [], status: "stopped", detail: "", diagnostics: problems };
  if (result.files === null) return { lines: [], status: "invalid", detail: "", diagnostics: problems };
  const entry = prepared.tests !== undefined ? result.tests?.entry : result.entry;
  if (entry == null) return { lines: [], status: prepared.tests !== undefined ? "no-tests" : "no-main", detail: "", diagnostics: problems };
  const program: Program = { files: result.files, entry, ...(prepared.tests !== undefined ? { tests: { module: result.tests!.module, options: prepared.tests } } : {}) };
  const ui = prepared.tests === undefined && needsPreview(program.files, program.entry);
  const lines: Array<Line> = [];
  const { promise, resolve } = Promise.withResolvers<Execution>();
  let settled = false;
  let close = (): void => { };
  let stopWorker: (() => void) | undefined;
  let stopping = false;
  let stopTimer: ReturnType<typeof setTimeout> | undefined;
  const finish = (status: string, detail: string): void => {
    if (settled) return;
    settled = true;
    if (stopTimer !== undefined) clearTimeout(stopTimer);
    signal.removeEventListener("abort", abort);
    if (status !== "preview") close();
    resolve({ lines, status, detail, diagnostics: problems });
  };
  const abort = (): void => {
    if (stopWorker === undefined) { finish("stopped", ""); return; }
    stopping = true;
    // Cooperative interruption joins fixture/hook cleanup. A blocked JS body
    // cannot handle messages, so the disposable worker still has a hard bound.
    stopTimer = setTimeout(() => finish("stopped", "cleanup did not finish within 1000 ms"), 1000);
    try { stopWorker(); } catch (error) { finish("failure", detail(error)); }
  };
  signal.addEventListener("abort", abort, { once: true });
  const receive = (message: Message, start: () => void): void => {
    if (message.stream === "ready") start();
    else if (message.stream === "mounted" && ui) finish("preview", "0");
    // a program with an interface that has mounted it and not failed is running
    else if (message.stream === "exit") finish(stopping ? "stopped" : ui && message.code === 0 ? "preview" : "exit", stopping ? "" : String(message.code));
    else if (message.stream === "crash") finish("failure", message.text);
    else if (message.stream === "stdout" || message.stream === "stderr") lines.push({ stream: message.stream, text: message.text });
  };
  try {
    if (ui) {
      const frame = await openFrame(generation);
      if (settled || signal.aborted) {
        frame.remove();
        return promise;
      }
      const listen = (event: MessageEvent): void => {
        const message = event.source === frame.contentWindow ? fromFrame(event.data) : undefined;
        if (message === undefined) return;
        if (settled) {
          if (message.stream === "stdout" || message.stream === "stderr" || message.stream === "crash") {
            previewMessages.push({ stream: message.stream, text: message.text });
            notify("fp-runtime");
          }
          return;
        }
        receive(message, () => frame.contentWindow?.postMessage(program, "*"));
      };
      close = () => {
        removeEventListener("message", listen);
        if (disposePreview === close) disposePreview = undefined;
        frame.remove();
      };
      disposePreview = close;
      addEventListener("message", listen);
    } else {
      const worker = new Worker(new URL("./worker.ts", import.meta.url), { type: "module" });
      close = () => worker.terminate();
      if (prepared.tests !== undefined) stopWorker = () => worker.postMessage({ action: "stop" });
      worker.onmessage = (event: MessageEvent<Message>) => receive(event.data, () => { });
      worker.onerror = (event) => finish("failure", event.error instanceof Error ? detail(event.error) : event.message);
      worker.onmessageerror = () => finish("failure", "The worker returned an unreadable message");
      worker.postMessage(program);
    }
  } catch (error) {
    finish("failure", detail(error));
  }
  return promise;
};

/** Execute a checked emit, replacing a preview only when execution actually starts. */
export const runBuilt = (built: Built, signal: AbortSignal): Promise<Execution> => {
  closePreview();
  return runPrepared({ built, generation: previewGeneration }, signal);
};

/** Native suites, including hidden exercise suites, always run in a fresh worker. */
export const runTestsBuilt = (built: Built, options: BrowserTestOptions, signal: AbortSignal): Promise<Execution> => {
  closePreview();
  return runPrepared({ built, generation: previewGeneration, tests: options }, signal);
};

/** Configure a prepared emit without a second compilation. */
export const prepareTests = async (source: string, profile: string, filter: string, list: boolean, signal: AbortSignal): Promise<PreparedJsRun> =>
  ({ ...await prepareRun(source, profile, signal), tests: { filter, list, timeout: 1000 } });

/** Shared exercise consumers can supply source containing their hidden suites. */
export const runTestSuites = async (source: string, options: BrowserTestOptions, signal: AbortSignal): Promise<Execution> =>
  runTestsBuilt(await request<Built>({ action: "build", source, profile: "debug" }, signal), options, signal);

/** Builds and runs a test module that the selected project does not have, against all its modules. */
export const runProjectTests = async (suite: string, options: BrowserTestOptions, signal: AbortSignal): Promise<Execution> =>
  runTestsBuilt(await request<Built>({ action: "build", source: suite, profile: "debug" }, signal, ""), options, signal);

/** Build and run under one caller's signal. */
export const run = async (source: string, profile: string, signal: AbortSignal): Promise<Execution> => {
  try {
    return await runPrepared(await prepareRun(source, profile, signal), signal);
  } catch (error) {
    if (signal.aborted) return { lines: [], status: "stopped", detail: "", diagnostics: [] };
    throw error;
  }
};
