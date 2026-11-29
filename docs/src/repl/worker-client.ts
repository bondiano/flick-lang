// Typed request/response client wrapper for Web Workers with stdout/stderr streaming.

/** Minimal Web Worker surface so Node tests can inject deterministic workers. */
export interface WorkerPort<TReq, TEvent> {
  onmessage: ((event: MessageEvent<TEvent>) => void) | null;
  onerror: ((event: ErrorEvent) => void) | null;
  postMessage(message: TReq): void;
  terminate(): void;
}

interface PendingCall {
  readonly resolve: (value: unknown) => void;
  readonly reject: (reason: unknown) => void;
}

export interface StreamableWorkerEvent {
  readonly stream?: string | undefined;
  readonly id?: number | undefined;
  readonly ok?: boolean | undefined;
  readonly result?: unknown;
  readonly error?: string | undefined;
  readonly text?: string | undefined;
}

export class WorkerClient<TOp extends { readonly action: string }, TEvent extends StreamableWorkerEvent> {
  private readonly spawn: () => WorkerPort<TOp & { readonly id: number }, TEvent>;
  private readonly onStdout: ((text: string) => void) | undefined;
  private readonly onStderr: ((text: string) => void) | undefined;
  private worker: WorkerPort<TOp & { readonly id: number }, TEvent> | undefined;
  private seq = 0;
  private readonly pending = new Map<number, PendingCall>();

  constructor(
    spawn: () => WorkerPort<TOp & { readonly id: number }, TEvent>,
    onStdout?: (text: string) => void,
    onStderr?: (text: string) => void,
  ) {
    this.spawn = spawn;
    this.onStdout = onStdout;
    this.onStderr = onStderr;
  }

  get alive(): boolean {
    return this.worker !== undefined;
  }

  private ensureWorker(): WorkerPort<TOp & { readonly id: number }, TEvent> {
    if (this.worker !== undefined) return this.worker;
    const w = this.spawn();
    w.onmessage = (event: MessageEvent<TEvent>) => {
      const data = event.data;
      if (data.stream === "stdout" && typeof data.text === "string") {
        this.onStdout?.(data.text);
        return;
      }
      if (data.stream === "stderr" && typeof data.text === "string") {
        this.onStderr?.(data.text);
        return;
      }
      if (typeof data.id === "number") {
        const call = this.pending.get(data.id);
        if (call === undefined) return;
        this.pending.delete(data.id);
        if (data.ok) call.resolve(data.result);
        else call.reject(new Error(data.error ?? "worker request failed"));
      }
    };
    w.onerror = (event) => {
      const msg = event.error instanceof Error ? event.error.message : (event.message || "worker crashed");
      this.terminateWithError(new Error(msg));
    };
    this.worker = w;
    return w;
  }

  request<T>(op: TOp): Promise<T> {
    const w = this.ensureWorker();
    const id = ++this.seq;
    const { promise, resolve, reject } = Promise.withResolvers<T>();
    this.pending.set(id, {
      resolve: (v) => resolve(v as T),
      reject,
    });
    w.postMessage({ ...op, id });
    return promise;
  }

  terminateWithError(error: Error): void {
    const w = this.worker;
    this.worker = undefined;
    w?.terminate();
    for (const call of this.pending.values()) call.reject(error);
    this.pending.clear();
  }

  terminate(): void {
    this.terminateWithError(new Error("worker terminated"));
  }
}
