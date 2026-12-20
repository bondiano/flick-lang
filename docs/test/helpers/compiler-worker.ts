export class WorkerHarness {
  static instances: WorkerHarness[] = [];
  readonly url: string | URL | undefined;
  readonly messages: Array<{ id: number; action: string; source?: string }> = [];
  readonly rawMessages: Array<{ readonly data: unknown; readonly transfer: ReadonlyArray<unknown> }> = [];
  onmessage: ((event: { data: unknown }) => void) | undefined;
  onerror: ((event: { error?: Error; message?: string; filename?: string }) => void) | undefined;
  terminated = false;

  constructor(url?: string | URL) {
    this.url = url;
    WorkerHarness.instances.push(this);
  }
  postMessage(message: unknown, transfer: ReadonlyArray<unknown> = []): void {
    this.rawMessages.push({ data: message, transfer });
    if (typeof message === "object" && message !== null && "action" in message && "id" in message) {
      this.messages.push(message as { id: number; action: string; source?: string });
    }
  }
  terminate(): void { this.terminated = true; }
  reply(id: number, result: unknown): void { this.onmessage?.({ data: { id, result } }); }
  emit(data: unknown): void { this.onmessage?.({ data }); }
  crash(): void { this.onerror?.({ error: new Error("compiler offline"), message: "compiler offline" }); }
}
