import type { TestContext } from "node:test";

type Waiter = {
  method: string;
  body?: BodyInit | null;
  finish(response: Response): void;
};

export class FakePiping {
  readonly requests: { method: string; url: string }[] = [];
  private readonly waiting = new Map<string, Waiter>();

  pending() { return this.waiting.size; }

  async fetch(input: RequestInfo | URL, init: RequestInit = {}): Promise<Response> {
    const url = input instanceof Request ? input.url : String(input);
    const method = init.method ?? (input instanceof Request ? input.method : "GET");
    this.requests.push({ method, url });
    const signal = init.signal ?? (input instanceof Request ? input.signal : undefined);
    signal?.throwIfAborted();
    if (url === "https://ppng.io/version") return new Response("1.12.9");
    const previous = this.waiting.get(url);
    if (previous?.method === method) return new Response("Busy", { status: 409 });
    const body = init.body ?? (input instanceof Request ? input.body : undefined);
    const success = () => new Response("[INFO] All receiver(s) was/were received successfully.\n");
    if (previous) {
      this.waiting.delete(url);
      if (method === "POST") {
        previous.finish(new Response(body));
        return success();
      }
      previous.finish(success());
      return new Response(previous.body);
    }
    return new Promise((resolve, reject) => {
      const abort = () => {
        this.waiting.delete(url);
        reject(signal?.reason);
      };
      signal?.addEventListener("abort", abort, { once: true });
      this.waiting.set(url, { method, body, finish: response => {
        signal?.removeEventListener("abort", abort);
        resolve(response);
      } });
    });
  }
}

export function installPipeFixture(t: TestContext) {
  const piping = new FakePiping();
  t.mock.method(globalThis, "fetch", piping.fetch.bind(piping));
  return piping;
}
