// An HTTP server on Node.js, owned as the adapter owns one: `ownedServer`
// listens for the owner of the caller's scope. Each request runs in a fiber
// of its own, with the evidence of the call and an owner of the request that
// closes once the response is sent. Closing the scope's owner first stops
// admission (a new request gets 503) and waits for the requests that are
// running, at most the grace period on the fiber's clock; then it closes the
// connections, interrupts what is left and waits for its cleanup, all in the
// owner's closing phase, before its finalizers release anything.
import type * as Http from "node:http";

import { type Option, none, some } from "../../core/data.ts";
import { type Exit, Raise, fail } from "../cause.ts";
import { type Clock, clock } from "../clock.ts";
import { type Headers } from "../effect/http/Headers.ts";
import {
  type Fiber,
  type Run,
  Suspend,
  asExit,
  atMask,
  awaitFiber,
  currentCtx,
  currentFiber,
  exitOf,
  forkNow,
  isRun,
  owned,
} from "../fiber.ts";
import { Owner, closeOwn, traceOpen } from "../owner.ts";
import {
  CLIENT_ABORT,
  type RequestSource,
  type ServerRequest,
  ServerResponse,
  WITH_URL,
  causeResponse,
  emptyResponse,
  serveError,
} from "./model.ts";
import { nodeHttp, nodeStream, pendingContinue, teardownBody, writeContinue, writeResponse, writeStreamResponse } from "./write.ts";

/** Where a server listens, and how long closing waits for running requests. */
export interface ServeOptions {
  readonly host: string;
  readonly port: number;
  readonly graceMillis: number;
}

/** A listening server: where it listens. */
export interface Server {
  readonly host: string;
  readonly port: number;
}

/** What answers a request: a response, or a call that gives one. */
export type App = (request: ServerRequest) => unknown;

const concat = (chunks: ReadonlyArray<Uint8Array>, length: number): Uint8Array => {
  if (chunks.length === 1 && chunks[0] !== undefined) return chunks[0];
  const out = new Uint8Array(length);
  let at = 0;
  for (const chunk of chunks) {
    out.set(chunk, at);
    at += chunk.length;
  }
  return out;
};

/** Reads the body once; past the limit it drains the rest, so the response can still go out. */
const readAll = (request: Http.IncomingMessage, response: Http.ServerResponse, maxBytes: number | undefined, signal: AbortSignal): Promise<Uint8Array> =>
  new Promise((resolve, reject) => {
    writeContinue(request, response);
    const { finished } = nodeStream();
    const chunks: Array<Uint8Array> = [];
    let bytes = 0;
    const cleanup = finished(request, { readable: true, writable: false }, (error) => {
      request.off("data", onData);
      signal.removeEventListener("abort", onAbort);
      cleanup();
      if (error) {
        request.destroy();
        reject(error);
        return;
      }
      resolve(concat(chunks, bytes));
    });
    function stop(error: unknown): void {
      request.off("data", onData);
      signal.removeEventListener("abort", onAbort);
      cleanup();
      const done = finished(request, { readable: true, writable: false }, () => done());
      request.resume();
      reject(error instanceof Error ? error : new Error(String(error)));
    }
    function onAbort(): void {
      stop(signal.reason);
    }
    function onData(chunk: Uint8Array): void {
      chunks.push(chunk);
      bytes += chunk.length;
      if (maxBytes !== undefined && bytes > maxBytes) stop(new Error("maxBytes exceeded"));
    }
    signal.addEventListener("abort", onAbort, { once: true });
    if (signal.aborted) {
      onAbort();
      return;
    }
    request.on("data", onData);
  });

const nodeSource = (request: Http.IncomingMessage, response: Http.ServerResponse): RequestSource => {
  let read: Promise<Uint8Array> | undefined;
  return Object.freeze({ read: (maxBytes: number | undefined, signal: AbortSignal) => (read ??= readAll(request, response, maxBytes, signal)) });
};

const absoluteTarget = (url: string): URL | undefined => {
  if (url.charCodeAt(0) === 47) return undefined;
  if (!/^https?:\/\//i.test(url)) return undefined;
  return URL.canParse(url) ? new URL(url) : undefined;
};

/** Builds frozen null-prototype `Http.Headers` in one pass over Node's parsed headers. */
const buildHeaders = (request: Http.IncomingMessage, target: URL | undefined): Headers => {
  const out: Record<string, string> = {};
  Object.setPrototypeOf(out, null);
  const raw = request.headers;
  for (const name of Object.keys(raw)) {
    const value = raw[name];
    if (value !== undefined) out[name.toLowerCase()] = Array.isArray(value) ? value.join(", ") : value;
  }
  if (target !== undefined) out["host"] = target.host;
  return Object.freeze(out);
};

class NodeServerRequest implements ServerRequest {
  readonly method: string;
  readonly url: string;
  private readonly req: Http.IncomingMessage;
  private readonly res: Http.ServerResponse;
  private readonly rawUrl: string;
  private readonly target: URL | undefined;
  private _headers: Headers | undefined;
  private _originalUrl: string | undefined;
  private _remoteAddress: Option<string> | undefined;
  private _source: RequestSource | undefined;

  constructor(
    req: Http.IncomingMessage,
    res: Http.ServerResponse,
    method: string,
    url: string,
    rawUrl: string,
    target: URL | undefined,
  ) {
    this.req = req;
    this.res = res;
    this.method = method;
    this.url = url;
    this.rawUrl = rawUrl;
    this.target = target;
  }

  get headers(): Headers {
    return (this._headers ??= buildHeaders(this.req, this.target));
  }

  get originalUrl(): string {
    if (this._originalUrl === undefined) {
      const host = this.req.headers.host;
      const encrypted = Reflect.get(Object(this.req.socket), "encrypted") === true;
      this._originalUrl =
        this.rawUrl[0] !== "/" || host === undefined
          ? this.rawUrl
          : `${encrypted ? "https" : "http"}://${host}${this.rawUrl}`;
    }
    return this._originalUrl;
  }

  get remoteAddress(): Option<string> {
    if (this._remoteAddress === undefined) {
      const remote = this.req.socket.remoteAddress;
      this._remoteAddress = remote === undefined ? none : some(remote);
    }
    return this._remoteAddress;
  }

  get source(): RequestSource {
    return (this._source ??= nodeSource(this.req, this.res));
  }

  [WITH_URL](url: string): ServerRequest {
    const copy = new NodeServerRequest(this.req, this.res, this.method, url, this.rawUrl, this.target);
    copy._headers = this._headers;
    copy._originalUrl = this._originalUrl;
    copy._remoteAddress = this._remoteAddress;
    copy._source = this._source;
    return copy;
  }
}

/** The request as the handler sees it; an absolute target's authority wins over `Host`. */
export const fromNode = (request: Http.IncomingMessage, response: Http.ServerResponse): ServerRequest => {
  const raw = request.url ?? "/";
  const target = absoluteTarget(raw);
  const rawMethod = request.method ?? "GET";
  const method = rawMethod === "GET" || rawMethod === "POST" ? rawMethod : rawMethod.toUpperCase();
  const url = target === undefined ? raw : target.pathname + target.search;
  return new NodeServerRequest(request, response, method, url, raw, target);
};

/** Answers the request with `app` in `reqOwner` (already installed in the fiber's context), and closes that owner once the response is out. */
function* respond(
  app: App,
  request: ServerRequest,
  req: Http.IncomingMessage,
  out: Http.ServerResponse,
  reqOwner: Owner,
): Run {
  const exit: Exit = asExit(yield exitOf(() => atMask(0, () => app(request))));
  const answer =
    exit.cause !== undefined
      ? causeResponse(exit.cause)
      : exit.value instanceof ServerResponse
        ? exit.value
        : emptyResponse({ status: 500 });
  // an interruption stops a body still going out, and the owner closes all the same
  if (answer.body._tag === "Stream") {
    yield exitOf(() => atMask(0, () => writeStreamResponse(req, out, request.method, answer)));
  } else {
    const controller =
      answer.body._tag === "Raw" || answer.body._tag === "FormData" ? new AbortController() : undefined;
    const sending = writeResponse(req, out, request.method, answer, controller?.signal);
    if (sending !== undefined) {
      yield exitOf(() =>
        atMask(0, () =>
          new Suspend((resolve) => {
            void sending.then(resolve);
            return () => controller?.abort();
          })),
      );
    }
  }
  // a failure of the request's cleanup has no one to go to, as with the adapter
  const closed = closeOwn(reqOwner, exit);
  if (isRun(closed)) yield closed;
  return undefined;
}

/** Waits for `close` to end every connection, at most `millis` on the fiber's clock. */
const drained = (node: Http.Server, millis: number, servingClock: Clock): Suspend =>
  new Suspend((resolve, reject) => {
    let done = false;
    let stop: (() => void) | undefined;
    const finish = (error?: Error): void => {
      if (done) return;
      done = true;
      stop?.();
      if (error === undefined) resolve(undefined);
      else reject(error);
    };
    node.close(finish);
    if (millis <= 0) finish();
    else if (Number.isFinite(millis)) stop = servingClock.timer(millis, () => finish());
    return () => {
      done = true;
      stop?.();
    };
  });

function* shutdownServer(
  state: { closing: boolean },
  node: Http.Server,
  graceMillis: number,
  servingClock: ReturnType<typeof clock>,
  requests: Set<Fiber>,
): Run {
  if (state.closing) return undefined;
  state.closing = true;
  if (node.listening) yield drained(node, graceMillis, servingClock);
  node.closeAllConnections();
  const by = currentFiber().id;
  for (const fiber of requests) fiber.interrupt(by);
  for (const fiber of requests) yield awaitFiber(fiber);
  return undefined;
}

/**
 * Listens for `app` until the owner of the call closes. A failure to listen
 * is a typed `ServeError`.
 */
export function* ownedServer(options: ServeOptions, app: App): Run {
  const ctx = currentCtx();
  const owner = ctx.owner;
  if (owner === undefined) throw new TypeError("a server needs the owner of a scope");
  if (!owner.open) throw new Error("the owner is closing: it admits no new servers");
  const servingClock = clock();
  const servingFiber = currentFiber();
  servingFiber.mask++;
  try {
    const { createServer } = nodeHttp();
    const node = createServer();
    const requests = new Set<Fiber>();
    const state = { closing: false };
    const handle = (req: Http.IncomingMessage, out: Http.ServerResponse): void => {
      const http1 = req.httpVersionMajor === 1;
      const onFinish = (): void => {
        if (http1) teardownBody(req, out);
        if (state.closing) setImmediate(() => node.closeIdleConnections());
      };
      if (http1) out.prependOnceListener("finish", onFinish);
      if (state.closing) {
        if (!http1) out.once("finish", onFinish);
        const rawMethod = req.method ?? "GET";
        const method = rawMethod === "GET" || rawMethod === "POST" ? rawMethod : rawMethod.toUpperCase();
        void writeResponse(req, out, method, emptyResponse({ status: 503 }));
        return;
      }
      const request = fromNode(req, out);
      const reqOwner = new Owner(owner.defects);
      traceOpen(reqOwner, owner, "request");
      const fiber = forkNow(() => respond(app, request, req, out, reqOwner), owned(ctx, reqOwner), 1);
      if (fiber.exit === undefined) {
        if (!http1) out.once("finish", onFinish);
        requests.add(fiber);
        const onClose = (): void => {
          if (!out.writableEnded) fiber.interrupt(CLIENT_ABORT);
        };
        out.on("close", onClose);
        fiber.observe(() => {
          requests.delete(fiber);
          out.off("close", onClose);
        });
      }
    };
    node.on("request", handle);
    node.on("checkContinue", (req: Http.IncomingMessage, out: Http.ServerResponse) => {
      pendingContinue.add(req);
      handle(req, out);
    });
    yield new Suspend((resolve, reject) => {
      const onError = (error: Error): void => reject(new Raise(fail(serveError(error))));
      node.once("error", onError);
      node.listen({ host: options.host, port: options.port }, () => {
        node.off("error", onError);
        resolve(undefined);
      });
      return () => {
        node.off("error", onError);
        node.close();
      };
    });
    const shutdown = (): unknown => shutdownServer(state, node, options.graceMillis, servingClock, requests);
    if (!owner.onClose(shutdown)) yield shutdown();
    const address = node.address();
    return Object.freeze(
      typeof address === "object" && address !== null ? { host: address.address, port: address.port } : { host: String(address), port: 0 },
    );
  } finally {
    servingFiber.mask--;
  }
}
