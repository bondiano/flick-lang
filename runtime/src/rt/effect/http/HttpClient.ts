// `Http.Client` on Flick's own runtime: client pipeline, combinators, retry
// policies, redirect following, cookie jar, and tracing settings matching all
// 27 bindings of `packages/http/src/Http/Client.fl`.
import { type Data, none, some } from "../../../core/data.ts";
import { constructorName } from "../../../tags.ts";
import { type Cell, refGet, refSet } from "../../builtins.ts";
import { fail, failed, isFail, raise, succeeded, unwinds } from "../../cause.ts";
import { type Duration, fromMillis } from "../../duration.ts";
import { type Run, Under, asExit, currentCtx, extend, lookup } from "../../fiber.ts";
import { caught } from "../../fiber_ops.ts";
import { type Layer, memoizable, scoped } from "../../layer.ts";
import { repeatOrElse, retry as retrySchedule, scheduleFromOptions } from "../../schedule.ts";
import {
  DEFAULT_SPAN_OPTIONS,
  annotateSpanCause,
  closeSpan,
  openSpan,
} from "../Tracer.ts";
import { type Schedule, Schedule as ScheduleClass, forever, outOf } from "../Schedule.ts";
import {
  type Cookies,
  merge as cookiesMerge,
  toCookieHeader,
} from "./Cookies.ts";
import { isTransientClientError, isTransientStatus, requestError, responseError } from "./HttpClientError.ts";
import {
  ClientRequest,
  clientRequestOf,
  removeHeader,
  setBody,
  setHeader,
  setHeaders,
} from "./HttpClientRequest.ts";
import {
  ClientResponse,
  clientResponseOf,
  flickFilterStatus as filterResponseStatus,
  flickFilterStatusOk as filterResponseStatusOk,
} from "./HttpClientResponse.ts";
import { bodyEmpty } from "../../http/model.ts";
import { flickMake as makeUrl } from "./Url.ts";

// Fiber-local keys matching Effect's `HttpClient` references.
const TRACER_DISABLED_WHEN = /*#__PURE__*/ Object.freeze({ key: "effect/http/HttpClient/TracerDisabledWhen" });
const TRACER_HEADER_FILTER = /*#__PURE__*/ Object.freeze({ key: "effect/http/HttpClient/TracerHeaderFilter" });
const TRACER_PROPAGATION = /*#__PURE__*/ Object.freeze({ key: "effect/http/HttpClient/TracerPropagationEnabled" });
const SPAN_NAME_GENERATOR = /*#__PURE__*/ Object.freeze({ key: "effect/http/HttpClient/SpanNameGenerator" });

export type Transport = (request: ClientRequest, url: URL) => unknown;

/** `Http.Client.Client`: request preparation (`pre`) and execution (`post`). */
export class RtHttpClient {
  readonly pre: (request: ClientRequest) => unknown;
  readonly post: (prepared: () => unknown) => unknown;

  constructor(pre: (request: ClientRequest) => unknown, post: (prepared: () => unknown) => unknown) {
    this.pre = pre;
    this.post = post;
  }
}

export const clientOf = (value: unknown): RtHttpClient => {
  if (value instanceof RtHttpClient) return value;
  throw new TypeError("not an Http.Client of this runtime");
};

const withPre = (c: RtHttpClient, pre: (request: ClientRequest) => unknown): RtHttpClient =>
  new RtHttpClient(pre, c.post);

const withPost = (c: RtHttpClient, f: (task: () => unknown) => unknown): RtHttpClient =>
  new RtHttpClient(c.pre, (prepared) => f(() => c.post(prepared)));

export const flickExecute = (client: RtHttpClient, request: ClientRequest): unknown => {
  const c = clientOf(client);
  return c.post(() => c.pre(request));
};

// ---------------------------------------------------------------------------
// Transport wrapper with URL validation & client tracing spans
// ---------------------------------------------------------------------------

function* runTransport(send: Transport, prepared: () => unknown): Run {
  const request = clientRequestOf(yield prepared());
  const built = makeUrl(request.url, request.urlParams, request.hash);
  if (built._tag !== "Success") {
    return raise(fail(requestError("InvalidUrlError", request, "")));
  }
  const url = built.success;

  const disabledWhen = lookup(TRACER_DISABLED_WHEN);
  if (typeof disabledWhen === "function" && Reflect.apply(disabledWhen, undefined, [request]) === true) {
    return yield send(request, url);
  }

  const nameGen = lookup(SPAN_NAME_GENERATOR);
  const spanName =
    typeof nameGen === "function" ? String(Reflect.apply(nameGen, undefined, [request])) : request.method;
  const opened = openSpan(spanName, { ...DEFAULT_SPAN_OPTIONS, kind_: "client" });

  let outgoing = request;
  const propagate = lookup(TRACER_PROPAGATION);
  if (propagate !== false) {
    const b3 =
      opened.span.parent !== undefined
        ? `${opened.span.traceId}-${opened.span.spanId}-1-${opened.span.parent.spanId}`
        : `${opened.span.traceId}-${opened.span.spanId}-1`;
    outgoing = setHeaders([
      ["b3", b3],
      ["traceparent", `00-${opened.span.traceId}-${opened.span.spanId}-01`],
    ])(outgoing);
  }

  const ctx = opened.services.reduce((c, [k, v]) => extend(c, k, v), currentCtx());
  const exit = asExit(yield caught(() => new Under(ctx, () => send(outgoing, url))));
  if (exit.cause !== undefined) {
    closeSpan(opened, exit);
    const annotated = annotateSpanCause(opened, exit.cause);
    return raise(annotated ?? exit.cause);
  }
  const response = clientResponseOf(exit.value);
  if (response.status >= 400 && response.status < 600) {
    closeSpan(opened, failed(fail(responseError("StatusCodeError", response))));
  } else {
    closeSpan(opened, succeeded(response));
  }
  return response;
}

export const clientOfTransport = (send: Transport): RtHttpClient =>
  new RtHttpClient(
    (request) => request,
    (prepared) => runTransport(send, prepared),
  );

export const make = (f: (request: ClientRequest, url: URL) => unknown): RtHttpClient =>
  clientOfTransport((request, url) => f(request, url));

export const makeWith = (
  post: (prepared: () => unknown) => unknown,
  pre: (request: ClientRequest) => unknown,
): RtHttpClient => new RtHttpClient(pre, post);

// ---------------------------------------------------------------------------
// Combinators
// ---------------------------------------------------------------------------

function* transformStep(
  c: RtHttpClient,
  f: (response: () => unknown, request: ClientRequest) => unknown,
  prepared: () => unknown,
): Run {
  const request = clientRequestOf(yield prepared());
  return yield f(() => c.post(() => request), request);
}

export const transform =
  (f: (response: () => unknown, request: ClientRequest) => unknown) =>
  (client: RtHttpClient): RtHttpClient => {
    const c = clientOf(client);
    return new RtHttpClient(c.pre, (prepared) => transformStep(c, f, prepared));
  };

export const transformResponse =
  (f: (response: () => unknown) => unknown) =>
  (client: RtHttpClient): RtHttpClient =>
    withPost(clientOf(client), f);

function* catchStep(task: () => unknown, f: (err: unknown) => unknown): Run {
  const exit = asExit(yield caught(task));
  if (exit.cause === undefined) return exit.value;
  if (unwinds(exit.cause) || !exit.cause.reasons.every(isFail)) return raise(exit.cause);
  const first = exit.cause.reasons.find(isFail);
  return first === undefined ? raise(exit.cause) : yield f(first.error);
}

const catchClient =
  (f: (err: unknown) => unknown) =>
  (client: RtHttpClient): RtHttpClient =>
    withPost(clientOf(client), (task) => catchStep(task, f));
export { catchClient as catch };

function* tapErrorStep(task: () => unknown, f: (err: unknown) => unknown): Run {
  const exit = asExit(yield caught(task));
  if (exit.cause === undefined) return exit.value;
  if (!unwinds(exit.cause) && exit.cause.reasons.every(isFail)) {
    const first = exit.cause.reasons.find(isFail);
    if (first !== undefined) yield f(first.error);
  }
  return raise(exit.cause);
}

export const tapError =
  (f: (err: unknown) => unknown) =>
  (client: RtHttpClient): RtHttpClient =>
    withPost(clientOf(client), (task) => tapErrorStep(task, f));

function* filterOrElseStep(
  task: () => unknown,
  f: (r: ClientResponse) => boolean,
  orElse: (r: ClientResponse) => unknown,
): Run {
  const res = clientResponseOf(yield task());
  return f(res) ? res : yield orElse(res);
}

export const filterOrElse =
  (f: (r: ClientResponse) => boolean, orElse: (r: ClientResponse) => unknown) =>
  (client: RtHttpClient): RtHttpClient =>
    withPost(clientOf(client), (task) => filterOrElseStep(task, f, orElse));

function* filterOrFailStep(
  task: () => unknown,
  f: (r: ClientResponse) => boolean,
  orFail: (r: ClientResponse) => unknown,
): Run {
  const res = clientResponseOf(yield task());
  if (f(res)) return res;
  return raise(fail(orFail(res)));
}

export const filterOrFail =
  (f: (r: ClientResponse) => boolean, orFail: (r: ClientResponse) => unknown) =>
  (client: RtHttpClient): RtHttpClient =>
    withPost(clientOf(client), (task) => filterOrFailStep(task, f, orFail));

function* filterStatusStep(task: () => unknown, f: (status: number) => boolean): Run {
  return filterResponseStatus(f, clientResponseOf(yield task()));
}

export const flickFilterStatus = (f: (status: number) => boolean, client: RtHttpClient): RtHttpClient =>
  withPost(clientOf(client), (task) => filterStatusStep(task, f));

function* filterStatusOkStep(task: () => unknown): Run {
  return filterResponseStatusOk(clientResponseOf(yield task()));
}

export const flickFilterStatusOk = (client: RtHttpClient): RtHttpClient =>
  withPost(clientOf(client), filterStatusOkStep);

function* mapReqStep(c: RtHttpClient, f: (req: ClientRequest) => unknown, request: ClientRequest): Run {
  const prepared = clientRequestOf(yield c.pre(request));
  return yield f(prepared);
}

export const mapRequest =
  (f: (req: ClientRequest) => ClientRequest) =>
  (client: RtHttpClient): RtHttpClient => {
    const c = clientOf(client);
    return withPre(c, (req) => mapReqStep(c, f, req));
  };

export const mapRequestEffect =
  (f: (req: ClientRequest) => unknown) =>
  (client: RtHttpClient): RtHttpClient => {
    const c = clientOf(client);
    return withPre(c, (req) => mapReqStep(c, f, req));
  };

export const mapRequestInput =
  (f: (req: ClientRequest) => ClientRequest) =>
  (client: RtHttpClient): RtHttpClient => {
    const c = clientOf(client);
    return withPre(c, (req) => c.pre(f(req)));
  };

function* mapReqInputEffectStep(
  c: RtHttpClient,
  f: (req: ClientRequest) => unknown,
  request: ClientRequest,
): Run {
  const next = clientRequestOf(yield f(request));
  return yield c.pre(next);
}

export const mapRequestInputEffect =
  (f: (req: ClientRequest) => unknown) =>
  (client: RtHttpClient): RtHttpClient => {
    const c = clientOf(client);
    return withPre(c, (req) => mapReqInputEffectStep(c, f, req));
  };

function* tapResponseStep(task: () => unknown, f: (res: ClientResponse) => unknown): Run {
  const res = clientResponseOf(yield task());
  yield f(res);
  return res;
}

export const tap =
  (f: (res: ClientResponse) => unknown) =>
  (client: RtHttpClient): RtHttpClient =>
    withPost(clientOf(client), (task) => tapResponseStep(task, f));

function* tapRequestStep(c: RtHttpClient, f: (req: ClientRequest) => unknown, request: ClientRequest): Run {
  const prepared = clientRequestOf(yield c.pre(request));
  yield f(prepared);
  return prepared;
}

export const tapRequest =
  (f: (req: ClientRequest) => unknown) =>
  (client: RtHttpClient): RtHttpClient => {
    const c = clientOf(client);
    return withPre(c, (req) => tapRequestStep(c, f, req));
  };

export const retry =
  (schedule: Schedule) =>
  (client: RtHttpClient): RtHttpClient =>
    withPost(clientOf(client), (task) => retrySchedule(schedule)(task));

const RETRY_AFTER_SECONDS = /^\d+(?:\.\d+)?$/;

const retryAfterDelay = (now: number, header: string | undefined): Duration | undefined => {
  if (header === undefined) return undefined;
  const trimmed = header.trim();
  if (RETRY_AFTER_SECONDS.test(trimmed)) {
    const secs = Number.parseFloat(trimmed);
    if (!Number.isFinite(secs)) return undefined;
    return fromMillis(Math.max(secs * 1000, 1));
  }
  const at = Date.parse(trimmed);
  if (Number.isNaN(at)) return undefined;
  return fromMillis(Math.max(at - now, 1));
};

function* retryAfterStep(
  innerStep: (now: number, input: unknown) => Run,
  now: number,
  input: unknown,
): Run {
  const [output, delay, done] = outOf(yield innerStep(now, input));
  if (done || !(input instanceof ClientResponse)) return [output, delay, done];
  const after = retryAfterDelay(now, input.headers["retry-after"]);
  if (after !== undefined && after.millis > delay.millis) return [output, after, false];
  return [output, delay, false];
}

const withRetryAfter = (base: Schedule): Schedule =>
  new ScheduleClass(() => {
    const step = base.start();
    return (now, input) => retryAfterStep(step, now, input);
  });

const failWith = (err: unknown): never => raise(fail(err));

export const flickRetryTransient = (
  on: Data,
  times: number,
  client: RtHttpClient,
): RtHttpClient => {
  const mode = constructorName(on._tag);
  const base = withRetryAfter(forever);
  const repeats = scheduleFromOptions(
    base,
    (r) => r instanceof ClientResponse && isTransientStatus(r.status),
    times,
  );
  const retries = scheduleFromOptions(base, isTransientClientError, times);
  return withPost(clientOf(client), (task) => {
    let runTask = task;
    if (mode !== "ErrorsOnly") {
      const inner = runTask;
      runTask = () => repeatOrElse(repeats, failWith)(inner);
    }
    if (mode !== "ResponseOnly") {
      const inner = runTask;
      runTask = () => retrySchedule(retries)(inner);
    }
    return runTask();
  });
};

const cookiesOf = (value: unknown): Cookies => {
  if (typeof value === "object" && value !== null) {
    // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- Ref holds a typed Http.Cookies.Cookies record
    return value as Cookies;
  }
  throw new TypeError("expected Http.Cookies.Cookies in Ref");
};

export const flickWithCookiesRef = (cell: Cell, client: RtHttpClient): RtHttpClient => {
  const withReqCookies = mapRequestInput((req) => {
    const header = toCookieHeader(cookiesOf(refGet(cell)));
    return header === "" ? req : setHeader("cookie", header)(req);
  })(client);
  return tap((res) => {
    refSet(cell, cookiesMerge(res.cookies)(cookiesOf(refGet(cell))));
  })(withReqCookies);
};

export const withScope = (client: RtHttpClient): RtHttpClient => clientOf(client);

const requestWithUrl = (c: ClientRequest, u: URL): ClientRequest => {
  const params = [...u.searchParams];
  const hash = u.hash.length > 1 ? some(u.hash.slice(1)) : none;
  const clean = new URL(u);
  clean.search = "";
  clean.hash = "";
  return new ClientRequest(c.method, clean.href, params, hash, c.headers, c.body);
};

function* followRedirectsLoop(
  c: RtHttpClient,
  most: number,
  initialPrepared: () => unknown,
): Run {
  let prepared = initialPrepared;
  for (let redirects = 0; ; redirects++) {
    let current: ClientRequest | undefined;
    const res = clientResponseOf(
      yield c.post(() => capturePrepared(prepared, (req) => {
        current = req;
      })),
    );
    const location = res.headers["location"];
    if (res.status < 300 || res.status >= 400 || !location || redirects >= most) {
      return res;
    }
    const target = new URL(location, res.request.url);
    let next = current ?? res.request;
    if (
      ((res.status === 301 || res.status === 302) && next.method === "POST") ||
      (res.status === 303 && next.method !== "GET" && next.method !== "HEAD")
    ) {
      next = setBody(bodyEmpty)(
        new ClientRequest("GET", next.url, next.urlParams, next.hash, next.headers, next.body),
      );
    }
    const sameOrigin = URL.canParse(res.request.url) && new URL(res.request.url).origin === target.origin;
    if (!sameOrigin) {
      next = removeHeader("cookie")(removeHeader("proxy-authorization")(removeHeader("authorization")(next)));
    }
    const updated = requestWithUrl(next, target);
    prepared = () => updated;
  }
}

function* capturePrepared(
  prepared: () => unknown,
  save: (req: ClientRequest) => void,
): Run {
  const req = clientRequestOf(yield prepared());
  save(req);
  return req;
}

export const followRedirects =
  (limit?: number) =>
  (client: RtHttpClient): RtHttpClient => {
    const most = limit ?? 10;
    const c = clientOf(client);
    return new RtHttpClient(c.pre, (prepared) => followRedirectsLoop(c, most, prepared));
  };

// ---------------------------------------------------------------------------
// Tracer settings & service layer
// ---------------------------------------------------------------------------

export const flickWithTracerDisabledWhen = (
  f: (req: ClientRequest) => boolean,
  task: () => unknown,
): Under => new Under(extend(currentCtx(), TRACER_DISABLED_WHEN, f), task);

export const flickWithTracerHeaderFilter = (
  f: (name: string) => (phase: string) => boolean,
  task: () => unknown,
): Under => new Under(extend(currentCtx(), TRACER_HEADER_FILTER, f), task);

export const flickWithTracerPropagation = (on: boolean, task: () => unknown): Under =>
  new Under(extend(currentCtx(), TRACER_PROPAGATION, on), task);

export const flickWithSpanNameGenerator = (
  f: (req: ClientRequest) => string,
  task: () => unknown,
): Under => new Under(extend(currentCtx(), SPAN_NAME_GENERATOR, f), task);

export interface HttpClientService {
  readonly client: (unit: undefined) => RtHttpClient;
}

export const clientServiceImpl = (client: RtHttpClient): HttpClientService => ({
  client: () => client,
});

function* buildClientLayer(key: object, into: Parameters<typeof scoped>[0], task: () => unknown): Run {
  const client = clientOf(yield scoped(into, task));
  return [[key, clientServiceImpl(client)]];
}

/** `Http.Client.layer_of`. */
export const flickLayer = (key: object, task: () => unknown): Layer =>
  memoizable((_memo, into) => buildClientLayer(key, into, task));
