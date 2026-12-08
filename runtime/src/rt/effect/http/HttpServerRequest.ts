// `Http.ServerRequest` on Flick's own runtime: a request is the
// `ServerRequest` of `../../http/model.ts`, its body read as Effect's
// `HttpServerRequest` reads it, with conversions to and from `ClientRequest`.
import { type Option, none, some } from "../../../core/data.ts";
import { codecDecode } from "../../codec.ts";
import type { Run } from "../../fiber.ts";
import {
  type Body,
  type RequestSource,
  type ServerRequest,
  bodyEmpty,
  bodyStream,
  methodToFlick,
} from "../../http/model.ts";
import { readBytes, readJson, readText, readUrlParams, withMaxBodySize } from "../../http/request.ts";
import { fromWebReadableStream } from "../../node/streams.ts";
import { type Redacted, redactedReveal } from "../../redacted.ts";
import type { Witness } from "../../schema.ts";
import { flickParseHeader } from "./Cookies.ts";
import { type Headers, flickToUnknown as headersToUnknown, set as setHeader } from "./Headers.ts";
import { ClientRequest, clientRequestOf, toUrl as clientToUrl } from "./HttpClientRequest.ts";
import { type UrlParams, flickToRecord, flickToUnknown } from "./UrlParams.ts";

export const flickMethod = (self: ServerRequest) => methodToFlick(self.method);
export const flickUrl = (self: ServerRequest): string => self.url;
export const flickOriginalUrl = (self: ServerRequest): string => self.originalUrl;
export const flickHeaders = (self: ServerRequest): Headers => self.headers;
export const flickRemoteAddress = (self: ServerRequest): Option<string> => self.remoteAddress;

/** The cookies of the `Cookie` header, the first of a name kept. */
export const flickCookies = (self: ServerRequest): ReadonlyArray<readonly [string, Redacted<string>]> =>
  flickParseHeader(self.headers["cookie"] ?? "");

export const cookieRecord = (self: ServerRequest): Readonly<Record<string, string>> =>
  Object.freeze(Object.fromEntries(flickCookies(self).map(([k, v]) => [k, redactedReveal(v)])));

/** The parameters of the query of the request's URL. */
export const flickSearchParams = (self: ServerRequest): UrlParams => [...new URL(self.url, "http://localhost").searchParams];

/** Each query key with its values, following the adapter's object enumeration order. */
export const flickSearchParamsFromUrl = (url: URL): ReadonlyArray<readonly [string, ReadonlyArray<string>]> =>
  Object.entries(Object.fromEntries(flickToRecord([...url.searchParams])));

export const flickText = (self: ServerRequest): Run => readText(self);
export const flickJson = (self: ServerRequest): Run => readJson(self);
export const flickUrlParamsBody = (self: ServerRequest): Run => readUrlParams(self);

export function* flickBytes(self: ServerRequest): Run {
  const bytes: unknown = yield readBytes(self);
  return bytes instanceof Uint8Array ? Array.from(bytes) : [];
}

export const flickWithMaxBodySize = withMaxBodySize;

/** The full URL of the request, its host from the `Host` header. */
export const toURL = (self: ServerRequest): Option<URL> => {
  const host = self.headers["host"] ?? "localhost";
  const protocol = /^https:/i.test(self.originalUrl) ? "https" : "http";
  // a leading `//` would replace the host
  const url = self.url.startsWith("/") ? `.${self.url}` : self.url;
  return URL.canParse(url, `${protocol}://${host}`) ? some(new URL(url, `${protocol}://${host}`)) : none;
};

export const flickSchemaCookies = (codec: Witness, self: ServerRequest): unknown => codecDecode(codec, cookieRecord(self));

export const flickSchemaHeaders = (codec: Witness, self: ServerRequest): unknown => codecDecode(codec, headersToUnknown(self.headers));

export const flickSchemaSearchParams = (codec: Witness, self: ServerRequest): unknown =>
  codecDecode(codec, flickToUnknown(flickSearchParams(self)));

export function* flickSchemaBodyJson(codec: Witness, self: ServerRequest): Run {
  return yield codecDecode(codec, yield readJson(self));
}

export const flickSchemaBodyUrlParams = (codec: Witness, self: ServerRequest): Run =>
  readUrlParams(self, (params) => codecDecode(codec, flickToUnknown(params)));

const methodHasBody = (method: string): boolean =>
  method !== "GET" && method !== "HEAD" && method !== "OPTIONS" && method !== "TRACE";

const removeHost = (url: string): string => {
  if (url.startsWith("/")) return url;
  const schemeEnd = url.indexOf("//");
  const start = schemeEnd === -1 ? 0 : schemeEnd + 2;
  const slash = url.indexOf("/", start);
  return slash === -1 ? "/" : url.slice(slash);
};

const clientBodies = /*#__PURE__*/ new WeakMap<ServerRequest, Body>();

/** `Http.ServerRequest.to_client_request`. */
export const toClientRequest = (self: ServerRequest): ClientRequest => {
  const headers = self.headers;
  let body: Body = bodyEmpty;
  if (methodHasBody(self.method)) {
    const saved = clientBodies.get(self);
    if (saved !== undefined) {
      body = saved;
    } else {
      const contentType = headers["content-type"];
      const rawLength = headers["content-length"];
      const parsedLen = rawLength === undefined ? undefined : Number.parseInt(rawLength, 10);
      const contentLength = parsedLen !== undefined && Number.isFinite(parsedLen) && parsedLen >= 0 ? parsedLen : undefined;
      const stream = fromWebReadableStream(
        () =>
          new ReadableStream<Uint8Array>({
            async start(controller) {
              try {
                const bytes = await self.source.read(undefined, new AbortController().signal);
                if (bytes.length > 0) controller.enqueue(bytes);
                controller.close();
              } catch (err) {
                controller.error(err);
              }
            },
          }),
        (chunk) => Array.from(chunk),
        (err) => err,
      );
      body = bodyStream(stream, "bytes", contentType, contentLength);
    }
  }
  const full = toURL(self);
  if (full._tag === "Some") {
    const u = full.value;
    const params: UrlParams = [...u.searchParams];
    const hash: Option<string> = u.hash.length > 1 ? some(u.hash.slice(1)) : none;
    const clean = new URL(u);
    clean.search = "";
    clean.hash = "";
    return new ClientRequest(self.method, clean.href, params, hash, headers, body);
  }
  return new ClientRequest(self.method, self.url, [], none, headers, body);
};

const bytesSource = (read: (signal: AbortSignal) => Promise<Uint8Array>): RequestSource => {
  let promise: Promise<Uint8Array> | undefined;
  return Object.freeze({
    read: (maxBytes: number | undefined, signal: AbortSignal) => {
      promise ??= read(signal);
      if (maxBytes === undefined) return promise;
      return promise.then((bytes) => {
        if (bytes.length > maxBytes) throw new Error("maxBytes exceeded");
        return bytes;
      });
    },
  });
};

/** `Http.ServerRequest.from_client_request`. */
export const fromClientRequest = (req: ClientRequest): ServerRequest => {
  const c = clientRequestOf(req);
  const full = clientToUrl(c);
  const originalUrl = full._tag === "Some" ? full.value.href : c.url;
  const url = removeHost(originalUrl);
  let headers = c.headers;
  let source: RequestSource;
  if (c.body._tag === "Empty") {
    source = bytesSource(() => Promise.resolve(new Uint8Array(0)));
  } else if (c.body._tag === "Uint8Array") {
    const bytes = c.body.body;
    source = bytesSource(() => Promise.resolve(bytes));
  } else if (c.body._tag === "FormData") {
    const web = new Response(c.body.formData);
    const ct = web.headers.get("content-type");
    if (ct !== null) headers = setHeader("content-type", ct)(headers);
    source = bytesSource(async () => new Uint8Array(await web.arrayBuffer()));
  } else if (c.body._tag === "Stream") {
    const streamBody = c.body;
    source = Object.freeze({
      read: () => Promise.resolve(new Uint8Array(0)),
      stream: { stream: streamBody.stream, mode: streamBody.mode },
    });
  } else if (c.body._tag === "Raw" && c.body.body instanceof Uint8Array) {
    const bytes = c.body.body;
    source = bytesSource(() => Promise.resolve(bytes));
  } else {
    source = bytesSource(() => Promise.resolve(new Uint8Array(0)));
  }
  const serverReq: ServerRequest = Object.freeze({
    method: c.method,
    url,
    originalUrl,
    headers,
    remoteAddress: none,
    source,
  });
  clientBodies.set(serverReq, c.body);
  return serverReq;
};
