// `Http.ClientRequest` on Flick's own runtime: immutable request values with
// all 48 bindings matching `packages/http/src/Http/ClientRequest.fl`.
import { type Data, type Option, none, optionalArg, some } from "../../../core/data.ts";
import { constructorName } from "../../../tags.ts";
import { codecEncode } from "../../codec.ts";
import type { Run } from "../../fiber.ts";
import {
  type Body,
  bodyBytes,
  bodyEmpty,
  bodyFormData,
  bodyStream,
  bodyText as makeBodyText,
  methodFromFlick,
  methodToFlick,
  updateHeaders as updateBodyHeaders,
} from "../../http/model.ts";
import { nodeZlib } from "../../node/builtins.ts";
import { type Redacted, redactedReveal } from "../../redacted.ts";
import type { Witness } from "../../schema.ts";
import { type RtStream, streamOf } from "../../stream/pull_core.ts";
import {
  type Headers,
  empty as headersEmpty,
  remove as headerRemove,
  set as headerSet,
  setAll as headerSetAll,
} from "./Headers.ts";
import { formData as makeFormData, jsonText } from "./HttpBody.ts";
import { flickMake as makeUrl } from "./Url.ts";
import {
  type UrlParams,
  append as paramAppend,
  appendAll as paramAppendAll,
  empty as paramsEmpty,
  set as paramSet,
  setAll as paramSetAll,
  toString as paramsToString,
} from "./UrlParams.ts";

type Pairs = ReadonlyArray<readonly [string, string]>;

export interface FlickOptions {
  readonly urlParams: Option<Pairs>;
  readonly hash: Option<string>;
  readonly headers: Option<Pairs>;
  readonly body: Option<Body>;
  readonly accept: Option<string>;
  readonly acceptJson: boolean;
}

/** `Http.ClientRequest.ClientRequest`. */
export class ClientRequest {
  readonly method: string;
  readonly url: string;
  readonly urlParams: UrlParams;
  readonly hash: Option<string>;
  readonly headers: Headers;
  readonly body: Body;

  constructor(
    method: string,
    url: string,
    urlParams: UrlParams,
    hash: Option<string>,
    headers: Headers,
    body: Body,
  ) {
    this.method = method;
    this.url = url;
    this.urlParams = urlParams;
    this.hash = hash;
    this.headers = headers;
    this.body = body;
    Object.freeze(this);
  }
}

export const clientRequestOf = (value: unknown): ClientRequest => {
  if (value instanceof ClientRequest) return value;
  throw new TypeError("not an Http.ClientRequest of this runtime");
};

const makeReq = (
  method: string,
  url: string,
  urlParams: UrlParams = paramsEmpty,
  hash: Option<string> = none,
  headers: Headers = headersEmpty,
  body: Body = bodyEmpty,
): ClientRequest => new ClientRequest(method, url, urlParams, hash, headers, body);

export const empty: ClientRequest = /*#__PURE__*/ makeReq("GET", "");

export const flickMakeWith = (
  m: Data,
  url: string,
  parts: Pick<ClientRequest, "urlParams" | "hash" | "headers" | "body">,
): ClientRequest => makeReq(methodFromFlick(m), url, parts.urlParams, parts.hash, parts.headers, parts.body);

const ofMethod =
  (method: string) =>
  (url: string): ClientRequest =>
    makeReq(method, url);

export const get = /*#__PURE__*/ ofMethod("GET");
export const query = /*#__PURE__*/ ofMethod("QUERY");
export const post = /*#__PURE__*/ ofMethod("POST");
export const patch = /*#__PURE__*/ ofMethod("PATCH");
export const put = /*#__PURE__*/ ofMethod("PUT");
const del = /*#__PURE__*/ ofMethod("DELETE");
export { del as delete };
export const head = /*#__PURE__*/ ofMethod("HEAD");
export const options = /*#__PURE__*/ ofMethod("OPTIONS");
export const trace = /*#__PURE__*/ ofMethod("TRACE");

export const flickSetMethod = (m: Data, self: ClientRequest): ClientRequest => {
  const c = clientRequestOf(self);
  return makeReq(methodFromFlick(m), c.url, c.urlParams, c.hash, c.headers, c.body);
};

export const setHeader =
  (name: string, value: string) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    return makeReq(c.method, c.url, c.urlParams, c.hash, headerSet(name, value)(c.headers), c.body);
  };

export const setHeaders =
  (input: Pairs) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    return makeReq(c.method, c.url, c.urlParams, c.hash, headerSetAll(input)(c.headers), c.body);
  };

export const updateHeaders =
  (f: (headers: Headers) => Headers) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    return makeReq(c.method, c.url, c.urlParams, c.hash, f(c.headers), c.body);
  };

export const removeHeader =
  (name: string) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    return makeReq(c.method, c.url, c.urlParams, c.hash, headerRemove(name)(c.headers), c.body);
  };

export const basicAuth =
  (user: string, password: Redacted<string>) =>
  (self: ClientRequest): ClientRequest =>
    setHeader("Authorization", `Basic ${btoa(`${user}:${redactedReveal(password)}`)}`)(self);

export const bearerToken =
  (token: Redacted<string>) =>
  (self: ClientRequest): ClientRequest =>
    setHeader("Authorization", `Bearer ${redactedReveal(token)}`)(self);

export const accept =
  (mediaType: string) =>
  (self: ClientRequest): ClientRequest =>
    setHeader("Accept", mediaType)(self);

export const acceptJson = (self: ClientRequest): ClientRequest =>
  setHeader("Accept", "application/json")(self);

export const setUrl =
  (url: string) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    return makeReq(c.method, url, c.urlParams, c.hash, c.headers, c.body);
  };

const joinSegments = (first: string, second: string): string => {
  const ends = first.endsWith("/");
  const starts = second.startsWith("/");
  if (ends && starts) return first + second.slice(1);
  if (!ends && !starts) return `${first}/${second}`;
  return first + second;
};

export const prependUrl =
  (prefix: string) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    if (prefix === "") return c;
    return makeReq(c.method, joinSegments(prefix, c.url), c.urlParams, c.hash, c.headers, c.body);
  };

export const appendUrl =
  (path: string) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    if (path === "") return c;
    return makeReq(c.method, joinSegments(c.url, path), c.urlParams, c.hash, c.headers, c.body);
  };

export const updateUrl =
  (f: (url: string) => string) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    return makeReq(c.method, f(c.url), c.urlParams, c.hash, c.headers, c.body);
  };

export const setUrlParam =
  (key: string, value: string) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    return makeReq(c.method, c.url, paramSet(key, value)(c.urlParams), c.hash, c.headers, c.body);
  };

export const setUrlParams =
  (input: Pairs) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    return makeReq(c.method, c.url, paramSetAll(input)(c.urlParams), c.hash, c.headers, c.body);
  };

export const appendUrlParam =
  (key: string, value: string) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    return makeReq(c.method, c.url, paramAppend(key, value)(c.urlParams), c.hash, c.headers, c.body);
  };

export const appendUrlParams =
  (input: Pairs) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    return makeReq(c.method, c.url, paramAppendAll(input)(c.urlParams), c.hash, c.headers, c.body);
  };

export const setHash =
  (hash: string) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    return makeReq(c.method, c.url, c.urlParams, some(hash), c.headers, c.body);
  };

export const removeHash = (self: ClientRequest): ClientRequest => {
  const c = clientRequestOf(self);
  return makeReq(c.method, c.url, c.urlParams, none, c.headers, c.body);
};

export const setBody =
  (body: Body) =>
  (self: ClientRequest): ClientRequest => {
    const c = clientRequestOf(self);
    return makeReq(c.method, c.url, c.urlParams, c.hash, updateBodyHeaders(c.headers, body), body);
  };

export const flickModify = (o: FlickOptions, self: ClientRequest): ClientRequest => {
  let c = clientRequestOf(self);
  if (o.headers._tag === "Some") c = setHeaders(o.headers.value)(c);
  if (o.urlParams._tag === "Some") c = setUrlParams(o.urlParams.value)(c);
  if (o.hash._tag === "Some" && o.hash.value !== "") c = setHash(o.hash.value)(c);
  if (o.body._tag === "Some") c = setBody(o.body.value)(c);
  if (o.accept._tag === "Some" && o.accept.value !== "") c = accept(o.accept.value)(c);
  if (o.acceptJson) c = acceptJson(c);
  return c;
};

export const flickMake = (m: Data, url: string, o: FlickOptions): ClientRequest =>
  flickModify(o, makeReq(methodFromFlick(m), url));

export const flickCompressBody = (
  algorithm: Data,
  minSize: Option<number>,
  self: ClientRequest,
): ClientRequest => {
  const c = clientRequestOf(self);
  if (Object.hasOwn(c.headers, "content-encoding") || c.body._tag !== "Uint8Array") return c;
  const least = minSize._tag === "Some" ? minSize.value : 1024;
  if (c.body.contentLength < least) return c;
  const algName = constructorName(algorithm._tag);
  const zlib = nodeZlib();
  const compressed =
    algName === "Deflate" ? zlib.deflateSync(c.body.body) : zlib.gzipSync(c.body.body);
  const encoding = algName === "Deflate" ? "deflate" : "gzip";
  const nextBody = bodyBytes(new Uint8Array(compressed), c.body.contentType);
  return setHeader("content-encoding", encoding)(setBody(nextBody)(c));
};

export const flickBodyUint8Array = (
  bytes: ReadonlyArray<number>,
  contentType: Option<string>,
  self: ClientRequest,
): ClientRequest => setBody(bodyBytes(Uint8Array.from(bytes), optionalArg(contentType)))(self);

export const bodyText =
  (text: string, contentType?: string) =>
  (self: ClientRequest): ClientRequest =>
    setBody(makeBodyText(text, contentType))(self);

export const flickBodyJson = (value: unknown, self: ClientRequest): ClientRequest =>
  setBody(makeBodyText(jsonText(value), "application/json"))(self);

export function* flickSchemaBodyJson(codec: Witness, value: unknown, self: ClientRequest): Run {
  return flickBodyJson(yield codecEncode(codec, value), self);
}

export const bodyUrlParams =
  (input: Pairs) =>
  (self: ClientRequest): ClientRequest =>
    setBody(makeBodyText(paramsToString(input), "application/x-www-form-urlencoded"))(self);

export const flickBodyFormData = (pairs: Pairs, self: ClientRequest): ClientRequest =>
  setBody(bodyFormData(makeFormData(pairs)))(self);

export const flickBodyStream = (
  chunks: RtStream,
  contentType: Option<string>,
  contentLength: Option<number>,
  self: ClientRequest,
): ClientRequest =>
  setBody(bodyStream(streamOf(chunks), "bytes", optionalArg(contentType), optionalArg(contentLength)))(self);

export const toUrl = (self: ClientRequest): Option<URL> => {
  const c = clientRequestOf(self);
  const res = makeUrl(c.url, c.urlParams, c.hash);
  return res._tag === "Success" ? some(res.success) : none;
};

export const flickMethod = (self: ClientRequest): Data => methodToFlick(clientRequestOf(self).method);
export const flickUrl = (self: ClientRequest): string => clientRequestOf(self).url;
export const flickUrlParams = (self: ClientRequest): UrlParams => clientRequestOf(self).urlParams;
export const flickHash = (self: ClientRequest): Option<string> => clientRequestOf(self).hash;
export const flickHeaders = (self: ClientRequest): Headers => clientRequestOf(self).headers;
export const flickBody = (self: ClientRequest): Body => clientRequestOf(self).body;
