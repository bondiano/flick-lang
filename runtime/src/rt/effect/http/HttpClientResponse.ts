// `Http.ClientResponse` on Flick's own runtime: immutable response metadata
// with lazy cached body reads and rt-stream streaming, matching all 18
// bindings of `packages/http/src/Http/ClientResponse.fl`.
import { type Option, none, some } from "../../../core/data.ts";
import { fail, raise } from "../../cause.ts";
import { codecDecode } from "../../codec.ts";
import type { Run } from "../../fiber.ts";
import { foreignAsync } from "../../owner.ts";
import type { Witness } from "../../schema.ts";
import { fromWebReadableStream } from "../../node/streams.ts";
import type { RtStream } from "../../stream/pull_core.ts";
import { fromArray } from "../../stream/stream_basic.ts";
import { runCollect, streamEmpty } from "../../stream/stream_core.ts";
import { mapError } from "../../stream/channel_control.ts";
import { onChannel } from "../../stream/stream_core.ts";
import type { Cookies } from "./Cookies.ts";
import { type Headers, flickToUnknown as headersToUnknown } from "./Headers.ts";
import { responseError } from "./HttpClientError.ts";
import type { ClientRequest } from "./HttpClientRequest.ts";
import { type UrlParams, flickToUnknown as paramsToUnknown } from "./UrlParams.ts";

const utf8Decoder = /*#__PURE__*/ new TextDecoder("utf-8", { ignoreBOM: false });
const formDecoder = /*#__PURE__*/ new TextDecoder("utf-8", { ignoreBOM: true });

export type ResponseBodySource =
  | { readonly kind: "bytes"; readonly bytes: Uint8Array }
  | { readonly kind: "web"; readonly response: Response }
  | { readonly kind: "stream"; readonly stream: RtStream; readonly mode: "bytes" | "text" }
  | { readonly kind: "asyncBytes"; readonly read: (signal: AbortSignal) => Promise<Uint8Array> };

/** `Http.ClientResponse.ClientResponse`. */
export class ClientResponse {
  readonly request: ClientRequest;
  readonly status: number;
  readonly headers: Headers;
  readonly cookies: Cookies;
  readonly url: string;
  readonly source: ResponseBodySource;
  private cached: Uint8Array | undefined = undefined;
  private cachedError: unknown = undefined;
  private hasCachedError = false;
  private streamConsumed = false;

  constructor(
    request: ClientRequest,
    status: number,
    headers: Headers,
    cookies: Cookies,
    url: string,
    source: ResponseBodySource,
  ) {
    this.request = request;
    this.status = status | 0;
    this.headers = headers;
    this.cookies = cookies;
    this.url = url;
    this.source = source;
  }

  getCachedBytes(): Uint8Array | undefined {
    return this.cached;
  }

  setCachedBytes(bytes: Uint8Array): void {
    this.cached = bytes;
  }

  setCachedError(err: unknown): void {
    this.hasCachedError = true;
    this.cachedError = err;
  }

  getCachedError(): readonly [unknown] | undefined {
    return this.hasCachedError ? [this.cachedError] : undefined;
  }

  markStreamConsumed(): boolean {
    if (this.streamConsumed) return false;
    this.streamConsumed = true;
    return true;
  }
}

export const clientResponseOf = (value: unknown): ClientResponse => {
  if (value instanceof ClientResponse) return value;
  throw new TypeError("not an Http.ClientResponse of this runtime");
};

const decodeFail = (res: ClientResponse, err: unknown): unknown =>
  responseError("DecodeError", res, undefined, err);

const textEncoder = /*#__PURE__*/ new TextEncoder();

const concatChunks = (chunks: ReadonlyArray<unknown>, mode: "bytes" | "text"): Uint8Array => {
  const bufs: Array<Uint8Array> = [];
  let total = 0;
  for (let i = 0; i < chunks.length; i++) {
    const item = chunks[i];
    const buf =
      mode === "text"
        ? textEncoder.encode(String(item))
        : item instanceof Uint8Array
          ? item
          : Array.isArray(item)
            ? Uint8Array.from(item)
            : new Uint8Array(0);
    bufs.push(buf);
    total += buf.length;
  }
  const out = new Uint8Array(total);
  let at = 0;
  for (const buf of bufs) {
    out.set(buf, at);
    at += buf.length;
  }
  return out;
};

function* readAllBytes(res: ClientResponse): Run {
  const cached = res.getCachedBytes();
  if (cached !== undefined) return cached;
  const err = res.getCachedError();
  if (err !== undefined) return raise(fail(decodeFail(res, err[0])));

  const src = res.source;
  if (src.kind === "bytes") {
    res.setCachedBytes(src.bytes);
    return src.bytes;
  }
  if (src.kind === "web") {
    // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- foreignAsync resolves to ArrayBuffer
    const buf = (yield foreignAsync(
      () => src.response.arrayBuffer(),
      (e) => {
        res.setCachedError(e);
        return decodeFail(res, e);
      },
    )) as ArrayBuffer;
    const bytes = new Uint8Array(buf);
    res.setCachedBytes(bytes);
    return bytes;
  }
  if (src.kind === "asyncBytes") {
    // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- foreignAsync resolves to Uint8Array
    const bytes = (yield foreignAsync(
      (signal) => src.read(signal),
      (e) => {
        res.setCachedError(e);
        return decodeFail(res, e);
      },
    )) as Uint8Array;
    res.setCachedBytes(bytes);
    return bytes;
  }
  // Stream source
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- runCollect returns array of chunks
  const chunks = (yield runCollect(
    onChannel(src.stream, (ch) => mapError((e) => decodeFail(res, e))(ch)),
  )) as ReadonlyArray<unknown>;
  const bytes = concatChunks(chunks, src.mode);
  res.setCachedBytes(bytes);
  return bytes;
}

export const flickStatus = (self: ClientResponse): number => clientResponseOf(self).status;
export const flickHeaders = (self: ClientResponse): Headers => clientResponseOf(self).headers;
export const flickCookies = (self: ClientResponse): Cookies => clientResponseOf(self).cookies;
export const flickUrl = (self: ClientResponse): string => clientResponseOf(self).url;
export const flickRequest = (self: ClientResponse): ClientRequest => clientResponseOf(self).request;

export function* flickText(self: ClientResponse): Run {
  const res = clientResponseOf(self);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- readAllBytes resolves to Uint8Array
  const bytes = (yield readAllBytes(res)) as Uint8Array;
  return utf8Decoder.decode(bytes);
}

export function* flickJson(self: ClientResponse): Run {
  const res = clientResponseOf(self);
  const text = String(yield flickText(res));
  if (text === "") return null;
  try {
    const parsed: unknown = JSON.parse(text);
    return parsed;
  } catch (err) {
    return raise(fail(decodeFail(res, err)));
  }
}

export function* flickUrlParamsBody(self: ClientResponse): Run {
  const res = clientResponseOf(self);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- readAllBytes resolves to Uint8Array
  const bytes = (yield readAllBytes(res)) as Uint8Array;
  const text = formDecoder.decode(bytes);
  try {
    return [...new URLSearchParams(text.replace(/^\?/, "%3F"))];
  } catch (err) {
    return raise(fail(decodeFail(res, err)));
  }
}

export function* flickBytes(self: ClientResponse): Run {
  const res = clientResponseOf(self);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- readAllBytes resolves to Uint8Array
  const bytes = (yield readAllBytes(res)) as Uint8Array;
  return Array.from(bytes);
}

export const flickStream = (self: ClientResponse): RtStream => {
  const res = clientResponseOf(self);
  const cached = res.getCachedBytes();
  if (cached !== undefined) {
    return cached.length === 0 ? streamEmpty : fromArray([Array.from(cached)]);
  }
  const src = res.source;
  if (src.kind === "bytes") {
    return src.bytes.length === 0 ? streamEmpty : fromArray([Array.from(src.bytes)]);
  }
  if (src.kind === "stream" && src.mode === "bytes") {
    return onChannel(src.stream, (ch) => mapError((e) => decodeFail(res, e))(ch));
  }
  if (src.kind === "web") {
    const body = src.response.body;
    if (body === null) return streamEmpty;
    return fromWebReadableStream(
      () => {
        if (!res.markStreamConsumed()) {
          throw new Error("Body is unusable: Body has already been read");
        }
        return body;
      },
      (chunk) => Array.from(chunk),
      (err) => decodeFail(res, err),
    );
  }
  // Fallback for text stream or asyncBytes source
  return fromWebReadableStream(
    () =>
      new ReadableStream<Uint8Array>({
        async start(controller) {
          try {
            if (src.kind === "asyncBytes") {
              const bytes = await src.read(new AbortController().signal);
              if (bytes.length > 0) controller.enqueue(bytes);
            }
            controller.close();
          } catch (err) {
            controller.error(err);
          }
        },
      }),
    (chunk) => Array.from(chunk),
    (err) => decodeFail(res, err),
  );
};

const mediaTypeOf = (contentType: string | undefined): string => {
  if (contentType === undefined) return "";
  const semi = contentType.indexOf(";");
  return (semi === -1 ? contentType : contentType.slice(0, semi)).trim().toLowerCase();
};

export function* flickFormData(self: ClientResponse): Run {
  const res = clientResponseOf(self);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- readAllBytes resolves to Uint8Array
  const bytes = (yield readAllBytes(res)) as Uint8Array;
  const rawCt = res.headers["content-type"];
  const media = mediaTypeOf(rawCt);
  if (media === "application/x-www-form-urlencoded") {
    const text = formDecoder.decode(bytes);
    return [...new URLSearchParams(text.replace(/^\?/, "%3F"))];
  }
  if (media === "multipart/form-data" && rawCt !== undefined) {
    // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- foreignAsync resolves to FormData
    const parsed = (yield foreignAsync(
      () => new Response(new Uint8Array(bytes), { headers: { "content-type": rawCt } }).formData(),
      (err) => decodeFail(res, err),
    )) as FormData;
    const pairs: Array<readonly [string, string]> = [];
    for (const [k, v] of parsed.entries()) {
      if (typeof v === "string") pairs.push([k, v]);
    }
    return pairs;
  }
  return raise(
    fail(
      responseError(
        "DecodeError",
        res,
        'Content-Type was not one of "multipart/form-data" or "application/x-www-form-urlencoded".',
      ),
    ),
  );
}

export const flickFilterStatus = (f: (status: number) => boolean, self: ClientResponse): ClientResponse => {
  const res = clientResponseOf(self);
  if (!f(res.status)) {
    return raise(fail(responseError("StatusCodeError", res, "invalid status code")));
  }
  return res;
};

export const flickFilterStatusOk = (self: ClientResponse): ClientResponse => {
  const res = clientResponseOf(self);
  if (res.status < 200 || res.status >= 300) {
    return raise(fail(responseError("StatusCodeError", res, "non 2xx status code")));
  }
  return res;
};

const schemaInput = (res: ClientResponse, body: Option<unknown>): unknown =>
  Object.freeze({
    status: res.status,
    headers: Object.freeze({ ...res.headers }),
    ...(body._tag === "Some" ? { body: body.value } : {}),
  });

export function* flickSchemaJson(codec: Witness, self: ClientResponse): Run {
  const res = clientResponseOf(self);
  const body: unknown = yield flickJson(res);
  return yield codecDecode(codec, schemaInput(res, some(body)));
}

export const flickSchemaNoBody = (codec: Witness, self: ClientResponse): unknown =>
  codecDecode(codec, schemaInput(clientResponseOf(self), none));

export function* flickSchemaBodyJson(codec: Witness, self: ClientResponse): Run {
  const body: unknown = yield flickJson(clientResponseOf(self));
  return yield codecDecode(codec, body);
}

export function* flickSchemaBodyUrlParams(codec: Witness, self: ClientResponse): Run {
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- flickUrlParamsBody returns UrlParams
  const params = (yield flickUrlParamsBody(clientResponseOf(self))) as UrlParams;
  return yield codecDecode(codec, paramsToUnknown(params));
}

export const flickSchemaHeaders = (codec: Witness, self: ClientResponse): unknown =>
  codecDecode(codec, headersToUnknown(clientResponseOf(self).headers));
