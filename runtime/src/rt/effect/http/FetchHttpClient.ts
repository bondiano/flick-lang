// `Http.FetchClient.layer` on Flick's own runtime, backed by global `fetch`
// with fiber-interruption cancellation via `AbortSignal`.
import type { Readable } from "node:stream";

import { type Run } from "../../fiber.ts";
import { type Layer, constant } from "../../layer.ts";
import { foreignAsync } from "../../owner.ts";
import { runCollect } from "../../stream/stream_core.ts";
import { fromSetCookie } from "./Cookies.ts";
import { fromInput } from "./Headers.ts";
import { clientOfTransport, clientServiceImpl } from "./HttpClient.ts";
import { requestError } from "./HttpClientError.ts";
import type { ClientRequest } from "./HttpClientRequest.ts";
import { ClientResponse } from "./HttpClientResponse.ts";

const textEncoder = /*#__PURE__*/ new TextEncoder();

const isReadable = (value: unknown): value is Readable =>
  typeof value === "object" &&
  value !== null &&
  typeof Reflect.get(value, "pipe") === "function" &&
  typeof Reflect.get(value, "destroy") === "function";

const readNodeReadable = async (readable: Readable): Promise<Uint8Array<ArrayBuffer>> => {
  const chunks: Array<Uint8Array> = [];
  let total = 0;
  for await (const chunk of readable) {
    const buf =
      chunk instanceof Uint8Array
        ? chunk
        : typeof chunk === "string"
          ? textEncoder.encode(chunk)
          : new Uint8Array(0);
    chunks.push(buf);
    total += buf.length;
  }
  const out = new Uint8Array(new ArrayBuffer(total));
  let at = 0;
  for (const c of chunks) {
    out.set(c, at);
    at += c.length;
  }
  return out;
};

const concatStreamChunks = (chunks: ReadonlyArray<unknown>, mode: "bytes" | "text"): Uint8Array<ArrayBuffer> => {
  const parts: Array<Uint8Array> = [];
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
    parts.push(buf);
    total += buf.length;
  }
  const out = new Uint8Array(new ArrayBuffer(total));
  let at = 0;
  for (const part of parts) {
    out.set(part, at);
    at += part.length;
  }
  return out;
};

const stripFragment = (href: string): string => {
  const hash = href.indexOf("#");
  return hash === -1 ? href : href.slice(0, hash);
};

function* fetchTransport(request: ClientRequest, url: URL): Run {
  const initHeaders = new Headers();
  const isForm = request.body._tag === "FormData";
  for (const [k, v] of Object.entries(request.headers)) {
    if (k === "content-length") continue;
    if (isForm && k === "content-type") continue;
    initHeaders.set(k, v);
  }

  let bodyInit: BodyInit | undefined;
  switch (request.body._tag) {
    case "Empty":
      bodyInit = undefined;
      break;
    case "Uint8Array":
      bodyInit = new Uint8Array(request.body.body);
      break;
    case "FormData":
      bodyInit = request.body.formData;
      break;
    case "Stream": {
      // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- runCollect returns chunk array
      const chunks = (yield runCollect(request.body.stream)) as ReadonlyArray<unknown>;
      bodyInit = concatStreamChunks(chunks, request.body.mode);
      break;
    }
    case "Raw": {
      const raw = request.body.body;
      if (raw instanceof Uint8Array) {
        bodyInit = new Uint8Array(raw);
      } else if (typeof raw === "string") {
        bodyInit = raw;
      } else if (isReadable(raw)) {
        // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- foreignAsync resolves to Uint8Array<ArrayBuffer>
        bodyInit = (yield foreignAsync(
          () => readNodeReadable(raw),
          (err) => requestError("TransportError", request, undefined, err),
        )) as Uint8Array<ArrayBuffer>;
      }
      break;
    }
  }

  const init: RequestInit = {
    method: request.method,
    headers: initHeaders,
  };
  if (bodyInit !== undefined && request.method !== "GET" && request.method !== "HEAD") {
    init.body = bodyInit;
  }

  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- foreignAsync resolves to Response
  const response = (yield foreignAsync(
    (signal) => fetch(url.href, { ...init, signal }),
    (err) => requestError("TransportError", request, undefined, err),
  )) as Response;

  const setCookies =
    typeof response.headers.getSetCookie === "function" ? response.headers.getSetCookie() : [];
  const pairs: Array<[string, string]> = [];
  response.headers.forEach((value, name) => {
    pairs.push([name, value]);
  });
  const headers = fromInput(pairs);
  const cookies = fromSetCookie(setCookies);
  const finalUrl = stripFragment(response.url || url.href);
  return new ClientResponse(request, response.status, headers, cookies, finalUrl, {
    kind: "web",
    response,
  });
}

export const fetchClient = /*#__PURE__*/ clientOfTransport(fetchTransport);

/** `Http.FetchClient.layer`. */
export const flickLayer = (key: object): Layer => constant([[key, clientServiceImpl(fetchClient)]]);
