// `Http.ClientError.HttpClientError` constructors and transient-error check
// on Flick's own runtime, redacting URL secrets through `UrlParams`.
import { type Option, none, some } from "../../../core/data.ts";
import { tag } from "../../../tags.ts";
import { methodToFlick } from "../../http/model.ts";
import { flickRedactUrl, redactedNames } from "./UrlParams.ts";

const ERROR = /*#__PURE__*/ tag("Http.ClientError.HttpClientError.HttpClientError");
const TRANSPORT = /*#__PURE__*/ tag("Http.ClientError.ClientErrorReason.TransportError");
const INVALID_URL = /*#__PURE__*/ tag("Http.ClientError.ClientErrorReason.InvalidUrlError");
const STATUS_CODE = /*#__PURE__*/ tag("Http.ClientError.ClientErrorReason.StatusCodeError");
const DECODE = /*#__PURE__*/ tag("Http.ClientError.ClientErrorReason.DecodeError");

const REQUEST_REASON: Readonly<Record<"TransportError" | "InvalidUrlError", string>> = {
  TransportError: TRANSPORT,
  InvalidUrlError: INVALID_URL,
};

const RESPONSE_REASON: Readonly<Record<"StatusCodeError" | "DecodeError", string>> = {
  StatusCodeError: STATUS_CODE,
  DecodeError: DECODE,
};

const TRANSIENT_STATUSES = /*#__PURE__*/ new Set([408, 429, 500, 502, 503, 504]);

const optDesc = (description: string | undefined, cause?: unknown): Option<string> => {
  const text =
    description ?? (cause instanceof Error ? cause.message : typeof cause === "string" ? cause : undefined);
  return text === undefined ? none : some(text);
};

export interface RequestLike {
  readonly method: string;
  readonly url: string;
}

export interface ResponseLike {
  readonly request: RequestLike;
  readonly status: number;
}

export const requestError = (
  reason: "TransportError" | "InvalidUrlError",
  request: RequestLike,
  description?: string,
  cause?: unknown,
) => ({
  _tag: ERROR,
  _0: {
    _tag: REQUEST_REASON[reason],
    _0: {
      method: methodToFlick(request.method),
      url: flickRedactUrl(redactedNames(), request.url),
      description: optDesc(description, cause),
    },
  },
});

export const responseError = (
  reason: "StatusCodeError" | "DecodeError",
  response: ResponseLike,
  description?: string,
  cause?: unknown,
) => ({
  _tag: ERROR,
  _0: {
    _tag: RESPONSE_REASON[reason],
    _0: {
      method: methodToFlick(response.request.method),
      url: flickRedactUrl(redactedNames(), response.request.url),
      status: response.status | 0,
      description: optDesc(description, cause),
    },
  },
});

export const isTransientStatus = (status: number): boolean => TRANSIENT_STATUSES.has(status);

export const isTransientClientError = (err: unknown): boolean => {
  if (typeof err !== "object" || err === null) return false;
  if (Reflect.get(err, "_tag") !== ERROR) return false;
  const reason: unknown = Reflect.get(err, "_0");
  if (typeof reason !== "object" || reason === null) return false;
  const rtag: unknown = Reflect.get(reason, "_tag");
  if (rtag === TRANSPORT) return true;
  if (rtag === STATUS_CODE) {
    const details: unknown = Reflect.get(reason, "_0");
    if (typeof details === "object" && details !== null) {
      const status: unknown = Reflect.get(details, "status");
      return typeof status === "number" && TRANSIENT_STATUSES.has(status);
    }
  }
  return false;
};
