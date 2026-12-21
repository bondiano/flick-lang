// URL-hash session sharing for the browser REPL (#1031).
// Encodes `{ backend, phrases, packages, source, watches }` as gzip + base64url
// in `#session=...`; a payload missing one of them does not decode. The source
// pane's text and watches come back unsaved, waiting for the user's Save.
// Binary VM images are never placed in share links; `let!` phrases are flagged
// so the host renders them with an explicit "Run" button instead of running
// effects automatically. Exported for reuse by "Open in REPL" (#1034).

import type { ReplBackend } from "./protocol.ts";

export const SHARE_PARAM = "session";
/** The source pane's module, which phrases import. */
export const SOURCE_MODULE = "Scratch";
export const MAX_SHARE_BYTES = 64 * 1024;

export interface SharedReplSession {
  readonly backend: ReplBackend;
  readonly phrases: ReadonlyArray<string>;
  /** The official packages the phrases see. */
  readonly packages: ReadonlyArray<string>;
  /** The source pane's module text; empty when the pane holds nothing of its own. */
  readonly source: string;
  /** The expressions watched over the source pane's module. */
  readonly watches: ReadonlyArray<string>;
}

export type ShareDecodeOutcome =
  | { readonly status: "none" }
  | { readonly status: "ok"; readonly session: SharedReplSession }
  | { readonly status: "invalid" }
  | { readonly status: "too-large" };

interface WireSharePayload {
  readonly backend: ReplBackend;
  readonly phrases: ReadonlyArray<string>;
  readonly packages: ReadonlyArray<string>;
  readonly source: string;
  readonly watches: ReadonlyArray<string>;
}

const isStringList = (value: unknown): value is ReadonlyArray<string> =>
  Array.isArray(value) && value.every((item) => typeof item === "string");

const readBoundedStream = async (stream: ReadableStream<Uint8Array>): Promise<Uint8Array> => {
  const reader = stream.getReader();
  const parts: Array<Uint8Array> = [];
  let total = 0;
  try {
    while (true) {
      const { done, value } = await reader.read();
      if (done) break;
      total += value.length;
      if (total > MAX_SHARE_BYTES) throw new RangeError("shared session exceeds size limit");
      parts.push(value);
    }
  } finally {
    reader.releaseLock();
  }
  const out = new Uint8Array(total);
  let offset = 0;
  for (const part of parts) {
    out.set(part, offset);
    offset += part.length;
  }
  return out;
};

const toBase64Url = (bytes: Uint8Array): string => {
  let binary = "";
  for (const byte of bytes) binary += String.fromCharCode(byte);
  return btoa(binary).replaceAll("+", "-").replaceAll("/", "_").replaceAll("=", "");
};

const fromBase64Url = (encoded: string): Uint8Array => {
  if (encoded.length === 0 || !/^[A-Za-z0-9_-]+$/.test(encoded)) {
    throw new SyntaxError("invalid base64url token");
  }
  const padded = encoded.replaceAll("-", "+").replaceAll("_", "/");
  const binary = atob(padded);
  return Uint8Array.from(binary, (ch) => ch.charCodeAt(0));
};

const toArrayBuffer = (bytes: Uint8Array): ArrayBuffer => {
  const buf = new ArrayBuffer(bytes.byteLength);
  new Uint8Array(buf).set(bytes);
  return buf;
};

/** Compresses a REPL session payload into a URL-safe token (without `#session=`). */
export const encodeReplSharePayload = async (session: SharedReplSession): Promise<string> => {
  const wire: WireSharePayload = {
    backend: session.backend,
    phrases: session.phrases,
    packages: session.packages,
    source: session.source,
    watches: session.watches,
  };
  const raw = new TextEncoder().encode(JSON.stringify(wire));
  if (raw.byteLength > MAX_SHARE_BYTES) {
    throw new RangeError("shared session exceeds size limit");
  }
  const compressed = await readBoundedStream(
    new Blob([toArrayBuffer(raw)]).stream().pipeThrough(new CompressionStream("gzip")),
  );
  return toBase64Url(compressed);
};

/** Builds a `#session=<token>` hash string for a REPL session. */
export const buildReplShareHash = async (session: SharedReplSession): Promise<string> => {
  const token = await encodeReplSharePayload(session);
  return `#${new URLSearchParams({ [SHARE_PARAM]: token }).toString()}`;
};

/** Builds a complete URL carrying the compressed REPL session in its hash. */
export const buildReplShareUrl = async (
  baseUrl: string,
  session: SharedReplSession,
): Promise<string> => {
  const url = new URL(baseUrl);
  url.hash = await buildReplShareHash(session);
  return url.href;
};

/** Decodes a URL hash (with or without leading `#`) into a `SharedReplSession`. */
export const decodeReplShareHash = async (hash: string): Promise<ShareDecodeOutcome> => {
  const rawHash = hash.startsWith("#") ? hash.slice(1) : hash;
  if (rawHash.length === 0) return { status: "none" };
  const params = new URLSearchParams(rawHash);
  const token = params.get(SHARE_PARAM);
  if (token === null) return { status: "none" };
  if (token.length > MAX_SHARE_BYTES) return { status: "too-large" };

  try {
    const compressed = fromBase64Url(token);
    const data = await readBoundedStream(
      new Blob([toArrayBuffer(compressed)]).stream().pipeThrough(new DecompressionStream("gzip")),
    );
    const parsed: unknown = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(data));
    if (typeof parsed !== "object" || parsed === null || Array.isArray(parsed)) {
      return { status: "invalid" };
    }
    const rec = parsed as Record<string, unknown>;
    if ("image" in rec || "imageBytes" in rec || "bytes" in rec) {
      return { status: "invalid" };
    }
    const { backend, phrases, packages, source, watches } = rec;
    if (backend !== "vm" && backend !== "js") return { status: "invalid" };
    if (!isStringList(phrases) || !isStringList(packages) || !isStringList(watches)) {
      return { status: "invalid" };
    }
    if (typeof source !== "string") return { status: "invalid" };
    return { status: "ok", session: { backend, phrases, packages, source, watches } };
  } catch (error) {
    if (error instanceof RangeError) return { status: "too-large" };
    return { status: "invalid" };
  }
};

const skipTrivia = (source: string, start: number): number => {
  let i = start;
  const n = source.length;
  while (i < n) {
    const ch = source.charCodeAt(i);
    if (ch === 32 || ch === 9 || ch === 10 || ch === 13) {
      i++;
      continue;
    }
    if (source.startsWith("--", i) || source.startsWith("///", i)) {
      while (i < n && source.charCodeAt(i) !== 10) i++;
      continue;
    }
    if (source.startsWith("/*", i)) {
      let depth = 1;
      i += 2;
      while (i < n && depth > 0) {
        if (source.startsWith("/*", i)) {
          depth++;
          i += 2;
        } else if (source.startsWith("*/", i)) {
          depth--;
          i += 2;
        } else {
          i++;
        }
      }
      continue;
    }
    break;
  }
  return i;
};

const isIdentContinue = (code: number): boolean =>
  (code >= 48 && code <= 57) ||
  (code >= 65 && code <= 90) ||
  (code >= 97 && code <= 122) ||
  code === 95 ||
  code === 39;

/** Returns `true` when `source` is a top-level REPL `let! <pat> = <expr>` phrase. */
export const isLetBangPhrase = (source: string): boolean => {
  const idx = skipTrivia(source, 0);
  if (!source.startsWith("let", idx)) return false;
  const afterLet = idx + 3;
  if (afterLet < source.length && isIdentContinue(source.charCodeAt(afterLet))) {
    return false;
  }
  const bangIdx = skipTrivia(source, afterLet);
  if (source[bangIdx] !== "!") return false;
  return source[bangIdx + 1] !== "=";
};

const KEYWORDS = new Set([
  "let",
  "rec",
  "in",
  "if",
  "then",
  "else",
  "match",
  "with",
  "fun",
  "true",
  "false",
  "type",
  "alias",
  "import",
  "exposing",
  "as",
  "task",
  "await",
  "provide",
  "try",
]);

/** Extracts value binder names introduced by a `let! <pattern> = <expr>` phrase. */
export const extractLetBangBinders = (source: string): ReadonlyArray<string> => {
  if (!isLetBangPhrase(source)) return [];
  const letIdx = skipTrivia(source, 0);
  const bangIdx = skipTrivia(source, letIdx + 3);
  let i = bangIdx + 1;
  let depth = 0;
  let eqIdx = -1;
  while (i < source.length) {
    const ch = source[i];
    if (ch === "(" || ch === "[" || ch === "{") depth++;
    else if (ch === ")" || ch === "]" || ch === "}") depth = Math.max(0, depth - 1);
    else if (ch === "=" && depth === 0 && source[i - 1] !== "!" && source[i + 1] !== "=") {
      eqIdx = i;
      break;
    }
    i++;
  }
  if (eqIdx < 0) return [];
  const pat = source.slice(bangIdx + 1, eqIdx);
  const names = new Set<string>();
  for (const match of pat.matchAll(/\b([a-z_][A-Za-z0-9_']*)\b/g)) {
    const ident = match[1];
    if (ident !== undefined && ident !== "_" && !KEYWORDS.has(ident)) {
      names.add(ident);
    }
  }
  return [...names];
};

/** Returns `true` if `source` references any unqualified value identifier in `names`. */
export const mentionsAnyIdentifier = (source: string, names: ReadonlySet<string>): boolean => {
  if (names.size === 0) return false;
  let i = 0;
  const n = source.length;
  while (i < n) {
    const next = skipTrivia(source, i);
    if (next > i) {
      i = next;
      continue;
    }
    const ch = source[i];
    if (ch === '"' || ch === "'") {
      const quote = ch;
      i++;
      while (i < n && source[i] !== quote) {
        if (source[i] === "\\") i += 2;
        else i++;
      }
      i++;
      continue;
    }
    const code = source.charCodeAt(i);
    const isStart = (code >= 65 && code <= 90) || (code >= 97 && code <= 122) || code === 95;
    if (isStart) {
      const prev = i > 0 ? source[i - 1] : "";
      let end = i + 1;
      while (end < n && isIdentContinue(source.charCodeAt(end))) end++;
      const ident = source.slice(i, end);
      if (prev !== "." && names.has(ident)) return true;
      i = end;
      continue;
    }
    i++;
  }
  return false;
};
