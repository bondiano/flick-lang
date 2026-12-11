import { buildReplShareUrl } from "../repl/share.ts";
import { configuration, lessonKey } from "./dom.ts";

/** Browser persistence and URL encoding for a single-file playground. */
const isLesson = (): boolean => Boolean(document.getElementById("flick-playground")?.dataset.lesson);
const key = (): string => isLesson()
  ? lessonKey("draft")
  : "flick.playground.draft.v1";
const maxSourceBytes = 64 * 1024;

const bytes = async (stream: ReadableStream<Uint8Array>): Promise<Uint8Array> => {
  const reader = stream.getReader();
  const parts: Array<Uint8Array> = [];
  let length = 0;
  try {
    while (true) {
      const { done, value } = await reader.read();
      if (done) break;
      length += value.length;
      if (length > maxSourceBytes) throw new Error("Shared code is too large");
      parts.push(value);
    }
  } finally { reader.releaseLock(); }
  const result = new Uint8Array(length);
  let offset = 0;
  for (const part of parts) { result.set(part, offset); offset += part.length; }
  return result;
};
const base64url = (value: Uint8Array): string =>
  btoa(Array.from(value, (byte) => String.fromCharCode(byte)).join("")).replaceAll("+", "-").replaceAll("/", "_").replaceAll("=", "");
const unbase64url = (text: string): Uint8Array => {
  if (!/^[A-Za-z0-9_-]+$/.test(text)) throw new Error("Invalid shared code");
  const binary = atob(text.replaceAll("-", "+").replaceAll("_", "/"));
  return Uint8Array.from(binary, (char) => char.charCodeAt(0));
};
const stored = (): string => {
  try {
    const value = localStorage.getItem(key()) ?? "";
    if (!isLesson()) return value;
    const draft: unknown = JSON.parse(value);
    if (typeof draft !== "object" || draft === null || !("original" in draft) || !("source" in draft)) return "";
    // Legacy and stale drafts stay in storage, but cannot override a revised lesson.
    return draft.original === configuration().examples[0]?.source && typeof draft.source === "string" ? draft.source : "";
  } catch { return ""; }
};

export const restoreSource = async (): Promise<{ source: string; status: string }> => {
  const value = new URLSearchParams(location.hash.slice(1)).get("code");
  if (value === null) return { source: stored(), status: "" };
  try {
    if (value.length > maxSourceBytes) throw new Error("Shared code is too large");
    const encoded = unbase64url(value);
    const buffer = new ArrayBuffer(encoded.length);
    new Uint8Array(buffer).set(encoded);
    const data = await bytes(new Blob([buffer]).stream().pipeThrough(new DecompressionStream("gzip")));
    if (data.length > maxSourceBytes) throw new Error("Shared code is too large");
    return { source: new TextDecoder("utf-8", { fatal: true }).decode(data), status: "shared" };
  } catch {
    return { source: stored(), status: "invalid-link" };
  }
};

export const saveDraft = (source: string): void => {
  try {
    const value = isLesson() ? JSON.stringify({ original: configuration().examples[0]?.source, source }) : source;
    localStorage.setItem(key(), value);
  } catch { /* Editing still works without storage. */ }
};
export const clearDraft = (): void => {
  try { localStorage.removeItem(key()); } catch { /* A disabled store is already empty. */ }
  const hashParams = new URLSearchParams(location.hash.slice(1));
  if (hashParams.has("code")) history.replaceState(null, "", location.pathname + location.search);
};

export const encodeCodeParam = async (source: string): Promise<string> => {
  const input = new TextEncoder().encode(source);
  if (input.length > maxSourceBytes) throw new RangeError("Shared code is too large");
  const compressed = await bytes(new Blob([input]).stream().pipeThrough(new CompressionStream("gzip")));
  return base64url(compressed);
};

export const shareSource = async (source: string, compiler = "main"): Promise<string> => {
  const input = new TextEncoder().encode(source);
  if (input.length > maxSourceBytes) return "too-large";
  try {
    const encoded = await encodeCodeParam(source);
    const url = new URL(location.href);
    const params = new URLSearchParams({ code: encoded });
    if (compiler === "release") params.set("compiler", "release");
    url.hash = params.toString();
    history.replaceState(null, "", url);
    await navigator.clipboard.writeText(url.href);
    return "copied";
  } catch {
    return new URLSearchParams(location.hash.slice(1)).has("code") ? "address-bar" : "unavailable";
  }
};

export const downloadSource = (source: string): void => {
  const url = URL.createObjectURL(new Blob([source], { type: "text/plain;charset=utf-8" }));
  const link = document.createElement("a");
  link.href = url;
  link.download = "Main.fl";
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 0);
};

export const replPageUrl = (currentHref: string, ru: boolean): string => {
  const url = new URL(currentHref);
  const envBase = (import.meta as { readonly env?: { readonly BASE_URL?: string } }).env?.BASE_URL;
  const match = /^(.*?)(?:\/ru)?\/(?:play|tour|course)(?:\/|$)/.exec(url.pathname);
  const base = (envBase ?? match?.[1] ?? "").replace(/\/$/, "");
  url.pathname = `${base}${ru ? "/ru" : ""}/repl/`;
  url.search = "";
  url.hash = "";
  return url.href;
};

export const openReplSession = async (
  ru: boolean,
  phrases: ReadonlyArray<string>,
): Promise<string> => {
  const baseUrl = replPageUrl(location.href, ru);
  let url = baseUrl;
  if (phrases.length > 0) {
    try {
      url = await buildReplShareUrl(baseUrl, { backend: "vm", phrases });
    } catch (error) {
      return error instanceof RangeError ? "too-large" : "unavailable";
    }
  }
  const opened =
    typeof window !== "undefined" && typeof window.open === "function"
      ? window.open(url, "_blank", "noopener")
      : null;
  if (!opened) location.assign(url);
  return "opened";
};
