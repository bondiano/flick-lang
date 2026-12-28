import { buildReplShareUrl } from "../repl/share.ts";
import type { ProjectFile } from "./compiler.ts";
import { tabs } from "./lesson-config.ts";
import { tar } from "./tar.ts";
import { configuration, lessonData, lessonKey } from "./dom.ts";

/** Browser persistence and URL encoding for a single-file playground. */
const isLesson = (): boolean => Boolean(document.getElementById("flick-playground")?.dataset.lesson);
const key = (): string => isLesson()
  ? lessonKey("draft")
  : "flick.playground.draft.v1";
const maxSourceBytes = 64 * 1024;
/** Where a draft keeps the official packages it selects, beside its source. */
const packagesKey = (): string => `${key()}.packages`;
/** What a page selects before a draft or a link selects otherwise: its first program's packages. */
const pagePackages = (): Array<string> => [...(configuration().examples[0]?.packages ?? ["std"])];

/**
 * The official packages a link or a draft names, comma-separated: names of
 * packages only, which the compiler narrows to those it offers. Absent, a
 * link or draft from before the picker, they are `std`'s.
 */
export const decodePackages = (text: string | null): Array<string> =>
  text === null ? ["std"] : text.split(",").filter((name) => /^[a-z][a-z0-9-]*$/.test(name));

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

/** The packages a draft selects: those it stored, else the page's for a draft from before the picker. */
const storedPackages = (): Array<string> => {
  try {
    const value = localStorage.getItem(packagesKey());
    if (value === null) return pagePackages();
    const names: unknown = JSON.parse(value);
    return Array.isArray(names) ? decodePackages(names.filter((n) => typeof n === "string").join(",")) : pagePackages();
  } catch { return pagePackages(); }
};

/** A draft, or the code of a link, with the packages it selects; `source` is empty when there is neither. */
export const restoreSource = async (): Promise<{ source: string; status: string; packages: Array<string> }> => {
  const params = new URLSearchParams(location.hash.slice(1));
  const value = params.get("code");
  if (value === null) {
    const source = stored();
    return { source, status: "", packages: source === "" ? [] : storedPackages() };
  }
  try {
    if (value.length > maxSourceBytes) throw new Error("Shared code is too large");
    const encoded = unbase64url(value);
    const buffer = new ArrayBuffer(encoded.length);
    new Uint8Array(buffer).set(encoded);
    const data = await bytes(new Blob([buffer]).stream().pipeThrough(new DecompressionStream("gzip")));
    if (data.length > maxSourceBytes) throw new Error("Shared code is too large");
    const source = new TextDecoder("utf-8", { fatal: true }).decode(data);
    return { source, status: "shared", packages: decodePackages(params.get("packages")) };
  } catch {
    const source = stored();
    return { source, status: "invalid-link", packages: source === "" ? [] : storedPackages() };
  }
};

export const saveDraft = (source: string, packages: ReadonlyArray<string>): void => {
  try {
    const value = isLesson() ? JSON.stringify({ original: configuration().examples[0]?.source, source }) : source;
    localStorage.setItem(key(), value);
    localStorage.setItem(packagesKey(), JSON.stringify(packages));
  } catch { /* Editing still works without storage. */ }
};
export const clearDraft = (): void => {
  try {
    localStorage.removeItem(key());
    localStorage.removeItem(packagesKey());
  } catch { /* A disabled store is already empty. */ }
  const hashParams = new URLSearchParams(location.hash.slice(1));
  if (hashParams.has("code")) history.replaceState(null, "", location.pathname + location.search);
};

const readFiles = (storageKey: string): Readonly<Record<string, unknown>> => {
  try {
    const files: unknown = JSON.parse(localStorage.getItem(storageKey) ?? "{}");
    return typeof files === "object" && files !== null ? files as Readonly<Record<string, unknown>> : {};
  } catch { return {}; }
};
const writeFiles = (storageKey: string, files: ReadonlyArray<ProjectFile>): void => {
  try {
    localStorage.setItem(storageKey, JSON.stringify(Object.fromEntries(files.map((file) => [file.path, file.text]))));
  } catch { /* Editing still works without storage. */ }
};

/** What a step of a project opens with (`"start"`), its reference answer (`"solution"`), or the learner's own code (`"draft"`). */
export const stepFiles = (kind: string): Array<ProjectFile & { readonly edit: boolean }> => {
  const step = lessonData()?.project;
  if (step === undefined) return [];
  const { edit, files, written } = step;
  // Drafts hold only the learner's files, by name: a step whose given files change keeps them.
  const own = kind === "draft" ? readFiles(lessonKey("draft")) : {};
  const before = kind === "draft" && step.previous !== "" ? readFiles(lessonKey("passed", step.previous)) : {};
  return tabs(kind === "solution" ? step.solution : files, edit).map((file) => {
    const candidates = file.edit || written.includes(file.path) ? [own[file.path], written.includes(file.path) ? before[file.path] : undefined] : [];
    return { ...file, text: candidates.find((one) => typeof one === "string") ?? file.text };
  });
};

/** Keeps the learner's files, those of earlier steps too: the reference put in their place must outlive a reload. */
export const saveStep = (files: ReadonlyArray<ProjectFile & { readonly edit: boolean }>): void => {
  const written = lessonData()?.project?.written ?? [];
  writeFiles(lessonKey("draft"), files.filter((file) => file.edit || written.includes(file.path)));
};

/** Keeps the code that passed a step, from which the next one starts. */
export const passStep = (files: ReadonlyArray<ProjectFile>): void => writeFiles(lessonKey("passed"), files);

export const encodeCodeParam = async (source: string): Promise<string> => {
  const input = new TextEncoder().encode(source);
  if (input.length > maxSourceBytes) throw new RangeError("Shared code is too large");
  const compressed = await bytes(new Blob([input]).stream().pipeThrough(new CompressionStream("gzip")));
  return base64url(compressed);
};

export const shareSource = async (
  source: string,
  packages: ReadonlyArray<string>,
  compiler = "main",
): Promise<string> => {
  const input = new TextEncoder().encode(source);
  if (input.length > maxSourceBytes) return "too-large";
  try {
    const encoded = await encodeCodeParam(source);
    const url = new URL(location.href);
    const params = new URLSearchParams({ code: encoded, packages: packages.join(",") });
    if (compiler === "release") params.set("compiler", "release");
    url.hash = params.toString();
    history.replaceState(null, "", url);
    await navigator.clipboard.writeText(url.href);
    return "copied";
  } catch {
    return new URLSearchParams(location.hash.slice(1)).has("code") ? "address-bar" : "unavailable";
  }
};

const download = (blob: Blob, name: string): void => {
  const url = URL.createObjectURL(blob);
  const link = document.createElement("a");
  link.href = url;
  link.download = name;
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 0);
};

export const downloadSource = (source: string): void =>
  download(new Blob([source], { type: "text/plain;charset=utf-8" }), "Main.fl");

/** The learner's project as `.tar.gz`, with a manifest and the step's tests. */
export const downloadStep = async (files: ReadonlyArray<ProjectFile>): Promise<void> => {
  const exercise = lessonData();
  if (exercise?.project === undefined) return;
  const name = (document.getElementById("flick-playground")?.dataset.lesson ?? "").replaceAll("/", "-");
  const archive = tar(name, [
    { path: "flick.toml", text: exercise.project.manifest },
    ...files,
    { path: "test/Suite.fl", text: exercise.check.suite ?? "" },
  ]);
  const packed = new Blob([archive]).stream().pipeThrough(new CompressionStream("gzip"));
  download(await new Response(packed).blob(), `${name}.tar.gz`);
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

const JS_ONLY_REPL_PACKAGES: ReadonlySet<string> = new Set(["ui", "js", "observability"]);
const JS_ONLY_HTTP_CLIENT_RE = /\bHttp\.(?:Client|ClientRequest|ClientResponse|FetchClient)\b/;

export const openReplSession = async (
  ru: boolean,
  phrases: ReadonlyArray<string>,
  packages: ReadonlyArray<string>,
): Promise<string> => {
  const baseUrl = replPageUrl(location.href, ru);
  const needsJs =
    packages.some((pkg) => JS_ONLY_REPL_PACKAGES.has(pkg)) ||
    phrases.some((phrase) => JS_ONLY_HTTP_CLIENT_RE.test(phrase));
  const backend = needsJs ? "js" : "vm";
  let url = baseUrl;
  if (phrases.length > 0 || packages.join(",") !== "std" || backend !== "vm") {
    try {
      url = await buildReplShareUrl(baseUrl, { backend, phrases, packages, source: "", watches: [] });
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
