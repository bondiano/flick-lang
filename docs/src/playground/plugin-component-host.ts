// Host imports, interfaces, and low-level flat ABI helpers for `PluginComponent`.

import type { CabiMemory } from "./component-abi.ts";
import {
  completionListCodec,
  envResultCodec,
  fetchResultCodec,
  headerPairCodec,
  optionBytesCodec,
  optionStrCodec,
  parseResultCodec,
  readFileResultCodec,
  strListCodec,
} from "./plugin-component-codecs.ts";

export const COMPILER_IMPORT_MODULE = "flick:plugin/compiler@0.7.0";
export const ALLOWED_COMPILER_IMPORTS = new Set([
  "parse-expr",
  "parse-type",
  "parse-pat",
  "parse-decl",
  "parse-body",
  "parse-lines",
  "read-file",
  "env",
  "fetch",
  "literal-of",
  "published",
  "published-names",
  "in-scope",
]);

const MAX_COMPILER_CALLS = 16_384;
const textDecoder = new TextDecoder("utf-8", { fatal: true });
const textEncoder = new TextEncoder();

/** Re-entrant compiler callbacks exposed to a plugin during a hook call. */
export interface PluginCompilerHost {
  parse_hole(kind: string, start: number, end: number): string;
  read_file(path: string): string;
  env(name: string): string;
  fetch(requestJson: string): string;
  literal_of(name: string): string;
  published(name: string): string;
  published_names(): string;
  in_scope(namespace: string, fits: string | null): string;
}

/** Synchronous JS interface consumed by `flick-wasm`'s `Session.register_plugin`. */
export interface JsCompilerPlugin {
  readonly id: string;
  metadata(): string;
  collect(blocksJson: string, host: PluginCompilerHost): string;
  publish(stateJson: string): string;
  load(path: string, bytes: Uint8Array, host: PluginCompilerHost): string;
  transform(program: Uint8Array): string;
  emit(artifactsJson: string): string;
  expand(blockJson: string, stateJson: string, host: PluginCompilerHost): string;
  complete(blockJson: string, stateJson: string, offset: number, member: boolean, host: PluginCompilerHost): string;
  hover(blockJson: string, stateJson: string, offset: number, factsJson: string): string;
  highlight(blockJson: string, stateJson: string): string;
  format(blockJson: string, stateJson: string, host: PluginCompilerHost): string;
  derive(
    targetJson: string,
    className: string,
    argsJson: string | null,
    moduleJson: string,
    stateJson: string,
    host: PluginCompilerHost,
  ): string;
  check(blockJson: string, stateJson: string, factsJson: string): string;
  check_structure(blockJson: string, factsJson: string): string;
  check_calls(callsJson: string, stateJson: string): string;
  project_facts(factsJson: string): string;
}

export interface PluginCoreExports {
  readonly memory: WebAssembly.Memory;
  readonly cabi_realloc: (oldPtr: number, oldSize: number, align: number, newSize: number) => number;
  readonly metadata: () => number;
  readonly cabi_post_metadata: (ptr: number) => void;
  readonly collect: (ptr: number, len: number) => number;
  readonly cabi_post_collect: (ptr: number) => void;
  readonly publish: (ptr: number, len: number) => number;
  readonly cabi_post_publish: (ptr: number) => void;
  readonly load: (pPtr: number, pLen: number, bPtr: number, bLen: number) => number;
  readonly cabi_post_load: (ptr: number) => void;
  readonly transform: (ptr: number, len: number) => number;
  readonly cabi_post_transform: (ptr: number) => void;
  readonly emit: (ptr: number, len: number) => number;
  readonly cabi_post_emit: (ptr: number) => void;
  readonly expand: (argPtr: number) => number;
  readonly cabi_post_expand: (ptr: number) => void;
  readonly complete: (argPtr: number) => number;
  readonly cabi_post_complete: (ptr: number) => void;
  readonly hover: (argPtr: number) => number;
  readonly cabi_post_hover: (ptr: number) => void;
  readonly highlight: (argPtr: number) => number;
  readonly cabi_post_highlight: (ptr: number) => void;
  readonly format: (argPtr: number) => number;
  readonly cabi_post_format: (ptr: number) => void;
  readonly derive: (argPtr: number) => number;
  readonly cabi_post_derive: (ptr: number) => void;
  readonly check: (argPtr: number) => number;
  readonly cabi_post_check: (ptr: number) => void;
  readonly "check-structure": (argPtr: number) => number;
  readonly "cabi_post_check-structure": (ptr: number) => void;
  readonly "check-calls": (cPtr: number, cLen: number, sPtr: number, sLen: number) => number;
  readonly "cabi_post_check-calls": (ptr: number) => void;
  readonly "project-facts": (
    mPtr: number,
    mLen: number,
    bPtr: number,
    bLen: number,
    sPtr: number,
    sLen: number,
    cPtr: number,
    cLen: number,
  ) => number;
  readonly "cabi_post_project-facts": (ptr: number) => void;
}

export const fromSerdeResult = <Ok, Err>(
  raw: Record<string, unknown>,
): { readonly ok: true; readonly value: Ok } | { readonly ok: false; readonly error: Err } => {
  if ("Ok" in raw) return { ok: true, value: raw.Ok as Ok };
  return { ok: false, error: raw.Err as Err };
};

export const toSerdeResult = <Ok, Err>(
  res: { readonly ok: true; readonly value: Ok } | { readonly ok: false; readonly error: Err },
): Record<string, unknown> => (res.ok ? { Ok: res.value } : { Err: res.error });

const readUtf8 = (mem: CabiMemory, ptr: number, len: number): string =>
  textDecoder.decode(mem.bytes().subarray(ptr >>> 0, (ptr >>> 0) + (len >>> 0)));

export const lowerFlatString = (mem: CabiMemory, value: string): readonly [number, number] => {
  const encoded = textEncoder.encode(value);
  const ptr = encoded.length === 0 ? 0 : mem.alloc(encoded.length, 1);
  if (encoded.length > 0) mem.bytes().set(encoded, ptr);
  return [ptr, encoded.length];
};

export const lowerFlatBytes = (mem: CabiMemory, value: Uint8Array | ReadonlyArray<number>): readonly [number, number] => {
  const bytes = value instanceof Uint8Array ? value : Uint8Array.from(value);
  const ptr = bytes.length === 0 ? 0 : mem.alloc(bytes.length, 1);
  if (bytes.length > 0) mem.bytes().set(bytes, ptr);
  return [ptr, bytes.length];
};

export const NO_HOST: PluginCompilerHost = {
  parse_hole: () =>
    JSON.stringify({
      Err: { message: "compiler host unavailable", span: { start: 0, end: 0 }, code: null, severity: "Error", fixes: [] },
    }),
  read_file: () => JSON.stringify({ Err: { Denied: "filesystem access is unavailable in the browser" } }),
  env: () => JSON.stringify({ Err: { Denied: "environment access is unavailable in the browser" } }),
  fetch: () => JSON.stringify({ Err: { Denied: "network access is unavailable in the browser" } }),
  literal_of: () => "null",
  published: () => "null",
  published_names: () => "[]",
  in_scope: () => "[]",
};

export const buildCompilerImports = (
  pluginId: string,
  host: PluginCompilerHost,
  getMem: () => CabiMemory | undefined,
): WebAssembly.Imports => {
  let calls = 0;
  const requireMem = (): CabiMemory => {
    calls += 1;
    if (calls > MAX_COMPILER_CALLS) {
      throw new Error(`Plugin "${pluginId}" exceeded compiler callback limit (${MAX_COMPILER_CALLS})`);
    }
    const mem = getMem();
    if (mem === undefined) throw new Error("Guest called compiler import before initialization");
    return mem;
  };
  const parseImport = (kind: string) => (start: number, end: number, retPtr: number): void => {
    const m = requireMem();
    const parsed = fromSerdeResult(JSON.parse(host.parse_hole(kind, start >>> 0, end >>> 0)) as Record<string, unknown>);
    parseResultCodec.lower(m, retPtr >>> 0, parsed);
  };
  return {
    [COMPILER_IMPORT_MODULE]: {
      "parse-expr": parseImport("Expr"),
      "parse-type": parseImport("Ty"),
      "parse-pat": parseImport("Pat"),
      "parse-decl": parseImport("Decl"),
      "parse-body": parseImport("Body"),
      "parse-lines": parseImport("Lines"),
      "read-file": (pathPtr: number, pathLen: number, retPtr: number): void => {
        const m = requireMem();
        const path = readUtf8(m, pathPtr, pathLen);
        const res = fromSerdeResult<ReadonlyArray<number>, unknown>(
          JSON.parse(host.read_file(path)) as Record<string, unknown>,
        );
        readFileResultCodec.lower(m, retPtr >>> 0, res);
      },
      env: (namePtr: number, nameLen: number, retPtr: number): void => {
        const m = requireMem();
        const name = readUtf8(m, namePtr, nameLen);
        const res = fromSerdeResult<string | null, unknown>(JSON.parse(host.env(name)) as Record<string, unknown>);
        envResultCodec.lower(m, retPtr >>> 0, res);
      },
      fetch: (
        mPtr: number,
        mLen: number,
        uPtr: number,
        uLen: number,
        hPtr: number,
        hLen: number,
        bPtr: number,
        bLen: number,
        retPtr: number,
      ): void => {
        const m = requireMem();
        const method = readUtf8(m, mPtr, mLen);
        const url = readUtf8(m, uPtr, uLen);
        const headers: Array<readonly [string, string]> = [];
        for (let i = 0; i < (hLen >>> 0); i++) {
          headers.push(headerPairCodec.lift(m, (hPtr >>> 0) + i * headerPairCodec.size) as readonly [string, string]);
        }
        const body = Array.from(m.bytes().subarray(bPtr >>> 0, (bPtr >>> 0) + (bLen >>> 0)));
        const res = fromSerdeResult(
          JSON.parse(host.fetch(JSON.stringify({ method, url, headers, body }))) as Record<string, unknown>,
        );
        fetchResultCodec.lower(m, retPtr >>> 0, res);
      },
      "literal-of": (namePtr: number, nameLen: number, retPtr: number): void => {
        const m = requireMem();
        const name = readUtf8(m, namePtr, nameLen);
        optionStrCodec.lower(m, retPtr >>> 0, JSON.parse(host.literal_of(name)) as string | null);
      },
      published: (namePtr: number, nameLen: number, retPtr: number): void => {
        const m = requireMem();
        const name = readUtf8(m, namePtr, nameLen);
        optionBytesCodec.lower(m, retPtr >>> 0, JSON.parse(host.published(name)) as ReadonlyArray<number> | null);
      },
      "published-names": (retPtr: number): void => {
        const m = requireMem();
        strListCodec.lower(m, retPtr >>> 0, JSON.parse(host.published_names()) as ReadonlyArray<string>);
      },
      "in-scope": (ns: number, fitsTag: number, fitsPtr: number, fitsLen: number, retPtr: number): void => {
        const m = requireMem();
        const namespace = ns === 1 ? "Type" : "Value";
        const fits = fitsTag === 1 ? readUtf8(m, fitsPtr, fitsLen) : null;
        completionListCodec.lower(m, retPtr >>> 0, JSON.parse(host.in_scope(namespace, fits)) as ReadonlyArray<unknown>);
      },
    },
  };
};
