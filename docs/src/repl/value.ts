// Shared `WireValue` utilities for both VM (#1028) and JS (#1029) web REPL
// engines: plain-data classification and Flick literal synthesis for `#1016`
// `let!` transfer across `:backend js` / `:backend vm` switches and restarts,
// plus `value : Type` formatting aligned with `flick-core/src/repl/pretty.rs`.

import type { WireValue } from "./protocol.ts";

/** Escapes `raw` as a Flick double-quoted string literal (matches `escape_flick_string`). */
export const escapeFlickString = (raw: string): string => {
  let out = '"';
  for (let i = 0; i < raw.length; i++) {
    const code = raw.charCodeAt(i);
    const ch = raw[i] ?? "";
    if (ch === "\\") out += "\\\\";
    else if (ch === '"') out += '\\"';
    else if (ch === "\n") out += "\\n";
    else if (ch === "\r") out += "\\r";
    else if (ch === "\t") out += "\\t";
    else if (code === 0) out += "\\0";
    else if (code < 0x20 || code === 0x7f) out += `\\u{${code.toString(16)}}`;
    else out += ch;
  }
  return `${out}"`;
};

/**
 * Returns `true` when `value` is pure plain data that can be serialized as a
 * Flick literal without re-running effects (`#1016` backend-switch policy).
 * Closures, tasks, `Ref` cells, opaque handles, explicit-`Show` text, cycles,
 * ellipses, and truncated containers return `false` so they are reported lost.
 */
export const isPlainData = (value: WireValue): boolean => {
  switch (value.kind) {
    case "unit":
    case "bool":
    case "string":
      return true;
    case "number":
      return value.text !== "NaN" && value.text !== "Infinity" && value.text !== "-Infinity";
    case "list":
      return value.truncated === 0 && value.items.every(isPlainData);
    case "tuple":
      return value.items.every(isPlainData);
    case "record":
      return value.truncated === 0 && value.fields.every(([, v]) => isPlainData(v));
    case "constructor":
      return value.fields.every(isPlainData);
    case "function":
    case "task":
    case "ref":
    case "opaque":
    case "shown":
    case "cycle":
    case "ellipsis":
      return false;
  }
};

const toFlickLiteralInner = (value: WireValue, atom: boolean): string | undefined => {
  switch (value.kind) {
    case "unit":
      return "()";
    case "bool":
      return value.value ? "true" : "false";
    case "number": {
      if (value.text === "NaN" || value.text === "Infinity" || value.text === "-Infinity") {
        return undefined;
      }
      return atom && value.text.startsWith("-") ? `(${value.text})` : value.text;
    }
    case "string":
      return escapeFlickString(value.value);
    case "list": {
      if (value.truncated > 0) return undefined;
      const parts: Array<string> = [];
      for (const item of value.items) {
        const rendered = toFlickLiteralInner(item, false);
        if (rendered === undefined) return undefined;
        parts.push(rendered);
      }
      return `[${parts.join(", ")}]`;
    }
    case "tuple": {
      if (value.items.length === 0) return "()";
      const parts: Array<string> = [];
      for (const item of value.items) {
        const rendered = toFlickLiteralInner(item, false);
        if (rendered === undefined) return undefined;
        parts.push(rendered);
      }
      return `(${parts.join(", ")})`;
    }
    case "record": {
      if (value.truncated > 0) return undefined;
      if (value.fields.length === 0) return "{}";
      const parts: Array<string> = [];
      for (const [label, fieldVal] of value.fields) {
        const rendered = toFlickLiteralInner(fieldVal, false);
        if (rendered === undefined) return undefined;
        parts.push(`${label} = ${rendered}`);
      }
      return `{ ${parts.join(", ")} }`;
    }
    case "constructor": {
      if (value.fields.length === 0) return value.name;
      const parts: Array<string> = [];
      for (const fieldVal of value.fields) {
        const rendered = toFlickLiteralInner(fieldVal, true);
        if (rendered === undefined) return undefined;
        parts.push(rendered);
      }
      const body = `${value.name} ${parts.join(" ")}`;
      return atom ? `(${body})` : body;
    }
    case "function":
    case "task":
    case "ref":
    case "opaque":
    case "shown":
    case "cycle":
    case "ellipsis":
      return undefined;
  }
};

/**
 * Serializes a plain-data `WireValue` into a Flick expression literal for
 * restoring a `let!` binding as `let <name> = <literal>` on another engine
 * without re-running effects. Returns `undefined` for non-data values.
 */
export const wireValueToFlickLiteral = (value: WireValue): string | undefined =>
  toFlickLiteralInner(value, false);

const renderValueFallback = (value: WireValue, atom: boolean): string => {
  switch (value.kind) {
    case "unit":
      return "()";
    case "bool":
      return value.value ? "true" : "false";
    case "number":
      return atom && value.text.startsWith("-") ? `(${value.text})` : value.text;
    case "string":
      return escapeFlickString(value.value);
    case "list": {
      if (value.items.length === 0 && value.truncated === 0) return "[]";
      const items = value.items.map((item) => renderValueFallback(item, false));
      if (value.truncated > 0) items.push(`… (${value.truncated} more)`);
      return `[${items.join(", ")}]`;
    }
    case "tuple":
      return value.items.length === 0
        ? "()"
        : `(${value.items.map((item) => renderValueFallback(item, false)).join(", ")})`;
    case "record": {
      if (value.fields.length === 0 && value.truncated === 0) return "{}";
      const fields = value.fields.map(([k, v]) => `${k} = ${renderValueFallback(v, false)}`);
      if (value.truncated > 0) fields.push(`… (${value.truncated} more)`);
      return `{ ${fields.join(", ")} }`;
    }
    case "constructor": {
      if (value.fields.length === 0) return value.name;
      const args = value.fields.map((f) => renderValueFallback(f, true));
      const body = `${value.name} ${args.join(" ")}`;
      return atom ? `(${body})` : body;
    }
    case "function":
      return "<function>";
    case "task":
      return "<task>";
    case "ref": {
      const body = `ref ${renderValueFallback(value.inner, true)}`;
      return atom ? `(${body})` : body;
    }
    case "opaque":
      return `<${value.type_name}>`;
    case "shown":
      return value.text;
    case "cycle":
      return "<cycle>";
    case "ellipsis":
      return "…";
  }
};

export type WasmValueFormatter = (
  wireValueJson: string,
  displayType: string | undefined,
  width: number | undefined,
) => string;

/**
 * Formats a `WireValue` as `value : Type` using `flick-wasm`'s `format_repl_value`
 * (`flick-pretty`) when provided, falling back to the aligned JS renderer.
 */
export const formatWireValue = (
  value: WireValue,
  displayType: string | null | undefined,
  width = 80,
  wasmFormatter?: WasmValueFormatter,
): string => {
  if (wasmFormatter !== undefined) {
    return wasmFormatter(JSON.stringify(value), displayType ?? undefined, width);
  }
  const rendered = renderValueFallback(value, false);
  return displayType ? `${rendered} : ${displayType}` : rendered;
};
