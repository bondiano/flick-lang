// Typed printable value encoder for the JS `rt` REPL session runner.
// Produces `WireValue` trees matching `flick_core::repl::PrintableValue` (`#1005`)
// and numeric formatting in `docs/backends/numeric-policy.md`.
import { constructorName } from "../tags.ts";
import { Cell } from "./builtins.ts";

export interface PrintLimits {
  readonly max_depth: number;
  readonly max_list_items: number;
  readonly max_record_fields: number;
}

export const DEFAULT_PRINT_LIMITS: PrintLimits = {
  max_depth: 16,
  max_list_items: 100,
  max_record_fields: 64,
};

export type ValueShape =
  | { readonly kind: "int64" }
  | { readonly kind: "uint64" }
  | { readonly kind: "bigint" }
  | { readonly kind: "float" }
  | { readonly kind: "list"; readonly elem: ValueShape }
  | { readonly kind: "tuple"; readonly items: ReadonlyArray<ValueShape> }
  | { readonly kind: "record"; readonly fields: ReadonlyArray<readonly [string, ValueShape]> }
  | { readonly kind: "ref"; readonly inner: ValueShape }
  | { readonly kind: "opaque"; readonly name: string }
  | { readonly kind: "function" }
  | { readonly kind: "task" }
  | { readonly kind: "dynamic" };

export interface TypeDescriptor {
  readonly display: string;
  readonly opaque_name?: string | null | undefined;
  readonly is_function?: boolean | undefined;
  readonly error_display?: string | null | undefined;
  readonly shape?: ValueShape | null | undefined;
}

/** Validates a decoded CBOR [`ValueShape`] object without unsafe casts. */
export const parseValueShape = (raw: unknown): ValueShape | undefined => {
  if (typeof raw !== "object" || raw === null) return undefined;
  const kind: unknown = Reflect.get(raw, "kind");
  if (typeof kind !== "string") return undefined;
  switch (kind) {
    case "int64":
    case "uint64":
    case "bigint":
    case "float":
    case "function":
    case "task":
    case "dynamic":
      return { kind };
    case "opaque": {
      const name: unknown = Reflect.get(raw, "name");
      return typeof name === "string" ? { kind, name } : undefined;
    }
    case "list": {
      const elem = parseValueShape(Reflect.get(raw, "elem"));
      return elem !== undefined ? { kind, elem } : undefined;
    }
    case "ref": {
      const inner = parseValueShape(Reflect.get(raw, "inner"));
      return inner !== undefined ? { kind, inner } : undefined;
    }
    case "tuple": {
      const rawItems: unknown = Reflect.get(raw, "items");
      if (!Array.isArray(rawItems)) return undefined;
      const items: Array<ValueShape> = [];
      for (const it of rawItems) {
        items.push(parseValueShape(it) ?? { kind: "dynamic" });
      }
      return { kind, items };
    }
    case "record": {
      const rawFields: unknown = Reflect.get(raw, "fields");
      if (!Array.isArray(rawFields)) return undefined;
      const fields: Array<readonly [string, ValueShape]> = [];
      for (const pair of rawFields) {
        if (Array.isArray(pair) && typeof pair[0] === "string") {
          fields.push([pair[0], parseValueShape(pair[1]) ?? { kind: "dynamic" }]);
        }
      }
      return { kind, fields };
    }
    default:
      return undefined;
  }
};

export type WireValue =
  | { readonly kind: "unit" }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "number"; readonly text: string }
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "list"; readonly items: ReadonlyArray<WireValue>; readonly truncated: number }
  | { readonly kind: "tuple"; readonly items: ReadonlyArray<WireValue> }
  | {
      readonly kind: "record";
      readonly fields: ReadonlyArray<readonly [string, WireValue]>;
      readonly truncated: number;
    }
  | { readonly kind: "constructor"; readonly name: string; readonly fields: ReadonlyArray<WireValue> }
  | { readonly kind: "function" }
  | { readonly kind: "task" }
  | { readonly kind: "ref"; readonly inner: WireValue }
  | { readonly kind: "opaque"; readonly type_name: string }
  | { readonly kind: "shown"; readonly text: string }
  | { readonly kind: "cycle" }
  | { readonly kind: "ellipsis" };

const isPlainObject = (v: object): boolean => {
  const proto: unknown = Object.getPrototypeOf(v);
  return proto === Object.prototype || proto === null;
};

const formatNumber = (n: number, shape: ValueShape | undefined): string => {
  const text = Object.is(n, -0) ? "-0" : String(n);
  // JS numbers lose the Int/Float distinction; a whole Float keeps its fraction
  return shape?.kind === "float" && /^-?\d+$/.test(text) ? `${text}.0` : text;
};

const formatBigInt = (n: bigint, shape: ValueShape | undefined, display: string | undefined): string => {
  if (shape?.kind === "int64" || shape?.kind === "uint64" || display === "Int64" || display === "UInt64") {
    return n.toString();
  }
  return `${n.toString()}n`;
};

const isTupleDisplay = (display: string | undefined): boolean =>
  display !== undefined && display.startsWith("(") && display.includes(",");

const encodeInner = (
  value: unknown,
  shape: ValueShape | undefined,
  display: string | undefined,
  limits: PrintLimits,
  depth: number,
  seen: Set<object>,
): WireValue => {
  if (shape?.kind === "opaque") {
    return { kind: "opaque", type_name: shape.name };
  }
  if (depth > limits.max_depth) {
    return { kind: "ellipsis" };
  }
  if (value === undefined) return { kind: "unit" };
  if (value === null) return { kind: "shown", text: "null" };
  if (typeof value === "boolean") return { kind: "bool", value };
  if (typeof value === "number") return { kind: "number", text: formatNumber(value, shape) };
  if (typeof value === "bigint") return { kind: "number", text: formatBigInt(value, shape, display) };
  if (typeof value === "string") return { kind: "string", value };
  if (typeof value === "function") {
    if (shape?.kind === "task" || display?.startsWith("Eff ")) return { kind: "task" };
    return { kind: "function" };
  }
  if (typeof value !== "object") {
    return { kind: "opaque", type_name: typeof value };
  }
  if (value instanceof Cell) {
    if (seen.has(value)) return { kind: "cycle" };
    seen.add(value);
    const innerShape = shape?.kind === "ref" ? shape.inner : undefined;
    const inner = encodeInner(value.value, innerShape, undefined, limits, depth + 1, seen);
    seen.delete(value);
    return { kind: "ref", inner };
  }
  if (Array.isArray(value)) {
    if (shape?.kind === "tuple" || (shape === undefined && isTupleDisplay(display))) {
      const elemShapes = shape?.kind === "tuple" ? shape.items : undefined;
      return {
        kind: "tuple",
        items: value.map((item, i) => encodeInner(item, elemShapes?.[i], undefined, limits, depth + 1, seen)),
      };
    }
    const elemShape = shape?.kind === "list" ? shape.elem : undefined;
    const take = Math.min(value.length, limits.max_list_items);
    const items: Array<WireValue> = [];
    for (let i = 0; i < take; i++) {
      items.push(encodeInner(value[i], elemShape, undefined, limits, depth + 1, seen));
    }
    return { kind: "list", items, truncated: value.length - take };
  }

  const rawTag: unknown = Reflect.get(value, "_tag");
  if (rawTag === "None" && Object.keys(value).length <= 1) {
    return { kind: "constructor", name: "None", fields: [] };
  }
  if (rawTag === "Some" && Object.hasOwn(value, "value")) {
    return {
      kind: "constructor",
      name: "Some",
      fields: [encodeInner(Reflect.get(value, "value"), undefined, undefined, limits, depth + 1, seen)],
    };
  }
  if (rawTag === "Success" && Object.hasOwn(value, "success")) {
    return {
      kind: "constructor",
      name: "Ok",
      fields: [encodeInner(Reflect.get(value, "success"), undefined, undefined, limits, depth + 1, seen)],
    };
  }
  if (rawTag === "Failure" && Object.hasOwn(value, "failure")) {
    return {
      kind: "constructor",
      name: "Err",
      fields: [encodeInner(Reflect.get(value, "failure"), undefined, undefined, limits, depth + 1, seen)],
    };
  }
  if (typeof rawTag === "string" || typeof rawTag === "symbol") {
    const rawStr = typeof rawTag === "string" ? rawTag : (rawTag.description ?? String(rawTag));
    const name = constructorName(rawStr);
    const fields: Array<WireValue> = [];
    for (let i = 0; Object.hasOwn(value, `_${i}`); i++) {
      fields.push(encodeInner(Reflect.get(value, `_${i}`), undefined, undefined, limits, depth + 1, seen));
    }
    return { kind: "constructor", name, fields };
  }

  if (isPlainObject(value)) {
    const fieldShapes = shape?.kind === "record" ? new Map(shape.fields) : undefined;
    const allKeys = Object.keys(value).filter((k) => !k.startsWith("$"));
    const take = Math.min(allKeys.length, limits.max_record_fields);
    const fields: Array<readonly [string, WireValue]> = [];
    for (let i = 0; i < take; i++) {
      const k = allKeys[i];
      if (k === undefined) continue;
      fields.push([k, encodeInner(Reflect.get(value, k), fieldShapes?.get(k), undefined, limits, depth + 1, seen)]);
    }
    return { kind: "record", fields, truncated: allKeys.length - take };
  }

  const ctorName = typeof value.constructor?.name === "string" && value.constructor.name.length > 0
    ? value.constructor.name
    : "Object";
  return { kind: "opaque", type_name: ctorName };
};

/** Encodes a runtime Flick JS value into a protocol [`WireValue`]. */
export const encodeValue = (
  value: unknown,
  descriptor?: TypeDescriptor | null,
  limits?: PrintLimits | null,
): WireValue => {
  const effectiveLimits = limits ?? DEFAULT_PRINT_LIMITS;
  if (descriptor?.opaque_name) {
    return { kind: "opaque", type_name: descriptor.opaque_name };
  }
  return encodeInner(
    value,
    descriptor?.shape ?? undefined,
    descriptor?.display,
    effectiveLimits,
    0,
    new Set(),
  );
};

const renderWireCompact = (v: WireValue): string => {
  switch (v.kind) {
    case "unit":
      return "()";
    case "bool":
      return String(v.value);
    case "number":
      return v.text;
    case "string":
      return JSON.stringify(v.value);
    case "list":
      return `[${v.items.map(renderWireCompact).join(", ")}]`;
    case "tuple":
      return `(${v.items.map(renderWireCompact).join(", ")})`;
    case "record":
      return `{ ${v.fields.map(([k, f]) => `${k} = ${renderWireCompact(f)}`).join(", ")} }`;
    case "constructor":
      return v.fields.length === 0
        ? v.name
        : `${v.name} ${v.fields.map((f) => (f.kind === "constructor" && f.fields.length > 0 ? `(${renderWireCompact(f)})` : renderWireCompact(f))).join(" ")}`;
    case "function":
      return "<function>";
    case "task":
      return "<task>";
    case "ref":
      return `ref ${renderWireCompact(v.inner)}`;
    case "opaque":
      return `<${v.type_name}>`;
    case "shown":
      return v.text;
    case "cycle":
      return "<cycle>";
    case "ellipsis":
      return "…";
    default: {
      const _exhaustive: never = v;
      return _exhaustive;
    }
  }
};

/** Renders a typed Flick failure value cleanly for `EvalResult::TypedError`. */
export const renderTypedError = (error: unknown): string => {
  if (error instanceof Error) return error.message;
  return renderWireCompact(encodeValue(error));
};
