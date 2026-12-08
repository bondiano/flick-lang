// Pure codec values on Flick's own runtime. The JSON codec accepts only
// finite numbers: parsing 1e400 yields Infinity.
import { type Result, err, none, ok, some } from "../core/data.ts";
import { alloc } from "../internal.ts";
import { node, schemaDescription } from "./schema_nodes.ts";
export { schemaDescription };
import {
  FAST_FAIL,
  SCHEMA_ERROR,
  type Check,
  type Codec,
  type FastCheck,
  type SchemaError,
  type SchemaIssue,
  type Witness,
  at,
  describe,
  knownInert,
  mapResult as map,
  mismatch,
  schemaError,
  witness,
} from "./schema_core.ts";
export {
  FAST_FAIL,
  type Codec,
  type ExportError,
  type SchemaError,
  type SchemaIssue,
  type Witness,
  schemaError,
  witness,
} from "./schema_core.ts";
export {
  schemaFloat32,
  schemaInt8,
  schemaInt16,
  schemaInt64,
  schemaUInt8,
  schemaUInt16,
  schemaUInt32,
  schemaUInt64,
} from "./schema_numeric.ts";
import { fastDecodeOf, fastEncodeOf, isRecord } from "./schema_builders.ts";
export {
  schemaAdtOf,
  schemaCase,
  schemaEnumTags,
  schemaField,
  schemaLazyOf,
  schemaLiterals,
  schemaOpaque,
  schemaRecordOf,
  schemaRecursive,
  schemaRedacted,
  schemaRefinedOf,
  schemaUnboxed,
} from "./schema_builders.ts";

const primitive = (kind: string, expected: string, valid: (v: unknown) => boolean): Witness => {
  const check: Check = (input, path) => valid(input) ? ok(input) : mismatch(path, expected, input);
  const fast: FastCheck = (input) => valid(input) ? input : FAST_FAIL;
  return witness(kind, check, check, undefined, undefined, fast, fast);
};

const fastFiniteNumber: FastCheck = (v) => (typeof v === "number" && Number.isFinite(v) ? v : FAST_FAIL);
const fastInt: FastCheck = (v) =>
  typeof v === "number" && Number.isInteger(v) && v >= -2147483648 && v <= 2147483647 ? v : FAST_FAIL;
const fastUnitDecode: FastCheck = (v) => (v === null ? undefined : FAST_FAIL);
const fastUnitEncode: FastCheck = (v) => (v === undefined ? null : FAST_FAIL);
const fastIdentity: FastCheck = (v) => v;

export const schemaNumber = node(witness("number",
  (v, path) => typeof v !== "number" ? mismatch(path, "a finite number", v)
    : Number.isFinite(v) ? ok(v) : mismatch(path, "a finite number", v),
  (v, path) => typeof v === "number" && !Number.isFinite(v)
    ? err(schemaError(path, `${String(v)} has no JSON form`))
    : typeof v === "number" ? ok(v) : mismatch(path, "a number", v),
  (v, path) => typeof v === "number" ? ok(v) : mismatch(path, "a number", v),
  undefined,
  fastFiniteNumber,
  fastFiniteNumber), { kind: "number" });
export const schemaString = node(primitive("string", "a string", (v) => typeof v === "string"), { kind: "string" });
export const schemaBool = node(primitive("bool", "a boolean", (v) => typeof v === "boolean"), { kind: "bool" });
const checkInt: Check = (v, path) => {
    if (typeof v !== "number") return mismatch(path, "an Int", v);
    return Number.isInteger(v) && v >= -2147483648 && v <= 2147483647
      ? ok(v) : err(schemaError(path, "expected an Int, an integer from -2147483648 to 2147483647"));
};
export const schemaInt: Witness = node(witness("int", checkInt, checkInt, undefined, undefined, fastInt, fastInt), { kind: "int" });
export const schemaBigint: Witness = node(witness("bigint", (v, path) => {
  if (typeof v !== "string" || !/^-?\d+$/.test(v))
    return err(schemaError(path, typeof v === "string" ? "expected a string of digits" : `expected a string of digits, got ${describe(v)}`));
  return ok(BigInt(v));
}, (v, path) => typeof v === "bigint" ? ok(String(v)) : mismatch(path, "a BigInt", v),
(v, path) => typeof v === "bigint" ? ok(v) : mismatch(path, "a BigInt", v)), { kind: "bigint" });
export const schemaUnit = node(witness("unit", (v, path) => v === null ? ok(undefined) : mismatch(path, "null", v),
  (v, path) => v === undefined ? ok(null) : mismatch(path, "()", v),
  (v, path) => v === undefined ? ok(v) : mismatch(path, "()", v),
  undefined,
  fastUnitDecode,
  fastUnitEncode), { kind: "unit" });
export const schemaNever = node(primitive("never", "nothing (Never)", () => false), { kind: "never" });
export const schemaUnknown = node(witness("unknown", (v) => ok(v), (v) => ok(v), undefined, undefined, fastIdentity, fastIdentity), { kind: "unknown" });

const fastStringList: FastCheck = (input) => {
  if (!Array.isArray(input)) return FAST_FAIL;
  const n = input.length;
  const out = alloc<unknown>(n);
  for (let i = 0; i < n; i++) {
    const x: unknown = input[i];
    if (typeof x !== "string") return FAST_FAIL;
    out[i] = x;
  }
  return out;
};
const fastIntList: FastCheck = (input) => {
  if (!Array.isArray(input)) return FAST_FAIL;
  const n = input.length;
  const out = alloc<unknown>(n);
  for (let i = 0; i < n; i++) {
    const x: unknown = input[i];
    if (typeof x !== "number" || !Number.isInteger(x) || x < -2147483648 || x > 2147483647) return FAST_FAIL;
    out[i] = x;
  }
  return out;
};
const fastNumberList: FastCheck = (input) => {
  if (!Array.isArray(input)) return FAST_FAIL;
  const n = input.length;
  const out = alloc<unknown>(n);
  for (let i = 0; i < n; i++) {
    const x: unknown = input[i];
    if (typeof x !== "number" || !Number.isFinite(x)) return FAST_FAIL;
    out[i] = x;
  }
  return out;
};

export const schemaList = (item: Witness): Witness => {
  const itemDesc = schemaDescription(item);
  const itemDec = fastDecodeOf(item);
  const itemEnc = fastEncodeOf(item);
  let fastDecode: FastCheck;
  let fastEncode: FastCheck;
  if (itemDesc?.kind === "string") {
    fastDecode = fastStringList;
    fastEncode = fastStringList;
  } else if (itemDesc?.kind === "int") {
    fastDecode = fastIntList;
    fastEncode = fastIntList;
  } else if (itemDesc?.kind === "number") {
    fastDecode = fastNumberList;
    fastEncode = fastNumberList;
  } else {
    fastDecode = (input) => {
      if (!Array.isArray(input)) return FAST_FAIL;
      const n = input.length;
      const out = alloc<unknown>(n);
      for (let i = 0; i < n; i++) {
        const r = itemDec(input[i]);
        if (r === FAST_FAIL) return FAST_FAIL;
        out[i] = r;
      }
      return out;
    };
    fastEncode = (input) => {
      if (!Array.isArray(input)) return FAST_FAIL;
      const n = input.length;
      const out = alloc<unknown>(n);
      for (let i = 0; i < n; i++) {
        const r = itemEnc(input[i]);
        if (r === FAST_FAIL) return FAST_FAIL;
        out[i] = r;
      }
      return out;
    };
  }
  return witness("list", (input, path) => {
    if (!Array.isArray(input)) return mismatch(path, "an array", input);
    const n = input.length;
    const out = alloc<unknown>(n);
    for (let i = 0; i < n; i++) {
      const result = item.decodeAt(input[i], at(path, i));
      if (result._tag === "Failure") return result;
      out[i] = result.success;
    }
    return ok(out);
  }, (input, path) => {
    if (!Array.isArray(input)) return mismatch(path, "an array", input);
    const n = input.length;
    const out = alloc<unknown>(n);
    for (let i = 0; i < n; i++) {
      const result = item.encodeAt(input[i], at(path, i));
      if (result._tag === "Failure") return result;
      out[i] = result.success;
    }
    return ok(out);
  }, undefined, { kind: "list", item }, fastDecode, fastEncode);
};

const fastOptionStringDecode: FastCheck = (v) =>
  v === null ? none : typeof v === "string" ? some(v) : FAST_FAIL;
const fastOptionStringEncode: FastCheck = (v) => {
  if (typeof v !== "object" || v === null) return FAST_FAIL;
  const option = v as { _tag?: string; value?: unknown };
  if (option._tag === "None") return null;
  if (option._tag === "Some" && typeof option.value === "string") return option.value;
  return FAST_FAIL;
};

export const schemaOption = (item: Witness): Witness => {
  const itemDesc = schemaDescription(item);
  const itemDec = fastDecodeOf(item);
  const itemEnc = fastEncodeOf(item);
  const fastDecode: FastCheck = itemDesc?.kind === "string"
    ? fastOptionStringDecode
    : (v) => {
        if (v === null) return none;
        const r = itemDec(v);
        return r === FAST_FAIL ? FAST_FAIL : some(r);
      };
  const fastEncode: FastCheck = itemDesc?.kind === "string"
    ? fastOptionStringEncode
    : (v) => {
        if (typeof v !== "object" || v === null) return FAST_FAIL;
        const option = v as { _tag?: string; value?: unknown };
        if (option._tag === "None") return null;
        if (option._tag === "Some") return itemEnc(option.value);
        return FAST_FAIL;
      };
  return witness("option", (v, path) => {
    if (v === null) return ok(none);
    const result = item.decodeAt(v, path);
    return result._tag === "Success" ? ok(some(result.success)) : mismatch(path, "Union", v);
  },
    (v, path) => {
      if (typeof v !== "object" || v === null) return mismatch(path, "an Option", v);
      const option = v as { _tag?: string; value?: unknown };
      return option._tag === "None" ? ok(null) : option._tag === "Some"
        ? item.encodeAt(option.value, path) : mismatch(path, "an Option", v);
    }, undefined, { kind: "option", item }, fastDecode, fastEncode);
};

export const schemaResult = (error: Witness, value: Witness): Witness => witness("result", (v, path) => {
  if (!isRecord(v))
    return mismatch(path, "an object with `ok` or `err`", v);
  const hasOk = Object.hasOwn(v, "ok");
  const hasErr = Object.hasOwn(v, "err");
  if (!hasOk && !hasErr) return err({ _tag: SCHEMA_ERROR, _0: [
    { path: at(path, "ok"), message: "a missing key" },
    { path: at(path, "err"), message: "a missing key" },
  ] });
  if (hasOk && !hasErr) {
    const decoded = value.decodeAt(v["ok"], at(path, "ok"));
    return decoded._tag === "Success" ? ok(ok(decoded.success)) : err({ _tag: SCHEMA_ERROR, _0: [
      ...decoded.failure._0,
      { path: at(path, "ok"), message: "an unknown key" },
    ] });
  }
  if (hasErr && !hasOk) {
    const decoded = error.decodeAt(v["err"], at(path, "err"));
    return decoded._tag === "Success" ? ok(err(decoded.success)) : err({ _tag: SCHEMA_ERROR, _0: [
      { path: at(path, "err"), message: "an unknown key" },
      ...decoded.failure._0,
    ] });
  }
  return mismatch(path, "an object with `ok` or `err`", v);
}, (v, path) => {
  if (!isRecord(v)) return mismatch(path, "a Result", v);
  return v["_tag"] === "Success" ? map(value.encodeAt(v["success"], at(path, "ok")), (success) => ({ ok: success }))
    : v["_tag"] === "Failure" ? map(error.encodeAt(v["failure"], at(path, "err")), (failure) => ({ err: failure }))
      : mismatch(path, "a Result", v);
}, undefined, { kind: "result", error, value });

export const schemaItem = (schema: Witness): Witness => schema;

export const schemaTupleOf = (items: ReadonlyArray<Witness>): Witness => witness("tuple", (v, path) => {
  if (!Array.isArray(v)) return mismatch(path, `a tuple of ${items.length}`, v);
  const out: unknown[] = [];
  for (const [i, item] of items.entries()) {
    if (i >= v.length) return err(schemaError(at(path, i), "a missing key"));
    const r = item.decodeAt(v[i], at(path, i));
    if (r._tag === "Failure") return r;
    out.push(r.success);
  }
  if (v.length > items.length) return err(schemaError(at(path, items.length), "an unknown key"));
  return ok(out);
}, (v, path) => {
  if (!Array.isArray(v)) return mismatch(path, `a tuple of ${items.length}`, v);
  const out: unknown[] = [];
  for (const [i, item] of items.entries()) {
    const r = item.encodeAt(v[i], at(path, i));
    if (r._tag === "Failure") return r;
    out.push(r.success);
  }
  return ok(out);
}, undefined, { kind: "tuple", items });

export const checkEmail = (value: string): boolean => /^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(value);
export const checkNonEmpty = (value: string): boolean => value.length > 0;
export const checkPositive = (value: number): boolean => value > 0;
export const schemaJsonCodec = (schema: Witness): Codec => schema;
export const withWire = (codec: Witness, from: Witness): Witness => node(codec, { kind: "transform", from });
export const withBlock = (codec: Witness, fields: ReadonlyArray<readonly [string, {
  readonly wire: string; readonly codec: Witness; readonly optional: boolean;
  readonly onMissing?: (unit: undefined) => unknown;
  readonly onMissingEffect?: (unit: undefined) => unknown;
}]>, ignoreExtra: boolean): Witness => node(codec, { kind: "block", fields, ignoreExtra });
export const codecTransformPure = (
  decode: (wire: unknown) => unknown,
  encode: (value: unknown) => unknown,
  from: Witness,
): Witness => witness("transform",
  (input, path) => map(from.decodeAt(input, path), decode),
  (value, path) => from.encodeAt(encode(value), path),
  undefined, { kind: "transform", from });
export const schemaValidate = (schema: Witness, value: unknown): Result<unknown, SchemaError> => schema.value(value, "");

const hasInertProblem = (input: unknown): boolean => {
  if (typeof input !== "object" || input === null) return false;
  if (knownInert.has(input)) return false;
  const active = new Set<object>();
  const walk = (value: unknown): boolean => {
    if (typeof value !== "object" || value === null) return false;
    if (active.has(value)) return true;
    active.add(value);
    for (const key in value) {
      if (!Object.hasOwn(value, key)) continue;
      const prop = Object.getOwnPropertyDescriptor(value, key);
      if (!prop || !("value" in prop)) return true;
      if (walk(prop.value)) return true;
    }
    active.delete(value);
    return false;
  };
  return walk(input);
};

const inertProblem = (input: unknown): SchemaIssue | undefined => {
  if (!hasInertProblem(input)) return undefined;
  const active = new Set<object>();
  const walk = (value: unknown, path: string): SchemaIssue | undefined => {
    if (typeof value !== "object" || value === null) return undefined;
    if (active.has(value)) return { path, message: "a cycle in the input" };
    active.add(value);
    for (const key of Object.keys(value)) {
      const next = Array.isArray(value) ? at(path, Number(key)) : at(path, key);
      const property = Object.getOwnPropertyDescriptor(value, key);
      if (!property || !("value" in property)) return { path: next, message: "a getter, not data" };
      const problem = walk(property.value, next);
      if (problem) return problem;
    }
    active.delete(value);
    return undefined;
  };
  return walk(input, "");
};

const isJson = (value: unknown, ancestors: Set<object> = new Set()): boolean => {
  if (value === null || typeof value === "string" || typeof value === "boolean") return true;
  if (typeof value === "number") return Number.isFinite(value);
  if (typeof value !== "object" || ancestors.has(value)) return false;
  ancestors.add(value);
  const valid = (Array.isArray(value) || Object.getPrototypeOf(value) === Object.prototype)
    && Object.keys(value).every((key) => {
      const property = Object.getOwnPropertyDescriptor(value, key);
      return property !== undefined && "value" in property && isJson(property.value, ancestors);
    });
  ancestors.delete(value);
  return valid;
};

const jsonResult = (input: unknown): Result<unknown, SchemaError> =>
  isJson(input) ? ok(input) : err(schemaError("", `expected JSON value, got ${describe(input)}`));

/** `Json.json`: the identity codec of any JSON value. */
export const jsonCodec: Codec = /*#__PURE__*/ Object.freeze({ kind: "json", decode: jsonResult, encode: jsonResult });

export const codecDecodeResult = <A>(codec: Codec<A>, input: unknown): Result<A, SchemaError> => {
  const problem = inertProblem(input);
  return problem ? err(schemaError(problem.path, problem.message)) : codec.decode(input);
};
export const codecEncodeResult = <A>(codec: Codec<A>, value: A): Result<unknown, SchemaError> => codec.encode(value);

export const jsonParse = (text: string): Result<unknown, SchemaError> => {
  try {
    const parsed: unknown = JSON.parse(text);
    if (typeof parsed === "object" && parsed !== null) knownInert.add(parsed);
    return ok(parsed);
  } catch (error) {
    return err(schemaError("", `not JSON: ${error instanceof Error ? error.message : String(error)}`));
  }
};

export const jsonStringify = (value: unknown): string | undefined => JSON.stringify(value);
