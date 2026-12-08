// Canonical FLN wire tags, constructors, and encoders over runtime schema witnesses.
import { type Result, err, none, ok, some } from "../core/data.ts";
import { alloc, item as atIndex } from "../internal.ts";
import { tag } from "../tags.ts";
import { FAST_FAIL, type FastCheck, type SchemaError, type Witness, at, schemaError } from "./schema_core.ts";
import { schemaDescription } from "./schema_nodes.ts";

export const FLN_UNIT = /*#__PURE__*/ tag("Fln.Value.Unit");
export const FLN_BOOL = /*#__PURE__*/ tag("Fln.Value.Bool");
export const FLN_INT = /*#__PURE__*/ tag("Fln.Value.Int");
export const FLN_BIGINT = /*#__PURE__*/ tag("Fln.Value.BigInt");
export const FLN_FLOAT = /*#__PURE__*/ tag("Fln.Value.Float");
export const FLN_STRING = /*#__PURE__*/ tag("Fln.Value.String");
export const FLN_TUPLE = /*#__PURE__*/ tag("Fln.Value.Tuple");
export const FLN_LIST = /*#__PURE__*/ tag("Fln.Value.List");
export const FLN_RECORD = /*#__PURE__*/ tag("Fln.Value.Record");
export const FLN_CONSTRUCTOR = /*#__PURE__*/ tag("Fln.Value.Constructor");

export const SUF_I8 = /*#__PURE__*/ tag("Fln.NumSuffix.I8");
export const SUF_I16 = /*#__PURE__*/ tag("Fln.NumSuffix.I16");
export const SUF_I32 = /*#__PURE__*/ tag("Fln.NumSuffix.I32");
export const SUF_I64 = /*#__PURE__*/ tag("Fln.NumSuffix.I64");
export const SUF_U8 = /*#__PURE__*/ tag("Fln.NumSuffix.U8");
export const SUF_U16 = /*#__PURE__*/ tag("Fln.NumSuffix.U16");
export const SUF_U32 = /*#__PURE__*/ tag("Fln.NumSuffix.U32");
export const SUF_U64 = /*#__PURE__*/ tag("Fln.NumSuffix.U64");
export const SUF_F32 = /*#__PURE__*/ tag("Fln.NumSuffix.F32");

const flnUnit = (): unknown => ({ _tag: FLN_UNIT });
const flnBool = (b: boolean): unknown => ({ _tag: FLN_BOOL, _0: b });
const flnInt = (n: bigint, suf?: string): unknown => ({
  _tag: FLN_INT,
  _0: n,
  _1: suf === undefined ? none : some({ _tag: suf }),
});
const flnBigInt = (n: bigint): unknown => ({ _tag: FLN_BIGINT, _0: n });
const flnFloat = (x: number, suf?: string): unknown => ({
  _tag: FLN_FLOAT,
  _0: x,
  _1: suf === undefined ? none : some({ _tag: suf }),
});
const flnString = (s: string): unknown => ({ _tag: FLN_STRING, _0: s });
const flnTuple = (xs: ReadonlyArray<unknown>): unknown => ({ _tag: FLN_TUPLE, _0: xs });
const flnList = (xs: ReadonlyArray<unknown>): unknown => ({ _tag: FLN_LIST, _0: xs });
const flnRecord = (entries: ReadonlyArray<readonly [string, unknown]>): unknown => ({ _tag: FLN_RECORD, _0: entries });
const flnConstructor = (name: string, args: ReadonlyArray<unknown>): unknown => ({
  _tag: FLN_CONSTRUCTOR,
  _0: [],
  _1: name,
  _2: args,
});

export const isObj = (v: unknown): v is Readonly<Record<string, unknown>> =>
  typeof v === "object" && v !== null && !Array.isArray(v);

export const fail = (path: string, message: string): Result<never, SchemaError> => err(schemaError(path, message));

export const encodeNode = (schema: Witness, v: unknown, path: string): Result<unknown, SchemaError> => {
  const desc = schemaDescription(schema);
  if (desc === undefined) return fail(path, "schema has no canonical FLN form");
  switch (desc.kind) {
    case "unit": return v === undefined ? ok(flnUnit()) : fail(path, "expected ()");
    case "bool": return typeof v === "boolean" ? ok(flnBool(v)) : fail(path, "expected a boolean");
    case "string": return typeof v === "string" ? ok(flnString(v)) : fail(path, "expected a string");
    case "int": return typeof v === "number" && Number.isInteger(v) ? ok(flnInt(BigInt(v))) : fail(path, "expected an Int");
    case "int8": return typeof v === "number" ? ok(flnInt(BigInt(v), SUF_I8)) : fail(path, "expected an Int8");
    case "int16": return typeof v === "number" ? ok(flnInt(BigInt(v), SUF_I16)) : fail(path, "expected an Int16");
    case "int64": return typeof v === "bigint" ? ok(flnInt(v, SUF_I64)) : fail(path, "expected an Int64");
    case "uint8": return typeof v === "number" ? ok(flnInt(BigInt(v), SUF_U8)) : fail(path, "expected a UInt8");
    case "uint16": return typeof v === "number" ? ok(flnInt(BigInt(v), SUF_U16)) : fail(path, "expected a UInt16");
    case "uint32": return typeof v === "number" ? ok(flnInt(BigInt(v), SUF_U32)) : fail(path, "expected a UInt32");
    case "uint64": return typeof v === "bigint" ? ok(flnInt(v, SUF_U64)) : fail(path, "expected a UInt64");
    case "bigint": return typeof v === "bigint" ? ok(flnBigInt(v)) : fail(path, "expected a BigInt");
    case "number":
      if (typeof v !== "number") return fail(path, "expected a number");
      if (!Number.isFinite(v)) return fail(path, `${String(v)} has no FLN form`);
      return ok(flnFloat(v));
    case "float32": {
      if (typeof v !== "number") return fail(path, "expected a Float32");
      const f = Math.fround(v);
      if (!Number.isFinite(f)) return fail(path, `${String(f)} has no FLN form`);
      return ok(flnFloat(f, SUF_F32));
    }
    case "never": return fail(path, "expected nothing (Never)");
    case "unknown": return ok(v);
    case "opaque": return fail(path, desc.reason);
    case "list": {
      if (!Array.isArray(v)) return fail(path, "expected a list");
      const out: unknown[] = [];
      for (let i = 0; i < v.length; i++) {
        const r = encodeNode(desc.item, v[i], at(path, i));
        if (r._tag === "Failure") return r;
        out.push(r.success);
      }
      return ok(flnList(out));
    }
    case "tuple": {
      if (!Array.isArray(v)) return fail(path, `expected a tuple of ${desc.items.length}`);
      const out: unknown[] = [];
      for (const [i, item] of desc.items.entries()) {
        const r = encodeNode(item, v[i], at(path, i));
        if (r._tag === "Failure") return r;
        out.push(r.success);
      }
      return ok(flnTuple(out));
    }
    case "option": {
      if (!isObj(v)) return fail(path, "expected an Option");
      if (v["_tag"] === "None") return ok(flnConstructor("None", []));
      if (v["_tag"] === "Some") {
        const r = encodeNode(desc.item, v["value"], path);
        return r._tag === "Success" ? ok(flnConstructor("Some", [r.success])) : r;
      }
      return fail(path, "expected an Option");
    }
    case "result": {
      if (!isObj(v)) return fail(path, "expected a Result");
      if (v["_tag"] === "Success") {
        const r = encodeNode(desc.value, v["success"], at(path, "ok"));
        return r._tag === "Success" ? ok(flnConstructor("Ok", [r.success])) : r;
      }
      if (v["_tag"] === "Failure") {
        const r = encodeNode(desc.error, v["failure"], at(path, "err"));
        return r._tag === "Success" ? ok(flnConstructor("Err", [r.success])) : r;
      }
      return fail(path, "expected a Result");
    }
    case "record": {
      if (!isObj(v)) return fail(path, "expected a record");
      const out: Array<readonly [string, unknown]> = [];
      for (const [name, fieldSchema] of desc.fields) {
        if (!Object.hasOwn(v, name)) return fail(at(path, name), "a missing key");
        const r = encodeNode(fieldSchema, v[name], at(path, name));
        if (r._tag === "Failure") return r;
        out.push([name, r.success]);
      }
      return ok(flnRecord(out));
    }
    case "adt": {
      if (!isObj(v)) return fail(path, "expected a variant");
      const selected = desc.cases.find((c) => c.tag === v["_tag"]);
      if (!selected) return fail(path, "expected a variant");
      const name = selected.tag.split("#")[0] ?? selected.tag;
      const args: unknown[] = [];
      for (let i = 0; i < selected.fields.length; i++) {
        const field = selected.fields[i];
        if (!field) continue;
        const r = encodeNode(field, v[`_${i}`], at(path, `_${i}`));
        if (r._tag === "Failure") return r;
        args.push(r.success);
      }
      return ok(flnConstructor(name, args));
    }
    case "lazy": return encodeNode(desc.get(), v, path);
    case "literals":
      if (typeof v === "string") return ok(flnString(v));
      if (typeof v === "number") return ok(flnInt(BigInt(v)));
      return fail(path, "expected an enum literal");
    case "enum-tags": {
      const hit = desc.pairs.find(([, val]) => val === v);
      return hit ? ok(flnConstructor(hit[0], [])) : fail(path, "expected an enum value");
    }
    case "refined": {
      const checked = schema.value(v, path);
      return checked._tag === "Failure" ? checked : encodeNode(desc.base, v, path);
    }
    default: return fail(path, "schema has no canonical FLN form");
  }
};

export const compileFlnEncoder = (schema: Witness): FastCheck => {
  const desc = schemaDescription(schema);
  if (desc === undefined) return () => FAST_FAIL;
  switch (desc.kind) {
    case "unit":
      return (v) => (v === undefined ? flnUnit() : FAST_FAIL);
    case "bool":
      return (v) => (typeof v === "boolean" ? flnBool(v) : FAST_FAIL);
    case "string":
      return (v) => (typeof v === "string" ? flnString(v) : FAST_FAIL);
    case "int":
      return (v) => (typeof v === "number" && Number.isInteger(v) ? flnInt(BigInt(v)) : FAST_FAIL);
    case "number":
      return (v) => (typeof v === "number" && Number.isFinite(v) ? flnFloat(v) : FAST_FAIL);
    case "list": {
      const elem = compileFlnEncoder(desc.item);
      return (v) => {
        if (!Array.isArray(v)) return FAST_FAIL;
        const n = v.length;
        const out = alloc<unknown>(n);
        for (let i = 0; i < n; i++) {
          const r = elem(v[i]);
          if (r === FAST_FAIL) return FAST_FAIL;
          out[i] = r;
        }
        return flnList(out);
      };
    }
    case "option": {
      const inner = compileFlnEncoder(desc.item);
      const flnNone = flnConstructor("None", []);
      return (v) => {
        if (!isObj(v)) return FAST_FAIL;
        if (v["_tag"] === "None") return flnNone;
        if (v["_tag"] === "Some") {
          const r = inner(v["value"]);
          return r === FAST_FAIL ? FAST_FAIL : flnConstructor("Some", [r]);
        }
        return FAST_FAIL;
      };
    }
    case "record": {
      const fieldCount = desc.fields.length;
      const names = desc.fields.map(([name]) => name);
      const encs = desc.fields.map(([, fs]) => compileFlnEncoder(fs));
      const allProtoSafe = !names.includes("__proto__") && names.every((name) => !(name in Object.prototype));
      if (allProtoSafe && fieldCount === 6) {
        const k0 = atIndex(names, 0), k1 = atIndex(names, 1), k2 = atIndex(names, 2);
        const k3 = atIndex(names, 3), k4 = atIndex(names, 4), k5 = atIndex(names, 5);
        const e0 = atIndex(encs, 0), e1 = atIndex(encs, 1), e2 = atIndex(encs, 2);
        const e3 = atIndex(encs, 3), e4 = atIndex(encs, 4), e5 = atIndex(encs, 5);
        return (v) => {
          if (!isObj(v) || Object.getPrototypeOf(v) !== Object.prototype) return FAST_FAIL;
          const v0 = v[k0], v1 = v[k1], v2 = v[k2], v3 = v[k3], v4 = v[k4], v5 = v[k5];
          if (
            (v0 === undefined && !Object.hasOwn(v, k0)) ||
            (v1 === undefined && !Object.hasOwn(v, k1)) ||
            (v2 === undefined && !Object.hasOwn(v, k2)) ||
            (v3 === undefined && !Object.hasOwn(v, k3)) ||
            (v4 === undefined && !Object.hasOwn(v, k4)) ||
            (v5 === undefined && !Object.hasOwn(v, k5))
          ) return FAST_FAIL;
          const r0 = e0(v0); if (r0 === FAST_FAIL) return FAST_FAIL;
          const r1 = e1(v1); if (r1 === FAST_FAIL) return FAST_FAIL;
          const r2 = e2(v2); if (r2 === FAST_FAIL) return FAST_FAIL;
          const r3 = e3(v3); if (r3 === FAST_FAIL) return FAST_FAIL;
          const r4 = e4(v4); if (r4 === FAST_FAIL) return FAST_FAIL;
          const r5 = e5(v5); if (r5 === FAST_FAIL) return FAST_FAIL;
          return flnRecord([[k0, r0], [k1, r1], [k2, r2], [k3, r3], [k4, r4], [k5, r5]]);
        };
      }
      return (v) => {
        if (!isObj(v)) return FAST_FAIL;
        const out = alloc<readonly [string, unknown]>(fieldCount);
        for (let i = 0; i < fieldCount; i++) {
          const name = atIndex(names, i);
          if (!Object.hasOwn(v, name)) return FAST_FAIL;
          const r = atIndex(encs, i)(v[name]);
          if (r === FAST_FAIL) return FAST_FAIL;
          out[i] = [name, r];
        }
        return flnRecord(out);
      };
    }
    default:
      return (v) => {
        const r = encodeNode(schema, v, "");
        return r._tag === "Success" ? r.success : FAST_FAIL;
      };
  }
};
