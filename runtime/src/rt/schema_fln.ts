// Canonical FLN codec and decoders over the runtime's structural schema witnesses.
import { type Result, err, none, ok, some } from "../core/data.ts";
import { alloc, item as atIndex } from "../internal.ts";
import { FAST_FAIL, type Codec, type FastCheck, type SchemaError, type Witness, at, witness } from "./schema_core.ts";
import { schemaDescription } from "./schema_nodes.ts";
import {
  FLN_BIGINT, FLN_BOOL, FLN_CONSTRUCTOR, FLN_FLOAT, FLN_INT, FLN_LIST, FLN_RECORD, FLN_STRING, FLN_TUPLE, FLN_UNIT,
  SUF_F32, SUF_I8, SUF_I16, SUF_I32, SUF_I64, SUF_U8, SUF_U16, SUF_U32, SUF_U64,
  compileFlnEncoder, encodeNode, fail, isObj,
} from "./schema_fln_encode.ts";

const assign = <A>(record: Record<string, A>, key: string, item: A): void => {
  if (key === "__proto__") Object.defineProperty(record, key, { value: item, writable: true, enumerable: true, configurable: true });
  else record[key] = item;
};

const suffixTagOf = (opt: unknown): string | undefined => {
  if (!isObj(opt) || opt["_tag"] !== "Some") return undefined;
  const inner = opt["value"];
  return isObj(inner) && typeof inner["_tag"] === "string" ? inner["_tag"] : undefined;
};

const describeFln = (v: unknown): string => {
  if (!isObj(v) || typeof v["_tag"] !== "string") return "a non-FLN value";
  switch (v["_tag"]) {
    case FLN_UNIT: return "()";
    case FLN_BOOL: return "Bool";
    case FLN_INT: return "Int";
    case FLN_BIGINT: return "BigInt";
    case FLN_FLOAT: return "Float";
    case FLN_STRING: return "String";
    case FLN_TUPLE: return "Tuple";
    case FLN_LIST: return "List";
    case FLN_RECORD: return "Record";
    case FLN_CONSTRUCTOR: return typeof v["_1"] === "string" ? v["_1"] : "Constructor";
    default: return "a non-FLN value";
  }
};

const decodeInt = (
  v: unknown,
  path: string,
  label: string,
  wantSuffix: string,
  min: bigint,
  max: bigint,
  asBigInt: boolean,
): Result<unknown, SchemaError> => {
  if (!isObj(v) || v["_tag"] !== FLN_INT || typeof v["_0"] !== "bigint") {
    return fail(path, `expected ${label}, got ${describeFln(v)}`);
  }
  const suf = suffixTagOf(v["_1"]);
  if (suf !== undefined && suf !== wantSuffix) {
    return fail(path, `expected ${label} suffix, got mismatched numeric suffix`);
  }
  const n = v["_0"];
  if (n < min || n > max) {
    return fail(path, `expected ${label}, an integer from ${String(min)} to ${String(max)}`);
  }
  return ok(asBigInt ? n : Number(n));
};

const decodeNode = (schema: Witness, v: unknown, path: string): Result<unknown, SchemaError> => {
  const desc = schemaDescription(schema);
  if (desc === undefined) return fail(path, "schema has no canonical FLN form");
  switch (desc.kind) {
    case "unit":
      return isObj(v) && v["_tag"] === FLN_UNIT ? ok(undefined) : fail(path, `expected (), got ${describeFln(v)}`);
    case "bool":
      return isObj(v) && v["_tag"] === FLN_BOOL && typeof v["_0"] === "boolean"
        ? ok(v["_0"]) : fail(path, `expected a boolean, got ${describeFln(v)}`);
    case "string":
      return isObj(v) && v["_tag"] === FLN_STRING && typeof v["_0"] === "string"
        ? ok(v["_0"]) : fail(path, `expected a string, got ${describeFln(v)}`);
    case "int": return decodeInt(v, path, "an Int", SUF_I32, -2147483648n, 2147483647n, false);
    case "int8": return decodeInt(v, path, "an Int8", SUF_I8, -128n, 127n, false);
    case "int16": return decodeInt(v, path, "an Int16", SUF_I16, -32768n, 32767n, false);
    case "int64": return decodeInt(v, path, "an Int64", SUF_I64, -9223372036854775808n, 9223372036854775807n, true);
    case "uint8": return decodeInt(v, path, "a UInt8", SUF_U8, 0n, 255n, false);
    case "uint16": return decodeInt(v, path, "a UInt16", SUF_U16, 0n, 65535n, false);
    case "uint32": return decodeInt(v, path, "a UInt32", SUF_U32, 0n, 4294967295n, false);
    case "uint64": return decodeInt(v, path, "a UInt64", SUF_U64, 0n, 18446744073709551615n, true);
    case "bigint":
      return isObj(v) && v["_tag"] === FLN_BIGINT && typeof v["_0"] === "bigint"
        ? ok(v["_0"]) : fail(path, `expected a BigInt, got ${describeFln(v)}`);
    case "number": {
      if (isObj(v) && v["_tag"] === FLN_FLOAT && typeof v["_0"] === "number" && suffixTagOf(v["_1"]) === undefined) {
        return Number.isFinite(v["_0"]) ? ok(v["_0"]) : fail(path, "expected a finite number");
      }
      if (isObj(v) && v["_tag"] === FLN_INT && typeof v["_0"] === "bigint" && suffixTagOf(v["_1"]) === undefined) {
        const n = Number(v["_0"]);
        return Number.isFinite(n) ? ok(n) : fail(path, "expected a finite number");
      }
      return fail(path, `expected a finite number, got ${describeFln(v)}`);
    }
    case "float32": {
      if (isObj(v) && v["_tag"] === FLN_FLOAT && typeof v["_0"] === "number") {
        const suf = suffixTagOf(v["_1"]);
        if (suf === undefined || suf === SUF_F32) {
          const f = Math.fround(v["_0"]);
          return Number.isFinite(f) ? ok(f) : fail(path, "expected a finite Float32");
        }
      }
      if (isObj(v) && v["_tag"] === FLN_INT && typeof v["_0"] === "bigint" && suffixTagOf(v["_1"]) === undefined) {
        const f = Math.fround(Number(v["_0"]));
        return Number.isFinite(f) ? ok(f) : fail(path, "expected a finite Float32");
      }
      return fail(path, `expected a Float32, got ${describeFln(v)}`);
    }
    case "never": return fail(path, `expected nothing (Never), got ${describeFln(v)}`);
    case "unknown": return ok(v);
    case "opaque": return fail(path, desc.reason);
    case "list": {
      if (!isObj(v) || v["_tag"] !== FLN_LIST || !Array.isArray(v["_0"])) {
        return fail(path, `expected a list, got ${describeFln(v)}`);
      }
      const out: unknown[] = [];
      for (let i = 0; i < v["_0"].length; i++) {
        const r = decodeNode(desc.item, v["_0"][i], at(path, i));
        if (r._tag === "Failure") return r;
        out.push(r.success);
      }
      return ok(out);
    }
    case "tuple": {
      if (!isObj(v) || v["_tag"] !== FLN_TUPLE || !Array.isArray(v["_0"])) {
        return fail(path, `expected a tuple of ${desc.items.length}, got ${describeFln(v)}`);
      }
      const items = v["_0"];
      const out: unknown[] = [];
      for (const [i, item] of desc.items.entries()) {
        if (i >= items.length) return fail(at(path, i), "a missing tuple item");
        const r = decodeNode(item, items[i], at(path, i));
        if (r._tag === "Failure") return r;
        out.push(r.success);
      }
      if (items.length > desc.items.length) return fail(at(path, desc.items.length), "an extra tuple item");
      return ok(out);
    }
    case "option": {
      if (!isObj(v) || v["_tag"] !== FLN_CONSTRUCTOR || typeof v["_1"] !== "string" || !Array.isArray(v["_2"])) {
        return fail(path, `expected None or Some, got ${describeFln(v)}`);
      }
      if (v["_1"] === "None" && v["_2"].length === 0) return ok(none);
      if (v["_1"] === "Some" && v["_2"].length === 1) {
        const r = decodeNode(desc.item, v["_2"][0], path);
        return r._tag === "Success" ? ok(some(r.success)) : r;
      }
      return fail(path, `expected None or Some, got ${v["_1"]}`);
    }
    case "result": {
      if (!isObj(v) || v["_tag"] !== FLN_CONSTRUCTOR || typeof v["_1"] !== "string" || !Array.isArray(v["_2"])) {
        return fail(path, `expected Ok or Err, got ${describeFln(v)}`);
      }
      if (v["_1"] === "Ok" && v["_2"].length === 1) {
        const r = decodeNode(desc.value, v["_2"][0], at(path, "ok"));
        return r._tag === "Success" ? ok(ok(r.success)) : r;
      }
      if (v["_1"] === "Err" && v["_2"].length === 1) {
        const r = decodeNode(desc.error, v["_2"][0], at(path, "err"));
        return r._tag === "Success" ? ok(err(r.success)) : r;
      }
      return fail(path, `expected Ok or Err, got ${v["_1"]}`);
    }
    case "record": {
      if (!isObj(v) || v["_tag"] !== FLN_RECORD || !Array.isArray(v["_0"])) {
        return fail(path, `expected a record, got ${describeFln(v)}`);
      }
      const byKey = new Map<string, unknown>();
      for (const pair of v["_0"]) {
        if (Array.isArray(pair) && typeof pair[0] === "string") byKey.set(pair[0], pair[1]);
      }
      const out: Record<string, unknown> = {};
      for (const [name, fieldSchema] of desc.fields) {
        if (!byKey.has(name)) return fail(at(path, name), "a missing key");
        const r = decodeNode(fieldSchema, byKey.get(name), at(path, name));
        if (r._tag === "Failure") return r;
        assign(out, name, r.success);
      }
      for (const name of byKey.keys()) {
        if (!desc.fields.some(([label]) => label === name)) return fail(at(path, name), "an unknown key");
      }
      return ok(out);
    }
    case "adt": {
      if (!isObj(v) || v["_tag"] !== FLN_CONSTRUCTOR || typeof v["_1"] !== "string" || !Array.isArray(v["_2"])) {
        return fail(path, `expected a constructor, got ${describeFln(v)}`);
      }
      const name = v["_1"];
      const args = v["_2"];
      const selected = desc.cases.find((c) => c.tag.split("#")[0] === name);
      if (!selected) {
        return fail(path, `expected one of ${desc.cases.map((c) => c.tag.split("#")[0]).join(", ")}`);
      }
      if (args.length !== selected.fields.length) {
        return fail(path, `constructor ${name} expects ${selected.fields.length} argument(s), got ${args.length}`);
      }
      const out: Record<string, unknown> = { _tag: selected.tag };
      for (let i = 0; i < selected.fields.length; i++) {
        const field = selected.fields[i];
        if (!field) continue;
        const r = decodeNode(field, args[i], at(path, `_${i}`));
        if (r._tag === "Failure") return r;
        out[`_${i}`] = r.success;
      }
      return ok(out);
    }
    case "lazy": return decodeNode(desc.get(), v, path);
    case "literals": {
      let raw: string | number | undefined;
      if (isObj(v) && v["_tag"] === FLN_STRING && typeof v["_0"] === "string") raw = v["_0"];
      else if (isObj(v) && v["_tag"] === FLN_INT && typeof v["_0"] === "bigint") raw = Number(v["_0"]);
      if (raw !== undefined && desc.values.includes(raw)) return ok(raw);
      return fail(path, `expected one of ${desc.values.map((x) => JSON.stringify(x)).join(", ")}`);
    }
    case "enum-tags": {
      if (!isObj(v) || v["_tag"] !== FLN_CONSTRUCTOR || typeof v["_1"] !== "string" || !Array.isArray(v["_2"]) || v["_2"].length !== 0) {
        return fail(path, `expected one of ${desc.pairs.map(([n]) => n).join(", ")}`);
      }
      const hit = desc.pairs.find(([n]) => n === v["_1"]);
      return hit ? ok(hit[1]) : fail(path, `expected one of ${desc.pairs.map(([n]) => n).join(", ")}`);
    }
    case "refined": {
      const r = decodeNode(desc.base, v, path);
      if (r._tag === "Failure") return r;
      const checked = schema.value(r.success, path);
      return checked._tag === "Failure" ? checked : ok(r.success);
    }
    default: return fail(path, "schema has no canonical FLN form");
  }
};

const compileFlnDecoder = (schema: Witness): FastCheck => {
  const desc = schemaDescription(schema);
  if (desc === undefined) return () => FAST_FAIL;
  switch (desc.kind) {
    case "unit":
      return (v) => (isObj(v) && v["_tag"] === FLN_UNIT ? undefined : FAST_FAIL);
    case "bool":
      return (v) => (isObj(v) && v["_tag"] === FLN_BOOL && typeof v["_0"] === "boolean" ? v["_0"] : FAST_FAIL);
    case "string":
      return (v) => (isObj(v) && v["_tag"] === FLN_STRING && typeof v["_0"] === "string" ? v["_0"] : FAST_FAIL);
    case "int":
      return (v) => {
        if (!isObj(v) || v["_tag"] !== FLN_INT || typeof v["_0"] !== "bigint") return FAST_FAIL;
        if (v["_1"] !== none) {
          const suf = suffixTagOf(v["_1"]);
          if (suf !== undefined && suf !== SUF_I32) return FAST_FAIL;
        }
        const n = v["_0"];
        return n >= -2147483648n && n <= 2147483647n ? Number(n) : FAST_FAIL;
      };
    case "number":
      return (v) => {
        if (!isObj(v) || (v["_1"] !== none && suffixTagOf(v["_1"]) !== undefined)) return FAST_FAIL;
        if (v["_tag"] === FLN_FLOAT && typeof v["_0"] === "number" && Number.isFinite(v["_0"])) return v["_0"];
        if (v["_tag"] === FLN_INT && typeof v["_0"] === "bigint") {
          const n = Number(v["_0"]);
          return Number.isFinite(n) ? n : FAST_FAIL;
        }
        return FAST_FAIL;
      };
    case "list": {
      const elem = compileFlnDecoder(desc.item);
      return (v) => {
        if (!isObj(v) || v["_tag"] !== FLN_LIST || !Array.isArray(v["_0"])) return FAST_FAIL;
        const arr = v["_0"];
        const n = arr.length;
        const out = alloc<unknown>(n);
        for (let i = 0; i < n; i++) {
          const r = elem(arr[i]);
          if (r === FAST_FAIL) return FAST_FAIL;
          out[i] = r;
        }
        return out;
      };
    }
    case "option": {
      const inner = compileFlnDecoder(desc.item);
      return (v) => {
        if (!isObj(v) || v["_tag"] !== FLN_CONSTRUCTOR || typeof v["_1"] !== "string" || !Array.isArray(v["_2"])) {
          return FAST_FAIL;
        }
        if (v["_1"] === "None" && v["_2"].length === 0) return none;
        if (v["_1"] === "Some" && v["_2"].length === 1) {
          const r = inner(v["_2"][0]);
          return r === FAST_FAIL ? FAST_FAIL : some(r);
        }
        return FAST_FAIL;
      };
    }
    case "record": {
      const fieldCount = desc.fields.length;
      const names = desc.fields.map(([name]) => name);
      const decs = desc.fields.map(([, fs]) => compileFlnDecoder(fs));
      const indexByName = new Map<string, number>();
      for (let i = 0; i < fieldCount; i++) indexByName.set(atIndex(names, i), i);
      const hasProto = indexByName.has("__proto__");
      const decodeFallback = (pairs: ReadonlyArray<unknown>): unknown => {
        const vals = alloc<unknown>(fieldCount);
        let filled = 0;
        for (let i = 0; i < pairs.length; i++) {
          const pair: unknown = pairs[i];
          if (!Array.isArray(pair) || typeof pair[0] !== "string") continue;
          const idx = indexByName.get(pair[0]);
          if (idx === undefined) return FAST_FAIL;
          if (vals[idx] === undefined) filled++;
          vals[idx] = pair[1];
        }
        if (filled !== fieldCount) return FAST_FAIL;
        const out: Record<string, unknown> = {};
        for (let i = 0; i < fieldCount; i++) {
          const r = atIndex(decs, i)(vals[i]);
          if (r === FAST_FAIL) return FAST_FAIL;
          const name = atIndex(names, i);
          if (hasProto && name === "__proto__") assign(out, name, r);
          else out[name] = r;
        }
        return out;
      };
      if (!hasProto && fieldCount === 6) {
        const k0 = atIndex(names, 0), k1 = atIndex(names, 1), k2 = atIndex(names, 2);
        const k3 = atIndex(names, 3), k4 = atIndex(names, 4), k5 = atIndex(names, 5);
        const d0 = atIndex(decs, 0), d1 = atIndex(decs, 1), d2 = atIndex(decs, 2);
        const d3 = atIndex(decs, 3), d4 = atIndex(decs, 4), d5 = atIndex(decs, 5);
        return (v) => {
          if (!isObj(v) || v["_tag"] !== FLN_RECORD || !Array.isArray(v["_0"])) return FAST_FAIL;
          const pairs = v["_0"];
          if (pairs.length === 6) {
            const p0: unknown = pairs[0], p1: unknown = pairs[1], p2: unknown = pairs[2];
            const p3: unknown = pairs[3], p4: unknown = pairs[4], p5: unknown = pairs[5];
            if (
              Array.isArray(p0) && p0[0] === k0 &&
              Array.isArray(p1) && p1[0] === k1 &&
              Array.isArray(p2) && p2[0] === k2 &&
              Array.isArray(p3) && p3[0] === k3 &&
              Array.isArray(p4) && p4[0] === k4 &&
              Array.isArray(p5) && p5[0] === k5
            ) {
              const r0 = d0(p0[1]); if (r0 === FAST_FAIL) return FAST_FAIL;
              const r1 = d1(p1[1]); if (r1 === FAST_FAIL) return FAST_FAIL;
              const r2 = d2(p2[1]); if (r2 === FAST_FAIL) return FAST_FAIL;
              const r3 = d3(p3[1]); if (r3 === FAST_FAIL) return FAST_FAIL;
              const r4 = d4(p4[1]); if (r4 === FAST_FAIL) return FAST_FAIL;
              const r5 = d5(p5[1]); if (r5 === FAST_FAIL) return FAST_FAIL;
              const out: Record<string, unknown> = {};
              out[k0] = r0;
              out[k1] = r1;
              out[k2] = r2;
              out[k3] = r3;
              out[k4] = r4;
              out[k5] = r5;
              return out;
            }
          }
          return decodeFallback(pairs);
        };
      }
      return (v) => {
        if (!isObj(v) || v["_tag"] !== FLN_RECORD || !Array.isArray(v["_0"])) return FAST_FAIL;
        const pairs = v["_0"];
        // Canonical FLN records arrive already sorted in `names` order: decode directly without Map lookups.
        if (pairs.length === fieldCount) {
          let inOrder = true;
          for (let i = 0; i < fieldCount; i++) {
            const pair: unknown = pairs[i];
            if (!Array.isArray(pair) || pair[0] !== atIndex(names, i)) {
              inOrder = false;
              break;
            }
          }
          if (inOrder) {
            const out: Record<string, unknown> = {};
            for (let i = 0; i < fieldCount; i++) {
              const pair: unknown = pairs[i];
              if (!Array.isArray(pair)) return FAST_FAIL;
              const r = atIndex(decs, i)(pair[1]);
              if (r === FAST_FAIL) return FAST_FAIL;
              const name = atIndex(names, i);
              if (hasProto && name === "__proto__") assign(out, name, r);
              else out[name] = r;
            }
            return out;
          }
        }
        return decodeFallback(pairs);
      };
    }
    default:
      return (v) => {
        const r = decodeNode(schema, v, "");
        return r._tag === "Success" ? r.success : FAST_FAIL;
      };
  }
};

const flnCodecCache = /*#__PURE__*/ new WeakMap<Witness, Codec>();

export const schemaFlnCodec = (schema: Witness): Codec => {
  const cached = flnCodecCache.get(schema);
  if (cached !== undefined) return cached;
  const codec = witness(
    "fln",
    (input, path) => decodeNode(schema, input, path),
    (value, path) => encodeNode(schema, value, path),
    schema.value,
    undefined,
    compileFlnDecoder(schema),
    compileFlnEncoder(schema),
  );
  flnCodecCache.set(schema, codec);
  return codec;
};
