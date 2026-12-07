// Composite structural and nominal runtime schema builders.
import { type Result, err, ok } from "../core/data.ts";
import { item as atIndex } from "../internal.ts";
import { type Case } from "./schema_nodes.ts";
import {
  FAST_FAIL,
  type Check,
  type FastCheck,
  type SchemaError,
  type Witness,
  at,
  mismatch,
  schemaError,
  witness,
} from "./schema_core.ts";

export const isRecord = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !Array.isArray(v);

/** Sets an own property, `__proto__` too; assignment is much faster than defineProperty. */
const assign = <A>(record: Record<string, A>, key: string, item: A): void => {
  if (key === "__proto__") Object.defineProperty(record, key, { value: item, writable: true, enumerable: true, configurable: true });
  else record[key] = item;
};

export const fastDecodeOf = (w: Witness): FastCheck =>
  w.fastDecode ?? ((v: unknown) => {
    const r = w.decodeAt(v, "");
    return r._tag === "Success" ? r.success : FAST_FAIL;
  });

export const fastEncodeOf = (w: Witness): FastCheck =>
  w.fastEncode ?? ((v: unknown) => {
    const r = w.encodeAt(v, "");
    return r._tag === "Success" ? r.success : FAST_FAIL;
  });

const countOwnPlainKeys = (v: Record<string, unknown>): number => {
  let n = 0;
  for (const _k in v) n++;
  return n;
};

const makeFastRecord = (
  fieldNames: ReadonlyArray<string>,
  fns: ReadonlyArray<FastCheck>,
  hasProto: boolean,
  allProtoSafe: boolean,
  checkExactCount: boolean,
): FastCheck => {
  const fieldCount = fieldNames.length;
  if (allProtoSafe && fieldCount >= 1 && fieldCount <= 6) {
    const k0 = atIndex(fieldNames, 0);
    const f0 = atIndex(fns, 0);
    if (fieldCount === 1) {
      return (v) => {
        if (!isRecord(v) || Object.getPrototypeOf(v) !== Object.prototype) return FAST_FAIL;
        if (checkExactCount && countOwnPlainKeys(v) !== 1) return FAST_FAIL;
        const v0 = v[k0];
        if (v0 === undefined && !Object.hasOwn(v, k0)) return FAST_FAIL;
        const r0 = f0(v0);
        return r0 === FAST_FAIL ? FAST_FAIL : { [k0]: r0 };
      };
    }
    const k1 = atIndex(fieldNames, 1);
    const f1 = atIndex(fns, 1);
    if (fieldCount === 2) {
      return (v) => {
        if (!isRecord(v) || Object.getPrototypeOf(v) !== Object.prototype) return FAST_FAIL;
        if (checkExactCount && countOwnPlainKeys(v) !== 2) return FAST_FAIL;
        const v0 = v[k0], v1 = v[k1];
        if ((v0 === undefined && !Object.hasOwn(v, k0)) || (v1 === undefined && !Object.hasOwn(v, k1))) return FAST_FAIL;
        const r0 = f0(v0);
        if (r0 === FAST_FAIL) return FAST_FAIL;
        const r1 = f1(v1);
        return r1 === FAST_FAIL ? FAST_FAIL : { [k0]: r0, [k1]: r1 };
      };
    }
    const k2 = atIndex(fieldNames, 2);
    const f2 = atIndex(fns, 2);
    if (fieldCount === 3) {
      return (v) => {
        if (!isRecord(v) || Object.getPrototypeOf(v) !== Object.prototype) return FAST_FAIL;
        if (checkExactCount && countOwnPlainKeys(v) !== 3) return FAST_FAIL;
        const v0 = v[k0], v1 = v[k1], v2 = v[k2];
        if (
          (v0 === undefined && !Object.hasOwn(v, k0)) ||
          (v1 === undefined && !Object.hasOwn(v, k1)) ||
          (v2 === undefined && !Object.hasOwn(v, k2))
        ) return FAST_FAIL;
        const r0 = f0(v0);
        if (r0 === FAST_FAIL) return FAST_FAIL;
        const r1 = f1(v1);
        if (r1 === FAST_FAIL) return FAST_FAIL;
        const r2 = f2(v2);
        return r2 === FAST_FAIL ? FAST_FAIL : { [k0]: r0, [k1]: r1, [k2]: r2 };
      };
    }
    const k3 = atIndex(fieldNames, 3);
    const f3 = atIndex(fns, 3);
    if (fieldCount === 4) {
      return (v) => {
        if (!isRecord(v) || Object.getPrototypeOf(v) !== Object.prototype) return FAST_FAIL;
        if (checkExactCount && countOwnPlainKeys(v) !== 4) return FAST_FAIL;
        const v0 = v[k0], v1 = v[k1], v2 = v[k2], v3 = v[k3];
        if (
          (v0 === undefined && !Object.hasOwn(v, k0)) ||
          (v1 === undefined && !Object.hasOwn(v, k1)) ||
          (v2 === undefined && !Object.hasOwn(v, k2)) ||
          (v3 === undefined && !Object.hasOwn(v, k3))
        ) return FAST_FAIL;
        const r0 = f0(v0);
        if (r0 === FAST_FAIL) return FAST_FAIL;
        const r1 = f1(v1);
        if (r1 === FAST_FAIL) return FAST_FAIL;
        const r2 = f2(v2);
        if (r2 === FAST_FAIL) return FAST_FAIL;
        const r3 = f3(v3);
        return r3 === FAST_FAIL ? FAST_FAIL : { [k0]: r0, [k1]: r1, [k2]: r2, [k3]: r3 };
      };
    }
    const k4 = atIndex(fieldNames, 4);
    const f4 = atIndex(fns, 4);
    if (fieldCount === 5) {
      return (v) => {
        if (!isRecord(v) || Object.getPrototypeOf(v) !== Object.prototype) return FAST_FAIL;
        if (checkExactCount && countOwnPlainKeys(v) !== 5) return FAST_FAIL;
        const v0 = v[k0], v1 = v[k1], v2 = v[k2], v3 = v[k3], v4 = v[k4];
        if (
          (v0 === undefined && !Object.hasOwn(v, k0)) ||
          (v1 === undefined && !Object.hasOwn(v, k1)) ||
          (v2 === undefined && !Object.hasOwn(v, k2)) ||
          (v3 === undefined && !Object.hasOwn(v, k3)) ||
          (v4 === undefined && !Object.hasOwn(v, k4))
        ) return FAST_FAIL;
        const r0 = f0(v0);
        if (r0 === FAST_FAIL) return FAST_FAIL;
        const r1 = f1(v1);
        if (r1 === FAST_FAIL) return FAST_FAIL;
        const r2 = f2(v2);
        if (r2 === FAST_FAIL) return FAST_FAIL;
        const r3 = f3(v3);
        if (r3 === FAST_FAIL) return FAST_FAIL;
        const r4 = f4(v4);
        return r4 === FAST_FAIL ? FAST_FAIL : { [k0]: r0, [k1]: r1, [k2]: r2, [k3]: r3, [k4]: r4 };
      };
    }
    const k5 = atIndex(fieldNames, 5);
    const f5 = atIndex(fns, 5);
    return (v) => {
      if (!isRecord(v) || Object.getPrototypeOf(v) !== Object.prototype) return FAST_FAIL;
      if (checkExactCount && countOwnPlainKeys(v) !== 6) return FAST_FAIL;
      const v0 = v[k0], v1 = v[k1], v2 = v[k2], v3 = v[k3], v4 = v[k4], v5 = v[k5];
      if (
        (v0 === undefined && !Object.hasOwn(v, k0)) ||
        (v1 === undefined && !Object.hasOwn(v, k1)) ||
        (v2 === undefined && !Object.hasOwn(v, k2)) ||
        (v3 === undefined && !Object.hasOwn(v, k3)) ||
        (v4 === undefined && !Object.hasOwn(v, k4)) ||
        (v5 === undefined && !Object.hasOwn(v, k5))
      ) return FAST_FAIL;
      const r0 = f0(v0);
      if (r0 === FAST_FAIL) return FAST_FAIL;
      const r1 = f1(v1);
      if (r1 === FAST_FAIL) return FAST_FAIL;
      const r2 = f2(v2);
      if (r2 === FAST_FAIL) return FAST_FAIL;
      const r3 = f3(v3);
      if (r3 === FAST_FAIL) return FAST_FAIL;
      const r4 = f4(v4);
      if (r4 === FAST_FAIL) return FAST_FAIL;
      const r5 = f5(v5);
      return r5 === FAST_FAIL ? FAST_FAIL : { [k0]: r0, [k1]: r1, [k2]: r2, [k3]: r3, [k4]: r4, [k5]: r5 };
    };
  }
  return (v) => {
    if (!isRecord(v)) return FAST_FAIL;
    const proto: unknown = Object.getPrototypeOf(v);
    const plain = proto === Object.prototype || proto === null;
    if (checkExactCount) {
      let ownCount = 0;
      if (plain) {
        for (const _k in v) ownCount++;
      } else {
        for (const k in v) if (Object.hasOwn(v, k)) ownCount++;
      }
      if (ownCount !== fieldCount) return FAST_FAIL;
    }
    const out: Record<string, unknown> = {};
    for (let i = 0; i < fieldCount; i++) {
      const name = atIndex(fieldNames, i);
      const val = v[name];
      if ((val === undefined || !plain || !allProtoSafe) && !Object.hasOwn(v, name)) return FAST_FAIL;
      const r = atIndex(fns, i)(val);
      if (r === FAST_FAIL) return FAST_FAIL;
      if (hasProto && name === "__proto__") assign(out, name, r);
      else out[name] = r;
    }
    return out;
  };
};

export const schemaField = (label: string, schema: Witness): readonly [string, Witness] => [label, schema];

export const schemaRecordOf = (
  fields: ReadonlyArray<readonly [string, Witness]>,
  customFastDecode?: FastCheck,
  customFastEncode?: FastCheck,
): Witness => {
  const sorted = fields.toSorted(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0));
  const fieldNames = sorted.map(([name]) => name);
  const fieldDecs = sorted.map(([, fieldItem]) => fastDecodeOf(fieldItem));
  const fieldEncs = sorted.map(([, fieldItem]) => fastEncodeOf(fieldItem));
  const hasProto = fieldNames.includes("__proto__");
  const allProtoSafe = !hasProto && fieldNames.every((name) => !(name in Object.prototype));
  const fastDecode: FastCheck = customFastDecode ?? makeFastRecord(fieldNames, fieldDecs, hasProto, allProtoSafe, true);
  const fastEncode: FastCheck = customFastEncode ?? makeFastRecord(fieldNames, fieldEncs, hasProto, allProtoSafe, false);
  return witness("record", (v, path) => {
    if (!isRecord(v)) return mismatch(path, "an object", v);
    const out: Record<string, unknown> = {};
    for (const [name, item] of sorted) {
      if (!Object.hasOwn(v, name)) return err(schemaError(at(path, name), "a missing key"));
      const r = item.decodeAt(v[name], at(path, name));
      if (r._tag === "Failure") return r;
      assign(out, name, r.success);
    }
    for (const name of Object.keys(v)) if (!sorted.some(([label]) => label === name))
      return err(schemaError(at(path, name), "an unknown key"));
    return ok(out);
  }, (v, path) => {
    if (!isRecord(v)) return mismatch(path, "an object", v);
    const out: Record<string, unknown> = {};
    for (const [name, item] of sorted) {
      if (!Object.hasOwn(v, name)) return err(schemaError(at(path, name), "a missing key"));
      const r = item.encodeAt(v[name], at(path, name));
      if (r._tag === "Failure") return r;
      assign(out, name, r.success);
    }
    return ok(out);
  }, undefined, { kind: "record", fields: sorted }, fastDecode, fastEncode);
};

export const schemaCase = (constructor: unknown, fields: ReadonlyArray<Witness>): Case => {
  let current = constructor;
  // Compiler-generated constructor stages accept one positional field.
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- compiler ABI
  while (typeof current === "function") current = (current as (v: unknown) => unknown)(undefined);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- compiler ABI
  return { tag: (current as { _tag: string })._tag, fields };
};

export const schemaAdtOf = (name: string, cases: ReadonlyArray<Case>): Witness => {
  const wireByName = new Map<string, { readonly tag: string; readonly decs: ReadonlyArray<FastCheck> }>();
  const tagByFull = new Map<string, { readonly wire: string; readonly encs: ReadonlyArray<FastCheck> }>();
  for (const c of cases) {
    const wire = c.tag.split("#")[0] ?? c.tag;
    wireByName.set(wire, { tag: c.tag, decs: c.fields.map(fastDecodeOf) });
    tagByFull.set(c.tag, { wire, encs: c.fields.map(fastEncodeOf) });
  }
  const fastDecode: FastCheck = (v) => {
    if (!isRecord(v)) return FAST_FAIL;
    const rawTag = v["_tag"];
    if (typeof rawTag !== "string") return FAST_FAIL;
    const selected = wireByName.get(rawTag);
    if (selected === undefined) return FAST_FAIL;
    const out: Record<string, unknown> = { _tag: selected.tag };
    const decs = selected.decs;
    for (let i = 0; i < decs.length; i++) {
      const key = `_${i}`;
      if (!Object.hasOwn(v, key)) return FAST_FAIL;
      const r = atIndex(decs, i)(v[key]);
      if (r === FAST_FAIL) return FAST_FAIL;
      out[key] = r;
    }
    return out;
  };
  const fastEncode: FastCheck = (v) => {
    if (!isRecord(v)) return FAST_FAIL;
    const rawTag = v["_tag"];
    if (typeof rawTag !== "string") return FAST_FAIL;
    const selected = tagByFull.get(rawTag);
    if (selected === undefined) return FAST_FAIL;
    const out: Record<string, unknown> = { _tag: selected.wire };
    const encs = selected.encs;
    for (let i = 0; i < encs.length; i++) {
      const key = `_${i}`;
      const r = atIndex(encs, i)(v[key]);
      if (r === FAST_FAIL) return FAST_FAIL;
      out[key] = r;
    }
    return out;
  };
  return witness(name, (v, path) => {
    if (!isRecord(v)) return mismatch(path, "an object with a `_tag`", v);
    const selected = cases.find((c) => c.tag.split("#")[0] === v["_tag"]);
    if (!selected) return err(schemaError(at(path, "_tag"), `expected one of ${cases.map((c) => c.tag.split("#")[0]).join(", ")}`));
    const out: Record<string, unknown> = { _tag: selected.tag };
    for (let i = 0; i < selected.fields.length; i++) {
      const key = `_${i}`;
      if (!Object.hasOwn(v, key)) return err(schemaError(at(path, key), "a missing key"));
      const field = selected.fields[i];
      if (!field) throw new Error("schema case field missing");
      const r = field.decodeAt(v[key], at(path, key));
      if (r._tag === "Failure") return r;
      out[key] = r.success;
    }
    return ok(out);
  }, (v, path) => {
    if (!isRecord(v)) return mismatch(path, `a ${name}`, v);
    const selected = cases.find((c) => c.tag === v["_tag"]);
    if (!selected) return mismatch(path, `a ${name}`, v);
    const out: Record<string, unknown> = { _tag: selected.tag.split("#")[0] };
    for (let i = 0; i < selected.fields.length; i++) {
      const key = `_${i}`;
      const field = selected.fields[i];
      if (!field) throw new Error("schema case field missing");
      const r = field.encodeAt(v[key], at(path, key));
      if (r._tag === "Failure") return r;
      out[key] = r.success;
    }
    return ok(out);
  }, undefined, { kind: "adt", cases }, fastDecode, fastEncode);
};

export const schemaLazyOf = (name: string, get: (unit: undefined) => Witness): Witness => {
  let target: Witness | undefined;
  const resolve = (): Witness => target ??= get(undefined);
  return witness(name, (v, path) => resolve().decodeAt(v, path), (v, path) => resolve().encodeAt(v, path),
    undefined, { kind: "lazy", name, get: resolve });
};

export const schemaRecursive = (name: string, of: (self: Witness) => Witness): Witness => {
  const self = schemaLazyOf(name, () => {
    return made;
  });
  const made = of(self);
  return made;
};

export const schemaUnboxed = (schema: Witness): Witness => schema;

export const schemaOpaque = (name: string, reason: string): Witness => witness(name,
  (_v, path) => err(schemaError(path, reason)), (_v, path) => err(schemaError(path, reason)), (v) => ok(v),
  { kind: "opaque", reason });

export const schemaRedacted = (_item: Witness): Witness =>
  schemaOpaque("redacted", "a Redacted value has no JSON form without an explicit policy");

export const schemaLiterals = (_base: Witness, _value: unknown, values: ReadonlyArray<string | number>): Witness => {
  const check: Check = (v, path) => (typeof v === "string" || typeof v === "number") && values.includes(v)
    ? ok(v) : err(schemaError(path, `expected one of ${values.map((x) => JSON.stringify(x)).join(", ")}`));
  return witness("literals", check, check, undefined, { kind: "literals", values });
};

export const schemaEnumTags = (_base: Witness, pairs: ReadonlyArray<readonly [string, string | number]>): Witness =>
  witness("enum-tags", (v, path) => {
    if (!isRecord(v)) return mismatch(path, "an object with a `_tag`", v);
    const match = pairs.find(([name]) => name === v["_tag"]);
    return match ? ok(match[1]) : err(schemaError(at(path, "_tag"), `expected one of ${pairs.map(([name]) => name).join(", ")}`));
  }, (v, path) => {
    const match = pairs.find(([, value]) => value === v);
    return match ? ok({ _tag: match[0] }) : mismatch(path, "an enum value", v);
  }, undefined, { kind: "enum-tags", pairs });

export const schemaRefinedOf = (name: string, _known: unknown, base: Witness,
  parse: (v: unknown) => Result<unknown, SchemaError>): Witness => {
  const check: Check = (v, path) => {
    const valid = base.value(v, path);
    if (valid._tag === "Failure") return valid;
    const parsed = parse(v);
    return parsed._tag === "Success" ? ok(v) : err(schemaError(path, `not a valid ${name}`));
  };
  return witness(name, (v, path) => {
    const decoded = base.decodeAt(v, path);
    return decoded._tag === "Failure" ? decoded : check(decoded.success, path);
  }, (v, path) => {
    const valid = check(v, path);
    return valid._tag === "Failure" ? valid : base.encodeAt(v, path);
  }, check, { kind: "refined", name, known: isRecord(_known) && _known["_tag"] === "Some"
    && typeof _known["value"] === "string" ? _known["value"] : undefined, base });
};
