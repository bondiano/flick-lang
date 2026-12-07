// Property tests comparing optimized `equals`, `sameValue`, `hash`, `structural`,
// and `derive` against a verbatim copy of the pre-#1077 reference oracle.
// oxlint-disable typescript/no-unsafe-type-assertion -- oracle mirrors the untyped dynamic dictionary ABI
import assert from "node:assert/strict";
import { test } from "node:test";
import {
  type Data,
  type Dict,
  EQ,
  type FieldDict,
  GT,
  LT,
  type Ordering,
  compare,
  derive,
  equals,
  gadt,
  gadtMarker,
  hash,
  none,
  ok,
  err,
  sameValue,
  some,
  structural,
} from "../src/core/data.ts";

import { item } from "../src/internal.ts";
const has = Object.hasOwn;
const keys = Object.keys;
const isObj = (a: unknown): a is Readonly<Record<PropertyKey, unknown>> => typeof a === "object" && a !== null;
const oracleOwnKeys = (v: Readonly<Record<PropertyKey, unknown>>): Array<string> =>
  keys(v).filter((k) => k.charCodeAt(0) !== 36);
const oracleBuiltinField = (v: Readonly<Record<string, unknown>>): string | undefined => {
  const t = v["_tag"];
  const k = t === "Some" ? "value" : t === "Success" ? "success" : t === "Failure" ? "failure" : t === "None" ? "" : undefined;
  if (k === undefined) return undefined;
  const n = keys(v).length - (has(v, "_tag") ? 1 : 0);
  return k ? (n === 1 && has(v, k) ? k : undefined) : n === 0 ? "" : undefined;
};
const oracleEqFields = (
  a: Readonly<Record<PropertyKey, unknown>>,
  b: Readonly<Record<PropertyKey, unknown>>,
  strictZero: boolean,
  skipHeld = false,
): boolean => {
  const ak = skipHeld ? oracleOwnKeys(a) : keys(a);
  const bk = skipHeld ? oracleOwnKeys(b) : keys(b);
  return ak.length === bk.length && ak.every((k) => has(b, k) && oracleEqValues(a[k], b[k], strictZero));
};
const oracleEqValues = (a: unknown, b: unknown, strictZero: boolean): boolean => {
  // oxlint-disable-next-line no-self-compare -- SameValueZero oracle
  if (strictZero ? Object.is(a, b) : a === b || (a !== a && b !== b)) return true;
  if (!isObj(a) || !isObj(b)) return false;
  if (gadtMarker in a && gadtMarker in b) return oracleEqFields(a, b, strictZero, true);
  const aKey = oracleBuiltinField(a);
  const bKey = oracleBuiltinField(b);
  if (aKey !== undefined && bKey !== undefined) {
    return aKey === bKey && (!aKey || oracleEqValues(a[aKey], b[aKey], strictZero));
  }
  if (Array.isArray(a)) {
    return Array.isArray(b) && a.length === b.length && a.every((x, i) => oracleEqValues(x, b[i], strictZero));
  }
  if (Array.isArray(b)) return false;
  const proto: unknown = Object.getPrototypeOf(a);
  if (proto !== Object.getPrototypeOf(b) || (proto !== Object.prototype && proto !== null)) return false;
  return oracleEqFields(a, b, strictZero);
};
const oracleHashString = (s: string): number => {
  let h = 5381;
  for (let i = 0; i < s.length; i++) h = (Math.imul(h, 33) ^ s.charCodeAt(i)) | 0;
  return h;
};
const oracleCombine = (h: number, x: number): number => (Math.imul(h, 31) + x) | 0;
const oracleHash = (a: unknown): number => {
  if (typeof a === "number") return oracleHashString(Object.is(a, -0) ? "0" : String(a));
  if (!isObj(a)) return oracleHashString(`${typeof a}:${String(a)}`);
  if (gadtMarker in a) {
    return oracleOwnKeys(a)
      .toSorted()
      .reduce((h, k) => oracleCombine(oracleCombine(h, oracleHashString(k)), oracleHash(a[k])), 13);
  }
  const key = oracleBuiltinField(a);
  if (key !== undefined && (key === "success" || key === "failure")) {
    return oracleCombine(oracleCombine(13, oracleHashString(key === "success" ? "Success" : "Failure")), oracleHash(a[key]));
  }
  if (Array.isArray(a)) {
    return (a as ReadonlyArray<unknown>).reduce<number>((acc, x) => oracleCombine(acc, oracleHash(x)), 7);
  }
  return keys(a)
    .toSorted()
    .reduce((h, k) => oracleCombine(oracleCombine(h, oracleHashString(k)), oracleHash(a[k])), 13);
};

const oracleFieldsOf = (v: Readonly<Record<string, unknown>> | ReadonlyArray<unknown>): ReadonlyArray<unknown> =>
  Array.isArray(v) ? v : keys(v).toSorted().map((k) => (v as Readonly<Record<string, unknown>>)[k]);

const oracleStructural = (name: string, dicts: ReadonlyArray<FieldDict>): Dict => {
  switch (name) {
    case "Eq":
      return {
        eq: (a: Readonly<Record<string, unknown>> | ReadonlyArray<unknown>) =>
          (b: Readonly<Record<string, unknown>> | ReadonlyArray<unknown>) =>
            oracleFieldsOf(a).every((x, i) => item(dicts, i).eq(x)(oracleFieldsOf(b)[i])),
      };
    case "Ord":
      return {
        compare: (a: Readonly<Record<string, unknown>> | ReadonlyArray<unknown>) =>
          (b: Readonly<Record<string, unknown>> | ReadonlyArray<unknown>) => {
            const xs = oracleFieldsOf(a);
            const ys = oracleFieldsOf(b);
            for (let i = 0; i < xs.length; i++) {
              const o = item(dicts, i).compare(xs[i])(ys[i]);
              if (o._tag !== EQ._tag) return o;
            }
            return EQ;
          },
      };
    default:
      return {
        hash: (a: Readonly<Record<string, unknown>> | ReadonlyArray<unknown>) =>
          oracleFieldsOf(a).reduce<number>((h, x, i) => oracleCombine(h, item(dicts, i).hash(x)), 11),
      };
  }
};

type CInfo = readonly [string, string, number, string?, (string | number)?];
const oracleIsOf = (c: CInfo, v: unknown): boolean => {
  const rep = c[3];
  if (rep === undefined) return isObj(v) && "_tag" in v && v["_tag"] === c[0];
  if (rep === "literal") return v === c[4];
  return rep === "unboxed" || rep === (Array.isArray(v) ? "array" : typeof v);
};
const oraclePartsOf = (c: CInfo, v: unknown): Array<unknown> => {
  if (c[3] === "literal") return [];
  if (c[3] !== undefined) return [v];
  return isObj(v) ? Array.from({ length: c[2] }, (_, k) => (v as unknown as Data)[`_${k}`]) : [];
};
const oracleDerive = (name: string, fields: () => ReadonlyArray<FieldDict>, ctors: ReadonlyArray<CInfo>): Dict => {
  const ds = fields();
  const variant = (v: unknown) => {
    const i = ctors.findIndex((c) => oracleIsOf(c, v));
    const offset = ctors.slice(0, i).reduce((n, c) => n + c[2], 0);
    return { i, offset, arity: item(ctors, i)[2] };
  };
  if (name === "Eq") {
    return {
      eq: (a: unknown) => (b: unknown) => {
        const va = variant(a);
        if (va.i !== variant(b).i) return false;
        const pa = oraclePartsOf(item(ctors, va.i), a);
        const pb = oraclePartsOf(item(ctors, va.i), b);
        return pa.every((x, k) => item(ds, va.offset + k).eq(x)(pb[k]));
      },
    };
  }
  if (name === "Ord") {
    return {
      compare: (a: unknown) => (b: unknown) => {
        const va = variant(a);
        const vb = variant(b);
        if (va.i !== vb.i) return va.i < vb.i ? LT : GT;
        const pa = oraclePartsOf(item(ctors, va.i), a);
        const pb = oraclePartsOf(item(ctors, vb.i), b);
        for (let k = 0; k < va.arity; k++) {
          const o = item(ds, va.offset + k).compare(pa[k])(pb[k]);
          if (o._tag !== EQ._tag) return o;
        }
        return EQ;
      },
    };
  }
  return {
    hash: (a: unknown) => {
      const va = variant(a);
      return oraclePartsOf(item(ctors, va.i), a).reduce<number>((h, x, k) => oracleCombine(h, item(ds, va.offset + k).hash(x)), va.i);
    },
  };
};

// Deterministic PRNG
let seed = 0x12345678;
const rand = (): number => {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed;
};
const pick = <A>(xs: ReadonlyArray<A>): A => item(xs, rand() % xs.length);

const primDict: FieldDict = {
  eq: (a) => (b) => equals(a, b),
  compare: (a) => (b) => compare(a as number, b as number),
  hash: (a) => hash(a),
  show: (a) => String(a),
  parse: () => undefined,
  get $Eq() { return primDict; },
};

const edgeNumbers = [0, -0, 1, -1, 42, -42, 2147483647, -2147483648, 3.14, -3.14, Infinity, -Infinity, Number.NaN];
const edgeStrings = ["", "a", "even", "odd", "hello world", "🚀", "0", "string:"];

test("equals, sameValue, and hash match oracle on random nested values, NaN, -0, and GADT values", () => {
  const genVal = (depth: number): unknown => {
    const kind = depth <= 0 ? rand() % 5 : rand() % 10;
    switch (kind) {
      case 0: return pick(edgeNumbers);
      case 1: return pick(edgeStrings);
      case 2: return (rand() & 1) === 0;
      case 3: return undefined;
      case 4: return BigInt((rand() % 200) - 100);
      case 5: return [genVal(depth - 1), genVal(depth - 1)];
      case 6: return { a: genVal(depth - 1), b: genVal(depth - 1), c: pick(edgeStrings) };
      case 7: return (rand() & 1) === 0 ? none : some(genVal(depth - 1));
      case 8: return (rand() & 1) === 0 ? ok(genVal(depth - 1)) : err(pick(edgeStrings));
      default: {
        // GADT with held dictionary key $0 (must be ignored by equals/sameValue/hash)
        return gadt({ _tag: "Test.Box", _0: genVal(depth - 1), $0: { tag: rand() } });
      }
    }
  };

  const pool = Array.from({ length: 120 }, () => genVal(2));
  for (let i = 0; i < pool.length; i++) {
    const a = pool[i];
    assert.equal(hash(a), oracleHash(a), `hash mismatch for ${String(a)}`);
    for (let j = 0; j < 20; j++) {
      const b = pool[(i + j) % pool.length];
      assert.equal(equals(a, b), oracleEqValues(a, b, false));
      assert.equal(sameValue(a, b), oracleEqValues(a, b, true));
    }
  }
  // Explicitly check GADT held dict ignored even when different
  const g1 = gadt({ _tag: "Test.Box", _0: 7, $0: { id: 1 } });
  const g2 = gadt({ _tag: "Test.Box", _0: 7, $0: { id: 2 } });
  assert.equal(equals(g1, g2), true);
  assert.equal(sameValue(g1, g2), true);
  assert.equal(hash(g1), hash(g2));
  // Explicit -0 vs +0 and NaN checks
  assert.equal(equals(-0, 0), true);
  assert.equal(sameValue(-0, 0), false);
  assert.equal(hash(-0), hash(0));
  assert.equal(equals(Number.NaN, Number.NaN), true);
  assert.equal(sameValue(Number.NaN, Number.NaN), true);
});

test("structural Eq/Ord/Hash match oracle on records (including differing key order and undefined fields) and tuples", () => {
  const ds = [primDict, primDict, primDict];
  const eqAct = structural("Eq", ds) as { eq: (a: unknown) => (b: unknown) => boolean };
  const ordAct = structural("Ord", ds) as { compare: (a: unknown) => (b: unknown) => Ordering };
  const hashAct = structural("Hash", ds) as { hash: (a: unknown) => number };
  const eqRef = oracleStructural("Eq", ds) as { eq: (a: unknown) => (b: unknown) => boolean };
  const ordRef = oracleStructural("Ord", ds) as { compare: (a: unknown) => (b: unknown) => Ordering };
  const hashRef = oracleStructural("Hash", ds) as { hash: (a: unknown) => number };

  const recs = Array.from({ length: 80 }, (_, idx) =>
    idx % 3 === 0
      ? { y: pick(edgeNumbers), label: pick(edgeStrings), x: pick(edgeNumbers) } // non-canonical key order
      : { label: pick(edgeStrings), x: idx % 7 === 0 ? undefined : pick(edgeNumbers), y: pick(edgeNumbers) },
  );
  for (let i = 0; i < recs.length; i++) {
    const a = item(recs, i);
    assert.equal(hashAct.hash(a), hashRef.hash(a));
    for (let j = 0; j < 10; j++) {
      const b = item(recs, (i + j) % recs.length);
      assert.equal(eqAct.eq(a)(b), eqRef.eq(a)(b));
      if (a.x !== undefined && b.x !== undefined) {
        assert.equal(ordAct.compare(a)(b)._tag, ordRef.compare(a)(b)._tag);
      }
    }
  }

  const ds2 = [primDict, primDict];
  const tupEqAct = structural("Eq", ds2) as { eq: (a: unknown) => (b: unknown) => boolean };
  const tupHashAct = structural("Hash", ds2) as { hash: (a: unknown) => number };
  const tupEqRef = oracleStructural("Eq", ds2) as { eq: (a: unknown) => (b: unknown) => boolean };
  const tupHashRef = oracleStructural("Hash", ds2) as { hash: (a: unknown) => number };
  for (let i = 0; i < 60; i++) {
    const t1 = [pick(edgeNumbers), pick(edgeStrings)];
    const t2 = [pick(edgeNumbers), pick(edgeStrings)];
    assert.equal(tupEqAct.eq(t1)(t2), tupEqRef.eq(t1)(t2));
    assert.equal(tupHashAct.hash(t1), tupHashRef.hash(t1));
  }
});

const sixPrimFields = (): ReadonlyArray<FieldDict> => [primDict, primDict, primDict, primDict, primDict, primDict];

test("derive Eq/Ord/Hash match oracle on tagged, literal, unboxed, and typeof constructors", () => {
  const ctors: ReadonlyArray<CInfo> = [
    ["T.LitA", "LitA", 0, "literal", "alpha"],
    ["T.Num", "Num", 1, "number"],
    ["T.Pair", "Pair", 2],
    ["T.Tri", "Tri", 3],
  ];
  const eqAct = derive("Eq", sixPrimFields, ctors, null) as { eq: (a: unknown) => (b: unknown) => boolean };
  const ordAct = derive("Ord", sixPrimFields, ctors, null) as { compare: (a: unknown) => (b: unknown) => Ordering };
  const hashAct = derive("Hash", sixPrimFields, ctors, null) as { hash: (a: unknown) => number };
  const eqRef = oracleDerive("Eq", sixPrimFields, ctors) as { eq: (a: unknown) => (b: unknown) => boolean };
  const ordRef = oracleDerive("Ord", sixPrimFields, ctors) as { compare: (a: unknown) => (b: unknown) => Ordering };
  const hashRef = oracleDerive("Hash", sixPrimFields, ctors) as { hash: (a: unknown) => number };

  const vals: Array<unknown> = [
    "alpha",
    0,
    -0,
    Number.NaN,
    42,
    { _tag: "T.Pair", _0: 1, _1: "a" },
    { _tag: "T.Pair", _0: 1, _1: "b" },
    { _tag: "T.Tri", _0: -0, _1: Number.NaN, _2: "x" },
    { _tag: "T.Tri", _0: 0, _1: Number.NaN, _2: "x" },
    { _tag: "T.Tri", _0: 1, _1: 2, _2: "y" },
  ];
  for (const a of vals) {
    assert.equal(hashAct.hash(a), hashRef.hash(a));
    for (const b of vals) {
      assert.equal(eqAct.eq(a)(b), eqRef.eq(a)(b));
      assert.equal(ordAct.compare(a)(b)._tag, ordRef.compare(a)(b)._tag);
    }
  }
});
