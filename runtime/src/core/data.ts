// The data ABI of compiled Flick code without Effect: an ADT value is
// `{ _tag, _0, _1, … }` with a qualified tag, a record is a plain object, a
// tuple or a list a dense array, Unit `undefined`. Option and Result have
// the same fields as those of the Effect library (`{ _tag: "Some", value }`,
// `{ _tag: "Success", success }`, …) as plain objects, so compiled matches
// read either.
// Equality is canonical: structural, SameValueZero on numbers.
import { item } from "../internal.ts";
import { constructorName } from "../tags.ts";
import {
  EQ,
  GT,
  LT,
  type Ordering,
  gadtMarker,
  none,
  runtimeEquals,
  runtimeHash,
  runtimeSequence,
  some,
} from "./values.ts";

export * from "./values.ts";
export { type Dict, type FieldDict, derive, structural } from "./derive.ts";

const isObject = (a: unknown): a is Readonly<Record<PropertyKey, unknown>> => typeof a === "object" && a !== null;
const has = Object.hasOwn;
const keys = Object.keys;

type RecordFields = Readonly<Record<string, unknown>>;

/** A shallow record union: the right value wins, with canonical output labels. */
export const recordOverlay = (left: RecordFields, right: RecordFields): RecordFields => {
  const entries = [...Object.entries(left), ...Object.entries(right)]
    .toSorted(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0));
  const out: Record<string, unknown> = {};
  for (const [label, value] of entries) {
    Object.defineProperty(out, label, { value, enumerable: true, writable: true, configurable: true });
  }
  return out;
};

/** A key `$0`, `$1` …: a dictionary a value of a GADT holds, which `==` and `hash` leave out. */
const ownKeys = (value: Readonly<Record<PropertyKey, unknown>>): Array<string> =>
  keys(value).filter((k) => k.charCodeAt(0) !== 36);

/**
 * Returns the payload field name of an Option or Result (or `""` for `None`),
 * handling both Flick's own-property `_tag` and Effect's prototype `_tag`.
 */
const builtinField = (value: Readonly<Record<string, unknown>>): string | undefined => {
  const v = value["_tag"];
  const k = v === "Some" ? "value" : v === "Success" ? "success" : v === "Failure" ? "failure" : v === "None" ? "" : undefined;
  if (k === undefined || (k !== "" && !has(value, k))) return undefined;
  for (const p in value) if (has(value, p) && p !== "_tag" && (!k || p !== k)) return undefined;
  return k;
};

const eqFields = (
  a: Readonly<Record<PropertyKey, unknown>>,
  b: Readonly<Record<PropertyKey, unknown>>,
  strictZero: boolean,
  skipHeld = false,
): boolean => {
  let n = 0;
  for (const k in a) {
    if (has(a, k) && (!skipHeld || k.charCodeAt(0) !== 36)) {
      n++;
      if (!has(b, k) || !eqValues(a[k], b[k], strictZero)) return false;
    }
  }
  for (const k in b) if (has(b, k) && (!skipHeld || k.charCodeAt(0) !== 36) && --n < 0) return false;
  return n === 0;
};

const eqValues = (a: unknown, b: unknown, strictZero: boolean): boolean => {
  // oxlint-disable-next-line no-self-compare -- SameValueZero: NaN equals NaN
  if (strictZero ? Object.is(a, b) : a === b || (a !== a && b !== b)) return true;
  if (!isObject(a) || !isObject(b)) return false;
  const custom = a[runtimeEquals];
  if (typeof custom === "function") return custom.call(a, b, strictZero) === true;
  const aKey = builtinField(a);
  const bKey = builtinField(b);
  if (aKey !== undefined && bKey !== undefined) {
    return aKey === bKey && (!aKey || eqValues(a[aKey], b[aKey], strictZero));
  }
  const hostEqual = a["~effect/Equal"];
  if (typeof hostEqual === "function" && typeof b["~effect/Equal"] === "function") {
    return hostEqual.call(a, b) === true;
  }
  // A flat chunk can compare with a tree through the tree's equality hook.
  if (Array.isArray(a)) {
    if (Array.isArray(b)) {
      if (a.length !== b.length) return false;
      for (let i = 0; i < a.length; i++) {
        if (!eqValues(a[i], b[i], strictZero)) return false;
      }
      return true;
    }
    return runtimeSequence in b && eqValues(b, a, strictZero);
  }
  if (Array.isArray(b)) return false;
  // Class instances without a Flick equality hook compare by identity.
  const proto: unknown = Object.getPrototypeOf(a);
  if (proto !== Object.getPrototypeOf(b) || (proto !== Object.prototype && proto !== null)) return false;
  return eqFields(a, b, strictZero);
};

/** `==`: structural equality with SameValueZero on numbers. */
export const equals = (a: unknown, b: unknown): boolean => eqValues(a, b, false);

/**
 * Structural SameValue equivalence: distinguishes `+0` and `-0`, treats `NaN`
 * as equal to `NaN`, preserves identity for mutable cells, functions, and
 * foreign class instances, and compares plain records, tuples, lists, Option,
 * Result, and ADTs structurally without observing data-value identity or
 * GADT held dictionary keys.
 */
export const sameValue = (a: unknown, b: unknown): boolean => eqValues(a, b, true);

const rank = (n: number): number => (Number.isNaN(n) ? 1 : 0);

/**
 * The total order of `Ord`: on numbers −Infinity < finite < +Infinity < NaN,
 * signed zeros and all NaNs equal; strings by UTF-16 code units.
 */
export const compare = <A extends number | string | bigint | boolean>(a: A, b: A): Ordering => {
  if (typeof a === "number" && typeof b === "number" && (Number.isNaN(a) || Number.isNaN(b))) {
    const d = rank(a) - rank(b);
    return d < 0 ? LT : d > 0 ? GT : EQ;
  }
  return a < b ? LT : a > b ? GT : EQ;
};

const hashStringFrom = (seed: number, s: string): number => {
  let h = seed;
  for (let i = 0; i < s.length; i++) h = (Math.imul(h, 33) ^ s.charCodeAt(i)) | 0;
  return h;
};

const hashString = (s: string): number => hashStringFrom(5381, s);

const STRING_HASH_SEED = /*#__PURE__*/ hashString("string:");

const hashDigits = (u: number, h: number): number =>
  (Math.imul(u >= 10 ? hashDigits((u / 10) | 0, h) : h, 33) ^ (48 + (u % 10))) | 0;

const hashInt32 = (n: number): number =>
  n === -2147483648 ? 263904749 : n < 0 ? hashDigits(-n, 177544) : hashDigits(n, 5381);

/** Stable reference-identity hashes for non-plain class instances (mutable cells, foreign handles). */
const identityHashes = /*#__PURE__*/ new WeakMap<object, number>();
let nextIdentityHash = 1;

const identityHash = (value: object): number => {
  let code = identityHashes.get(value);
  if (code === undefined) {
    code = Math.imul(nextIdentityHash++, 2654435761) | 0;
    identityHashes.set(value, code);
  }
  return code;
};

const hashFields = (a: Readonly<Record<PropertyKey, unknown>>, skipHeld = false): number =>
  (skipHeld ? ownKeys(a) : keys(a))
    .toSorted()
    .reduce((h, k) => combine(combine(h, hashString(k)), hash(a[k])), 13);

/** A hash consistent with `equals`. */
export const hash = (a: unknown): number => {
  if (typeof a === "number") return (a | 0) === a ? hashInt32(a | 0) : hashString(String(a));
  if (typeof a === "string") return hashStringFrom(STRING_HASH_SEED, a);
  if (!isObject(a)) {
    return hashString(`${typeof a}:${typeof a === "function" ? Function.prototype.toString.call(a) : String(a)}`);
  }
  const custom = a[runtimeHash];
  if (typeof custom === "function") {
    const value: unknown = custom.call(a);
    if (typeof value === "number") return value;
  }
  const key = builtinField(a);
  if (key !== undefined) {
    if (key === "" || key === "value") {
      if (!has(a, "_tag")) return hash(key ? some(a[key]) : none);
    } else {
      return combine(
        combine(13, hashString(key === "success" ? "Success" : "Failure")),
        hash(a[key]),
      );
    }
  }
  const hostHash = a["~effect/Hash"];
  if (typeof hostHash === "function") {
    const value: unknown = hostHash.call(a);
    if (typeof value === "number") return value;
  }
  if (Array.isArray(a)) return listHash(hash, a);
  const proto: unknown = Object.getPrototypeOf(a);
  if (proto !== Object.prototype && proto !== null) return identityHash(a);
  return hashFields(a);
};

const isGadtLike = (value: unknown): value is Readonly<Record<PropertyKey, unknown>> =>
  isObject(value) && gadtMarker in value;

const GADT_PROTO: Record<PropertyKey, unknown> = /*#__PURE__*/ Object.freeze({
  [gadtMarker]: true,
  [runtimeEquals](this: Readonly<Record<PropertyKey, unknown>>, that: unknown, strictZero = false): boolean {
    return isGadtLike(that) && eqFields(this, that, strictZero, true);
  },
  [runtimeHash](this: Readonly<Record<PropertyKey, unknown>>): number {
    return hashFields(this, true);
  },
  ["~effect/Equal"](this: Readonly<Record<PropertyKey, unknown>>, that: unknown): boolean {
    return isGadtLike(that) && eqFields(this, that, false, true);
  },
  ["~effect/Hash"](this: Readonly<Record<PropertyKey, unknown>>): number {
    return hashFields(this, true);
  },
});

/** Marks a GADT value holding `$0`, `$1`, … dictionaries so host/Effect `Equal`/`Hash` skip them. */
export const gadt = <A extends object>(value: A): A => {
  Object.setPrototypeOf(value, GADT_PROTO);
  return value;
};

/** `Show` of a primitive. */
export const show = (a: unknown): string => {
  if (typeof a === "number") return a !== 0 ? String(a) : 1 / a < 0 ? "-0" : "0";
  if (typeof a === "string") return JSON.stringify(a);
  if (typeof a === "bigint") return `${a}n`;
  if (isObject(a)) {
    const t = a["_tag"];
    return typeof t === "string" ? constructorName(t) : Object.prototype.toString.call(a);
  }
  return String(a);
};

export const listEquals = <A>(eq: (a: A, b: A) => boolean, xs: ReadonlyArray<A>, ys: ReadonlyArray<A>): boolean =>
  xs.length === ys.length && xs.every((x, i) => eq(x, item(ys, i)));

export const listCompare = <A>(
  cmp: (a: A, b: A) => Ordering,
  xs: ReadonlyArray<A>,
  ys: ReadonlyArray<A>,
): Ordering => {
  const n = Math.min(xs.length, ys.length);
  for (let i = 0; i < n; i++) {
    const o = cmp(item(xs, i), item(ys, i));
    if (o._tag !== EQ._tag) return o;
  }
  return compare(xs.length, ys.length);
};

const combine = (h: number, x: number): number => (Math.imul(h, 31) + x) | 0;

const listHashSeed = 7;

export const listHash = <A>(h: (a: A) => number, xs: ReadonlyArray<A>): number =>
  xs.reduce((acc, x) => combine(acc, h(x)), listHashSeed);

export const iterableHash = <A>(h: (a: A) => number, xs: Iterable<A>): number => {
  let result = listHashSeed;
  for (const x of xs) result = combine(result, h(x));
  return result;
};

export const listShow = <A>(s: (a: A) => string, xs: ReadonlyArray<A>): string => `[${xs.map((x) => s(x)).join(", ")}]`;
