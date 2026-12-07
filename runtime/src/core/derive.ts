// Compiler-owned type-class dictionary synthesis for records, tuples, and ADTs.
import { item } from "../internal.ts";
import { type Data, EQ, GT, LT, type Ordering } from "./values.ts";

const has = Object.hasOwn;
const keys = Object.keys;
const at = item;

const combine = (h: number, x: number): number => (Math.imul(h, 31) + x) | 0;

/** Wraps a shown argument of a constructor in parentheses when it has spaces. */
const atom = (text: string): string => (/^[[({"]/.test(text) || !text.includes(" ") ? text : `(${text})`);

/** A record or a tuple, as `structural` sees it. */
type Structure = Readonly<Record<string, unknown>> | ReadonlyArray<unknown>;

/** The dictionaries of the fields of a structure, of every class at once. */
export interface FieldDict {
  readonly eq: (a: unknown) => (b: unknown) => boolean;
  readonly compare: (a: unknown) => (b: unknown) => Ordering;
  readonly hash: (a: unknown) => number;
  readonly show: (a: unknown) => string;
  readonly parse: (text: string) => unknown;
  readonly $Eq: FieldDict;
}

export type Dict = Partial<Record<"eq" | "compare" | "hash" | "show" | "parse" | "$Eq", unknown>>;

const isTuple = (value: Structure): value is ReadonlyArray<unknown> => Array.isArray(value);

const sortedKeys = (obj: Readonly<Record<string, unknown>>): Array<string> => {
  const out = keys(obj);
  if (out.length > 1) out.sort();
  return out;
};

const hasAllLabels = (obj: Readonly<Record<string, unknown>>, labels: ReadonlyArray<string>): boolean => {
  for (let i = 0; i < labels.length; i++) {
    const k = labels[i];
    if (k === undefined || (obj[k] === undefined && !has(obj, k))) return false;
  }
  return true;
};

const hasField = (obj: Readonly<Record<string, unknown>>, k: string, v: unknown): boolean =>
  v !== undefined || has(obj, k);

const makeRecordEq = (
  ks: ReadonlyArray<string>,
  fns: ReadonlyArray<FieldDict["eq"]>,
  slow: (a: Readonly<Record<string, unknown>>, b: Readonly<Record<string, unknown>>) => boolean,
): ((a: Readonly<Record<string, unknown>>, b: Readonly<Record<string, unknown>>) => boolean) | undefined => {
  const n = ks.length;
  if (n === 1) {
    const k0 = at(ks, 0), f0 = at(fns, 0);
    return (a, b) => {
      const a0 = a[k0], b0 = b[k0];
      if (!hasField(a, k0, a0) || !hasField(b, k0, b0)) return slow(a, b);
      return f0(a0)(b0);
    };
  }
  if (n === 2) {
    const k0 = at(ks, 0), k1 = at(ks, 1), f0 = at(fns, 0), f1 = at(fns, 1);
    return (a, b) => {
      const a0 = a[k0], b0 = b[k0], a1 = a[k1], b1 = b[k1];
      if (!hasField(a, k0, a0) || !hasField(b, k0, b0) || !hasField(a, k1, a1) || !hasField(b, k1, b1)) return slow(a, b);
      return f0(a0)(b0) && f1(a1)(b1);
    };
  }
  if (n === 3) {
    const k0 = at(ks, 0), k1 = at(ks, 1), k2 = at(ks, 2);
    const f0 = at(fns, 0), f1 = at(fns, 1), f2 = at(fns, 2);
    return (a, b) => {
      const a0 = a[k0], b0 = b[k0], a1 = a[k1], b1 = b[k1], a2 = a[k2], b2 = b[k2];
      if (!hasField(a, k0, a0) || !hasField(b, k0, b0) || !hasField(a, k1, a1) || !hasField(b, k1, b1) || !hasField(a, k2, a2) || !hasField(b, k2, b2)) return slow(a, b);
      return f0(a0)(b0) && f1(a1)(b1) && f2(a2)(b2);
    };
  }
  if (n === 4) {
    const k0 = at(ks, 0), k1 = at(ks, 1), k2 = at(ks, 2), k3 = at(ks, 3);
    const f0 = at(fns, 0), f1 = at(fns, 1), f2 = at(fns, 2), f3 = at(fns, 3);
    return (a, b) => {
      const a0 = a[k0], b0 = b[k0], a1 = a[k1], b1 = b[k1], a2 = a[k2], b2 = b[k2], a3 = a[k3], b3 = b[k3];
      if (!hasField(a, k0, a0) || !hasField(b, k0, b0) || !hasField(a, k1, a1) || !hasField(b, k1, b1) || !hasField(a, k2, a2) || !hasField(b, k2, b2) || !hasField(a, k3, a3) || !hasField(b, k3, b3)) return slow(a, b);
      return f0(a0)(b0) && f1(a1)(b1) && f2(a2)(b2) && f3(a3)(b3);
    };
  }
  return undefined;
};

const makeRecordHash = (
  ks: ReadonlyArray<string>,
  fns: ReadonlyArray<FieldDict["hash"]>,
  slow: (a: Readonly<Record<string, unknown>>) => number,
): ((a: Readonly<Record<string, unknown>>) => number) | undefined => {
  const n = ks.length;
  if (n === 1) {
    const k0 = at(ks, 0), f0 = at(fns, 0);
    return (a) => {
      const a0 = a[k0];
      return hasField(a, k0, a0) ? combine(11, f0(a0)) : slow(a);
    };
  }
  if (n === 2) {
    const k0 = at(ks, 0), k1 = at(ks, 1), f0 = at(fns, 0), f1 = at(fns, 1);
    return (a) => {
      const a0 = a[k0], a1 = a[k1];
      return hasField(a, k0, a0) && hasField(a, k1, a1) ? combine(combine(11, f0(a0)), f1(a1)) : slow(a);
    };
  }
  if (n === 3) {
    const k0 = at(ks, 0), k1 = at(ks, 1), k2 = at(ks, 2);
    const f0 = at(fns, 0), f1 = at(fns, 1), f2 = at(fns, 2);
    return (a) => {
      const a0 = a[k0], a1 = a[k1], a2 = a[k2];
      return hasField(a, k0, a0) && hasField(a, k1, a1) && hasField(a, k2, a2)
        ? combine(combine(combine(11, f0(a0)), f1(a1)), f2(a2))
        : slow(a);
    };
  }
  if (n === 4) {
    const k0 = at(ks, 0), k1 = at(ks, 1), k2 = at(ks, 2), k3 = at(ks, 3);
    const f0 = at(fns, 0), f1 = at(fns, 1), f2 = at(fns, 2), f3 = at(fns, 3);
    return (a) => {
      const a0 = a[k0], a1 = a[k1], a2 = a[k2], a3 = a[k3];
      return hasField(a, k0, a0) && hasField(a, k1, a1) && hasField(a, k2, a2) && hasField(a, k3, a3)
        ? combine(combine(combine(combine(11, f0(a0)), f1(a1)), f2(a2)), f3(a3))
        : slow(a);
    };
  }
  return undefined;
};

/**
 * The compiler-owned instance of class `name` for a record or a tuple:
 * `dicts` are those of its fields, by label order or by position.
 */
export const structural = (name: string, dicts: ReadonlyArray<FieldDict>): Dict => {
  const len = dicts.length;
  let cached: ReadonlyArray<string> | undefined;
  const labelsFor = (obj: Readonly<Record<string, unknown>>): ReadonlyArray<string> => {
    if (cached !== undefined && hasAllLabels(obj, cached)) return cached;
    const ks = sortedKeys(obj);
    if (cached === undefined && ks.length === len) cached = ks;
    return ks;
  };
  const withEq = (body: Dict): Dict => ({
    ...body,
    get $Eq() {
      return structural("Eq", dicts.map((d) => d.$Eq));
    },
  });
  switch (name) {
    case "Eq": {
      const fns = dicts.map((d) => d.eq);
      let fastRec: ((a: Readonly<Record<string, unknown>>, b: Readonly<Record<string, unknown>>) => boolean) | undefined;
      const slowRec = (a: Readonly<Record<string, unknown>>, b: Readonly<Record<string, unknown>>): boolean => {
        const al = labelsFor(a);
        const bl = hasAllLabels(b, al) ? al : sortedKeys(b);
        for (let i = 0; i < al.length; i++) {
          if (!at(fns, i)(a[at(al, i)])(b[at(bl, i)])) return false;
        }
        return true;
      };
      return {
        eq: (a: Structure) => (b: Structure) => {
          if (isTuple(a)) {
            if (!isTuple(b)) return false;
            for (let i = 0; i < len; i++) if (!at(fns, i)(a[i])(b[i])) return false;
            return true;
          }
          if (isTuple(b)) return false;
          if (fastRec !== undefined) return fastRec(a, b);
          labelsFor(a);
          if (cached !== undefined && fastRec === undefined) fastRec = makeRecordEq(cached, fns, slowRec);
          if (fastRec !== undefined) return fastRec(a, b);
          return slowRec(a, b);
        },
      };
    }
    case "Ord": {
      const fns = dicts.map((d) => d.compare);
      return withEq({
        compare: (a: Structure) => (b: Structure) => {
          if (isTuple(a)) {
            if (!isTuple(b)) return EQ;
            for (let i = 0; i < len; i++) {
              const o = at(fns, i)(a[i])(b[i]);
              if (o._tag !== EQ._tag) return o;
            }
            return EQ;
          }
          if (isTuple(b)) return EQ;
          const al = labelsFor(a);
          const bl = hasAllLabels(b, al) ? al : sortedKeys(b);
          for (let i = 0; i < al.length; i++) {
            const o = at(fns, i)(a[at(al, i)])(b[at(bl, i)]);
            if (o._tag !== EQ._tag) return o;
          }
          return EQ;
        },
      });
    }
    case "Hash": {
      const fns = dicts.map((d) => d.hash);
      let fastRec: ((a: Readonly<Record<string, unknown>>) => number) | undefined;
      const slowRec = (a: Readonly<Record<string, unknown>>): number => {
        let h = 11;
        const labels = labelsFor(a);
        for (let i = 0; i < labels.length; i++) h = combine(h, at(fns, i)(a[at(labels, i)]));
        return h;
      };
      return withEq({
        hash: (a: Structure) => {
          if (isTuple(a)) {
            let h = 11;
            for (let i = 0; i < len; i++) h = combine(h, at(fns, i)(a[i]));
            return h;
          }
          if (fastRec !== undefined) return fastRec(a);
          labelsFor(a);
          if (cached !== undefined && fastRec === undefined) fastRec = makeRecordHash(cached, fns, slowRec);
          return fastRec !== undefined ? fastRec(a) : slowRec(a);
        },
      });
    }
    default:
      return {
        show: (a: Structure) => {
          if (isTuple(a)) return `(${dicts.map((d, i) => d.show(a[i])).join(", ")})`;
          const labels = labelsFor(a);
          return `{ ${labels.map((l, i) => `${l} = ${at(dicts, i).show(a[l])}`).join(", ")} }`;
        },
      };
  }
};

/**
 * A constructor of a derived type: its qualified id, its name and arity.
 * `rep`, when present: `"unboxed"`, the value is the one field; the JS type
 * that tells an `untagged` constructor's field apart; or `"literal"`, the
 * value is the enum's `literal` and has no fields.
 */
type ConstructorInfo = readonly [
  tag: string,
  name: string,
  arity: number,
  rep?: string,
  literal?: string | number,
];

const FIELD_KEYS: ReadonlyArray<`_${number}`> = /*#__PURE__*/ Object.freeze([
  "_0", "_1", "_2", "_3", "_4", "_5", "_6", "_7",
  "_8", "_9", "_10", "_11", "_12", "_13", "_14", "_15",
]);

const fieldKey = (k: number): `_${number}` => (k < FIELD_KEYS.length ? at(FIELD_KEYS, k) : `_${k}`);

/** The JS type a value of an `untagged` type is told apart by. */
const jsClass = (value: unknown): string => (Array.isArray(value) ? "array" : typeof value);

const isData = (value: unknown): value is Data => typeof value === "object" && value !== null && "_tag" in value;

/** Whether `value` is of constructor `c`. */
const isOf = (c: ConstructorInfo, value: unknown): boolean => {
  const rep = c[3];
  if (rep === undefined) return isData(value) && value._tag === c[0];
  if (rep === "literal") return value === c[4];
  return rep === "unboxed" || rep === jsClass(value);
};

/**
 * A derived instance of class `name`. `fields` gives the dictionaries of the
 * fields of all constructors in order, lazily (a recursive type needs its own
 * instance); `constructors` lists `[tag, name, arity]`, or is `null` for a
 * type without variants whose one field is its representation. `Cli.Value`,
 * which parses with an effect, is derived by the Effect runtime.
 */
export const derive = (
  name: string,
  fields: () => ReadonlyArray<FieldDict>,
  constructors: ReadonlyArray<ConstructorInfo> | null,
  supers: object | null,
): Dict => {
  let cache: ReadonlyArray<FieldDict> | undefined;
  const dicts = (): ReadonlyArray<FieldDict> => (cache ??= fields());
  const offsets: Array<number> = [];
  const byTag = new Map<string, number>();
  let allTagged = true;
  if (constructors !== null) {
    let off = 0;
    for (let i = 0; i < constructors.length; i++) {
      const c = at(constructors, i);
      offsets.push(off);
      off += c[2];
      if (c[3] === undefined) {
        byTag.set(c[0], i);
      } else {
        allTagged = false;
      }
    }
  }
  const indexOf = (all: ReadonlyArray<ConstructorInfo>, value: unknown): number => {
    if (isData(value)) {
      const idx = byTag.get(value._tag);
      if (idx !== undefined) return idx;
    }
    if (allTagged) return -1;
    for (let i = 0; i < all.length; i++) {
      if (isOf(at(all, i), value)) return i;
    }
    return -1;
  };
  const self: Dict = {};
  // the instance's superclass dictionaries are its prototype, as generated code reads them
  Object.setPrototypeOf(self, supers);
  switch (name) {
    case "Eq":
      self.eq = (a: unknown) => (b: unknown) => {
        const ds = dicts();
        if (constructors === null) return at(ds, 0).eq(a)(b);
        if (allTagged) {
          if (!isData(a) || !isData(b) || a._tag !== b._tag) return false;
          const i = byTag.get(a._tag);
          if (i === undefined) return false;
          const arity = at(constructors, i)[2];
          if (arity === 0) return true;
          const off = at(offsets, i);
          if (arity === 1) return at(ds, off).eq(a["_0"])(b["_0"]);
          if (arity === 2) return at(ds, off).eq(a["_0"])(b["_0"]) && at(ds, off + 1).eq(a["_1"])(b["_1"]);
          if (arity === 3) {
            return at(ds, off).eq(a["_0"])(b["_0"]) && at(ds, off + 1).eq(a["_1"])(b["_1"]) && at(ds, off + 2).eq(a["_2"])(b["_2"]);
          }
          for (let k = 0; k < arity; k++) {
            const fk = fieldKey(k);
            if (!at(ds, off + k).eq(a[fk])(b[fk])) return false;
          }
          return true;
        }
        const i = indexOf(constructors, a);
        if (i !== indexOf(constructors, b)) return false;
        const c = at(constructors, i);
        const rep = c[3];
        if (rep === "literal") return true;
        const off = at(offsets, i);
        if (rep !== undefined) return at(ds, off).eq(a)(b);
        if (!isData(a) || !isData(b)) return false;
        const arity = c[2];
        for (let k = 0; k < arity; k++) {
          const fk = fieldKey(k);
          if (!at(ds, off + k).eq(a[fk])(b[fk])) return false;
        }
        return true;
      };
      break;
    case "Ord":
      self.compare = (a: unknown) => (b: unknown) => {
        const ds = dicts();
        if (constructors === null) return at(ds, 0).compare(a)(b);
        const ia = indexOf(constructors, a);
        const ib = indexOf(constructors, b);
        if (ia !== ib) return ia < ib ? LT : GT;
        const c = at(constructors, ia);
        const rep = c[3];
        if (rep === "literal") return EQ;
        const off = at(offsets, ia);
        if (rep !== undefined) return at(ds, off).compare(a)(b);
        if (!isData(a) || !isData(b)) return EQ;
        const arity = c[2];
        for (let k = 0; k < arity; k++) {
          const fk = fieldKey(k);
          const o = at(ds, off + k).compare(a[fk])(b[fk]);
          if (o._tag !== EQ._tag) return o;
        }
        return EQ;
      };
      break;
    case "Hash":
      self.hash = (a: unknown) => {
        const ds = dicts();
        if (constructors === null) return at(ds, 0).hash(a);
        const i = indexOf(constructors, a);
        const c = at(constructors, i);
        const rep = c[3];
        if (rep === "literal") return i;
        const off = at(offsets, i);
        if (rep !== undefined) return combine(i, at(ds, off).hash(a));
        if (!isData(a)) return i;
        const arity = c[2];
        let h = i;
        for (let k = 0; k < arity; k++) {
          h = combine(h, at(ds, off + k).hash(a[fieldKey(k)]));
        }
        return h;
      };
      break;
    default:
      self.show = (a: unknown) => {
        const ds = dicts();
        if (constructors === null) return at(ds, 0).show(a);
        const i = indexOf(constructors, a);
        const c = at(constructors, i);
        const rep = c[3];
        if (rep === "literal") return c[1];
        const off = at(offsets, i);
        if (rep !== undefined) return `${c[1]} ${atom(at(ds, off).show(a))}`;
        const arity = c[2];
        if (arity === 0 || !isData(a)) return c[1];
        let out = c[1];
        for (let k = 0; k < arity; k++) {
          out += ` ${atom(at(ds, off + k).show(a[fieldKey(k)]))}`;
        }
        return out;
      };
  }
  return self;
};
