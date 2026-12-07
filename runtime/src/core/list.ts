// Lists, non-empty lists and mutable JS arrays, without Effect. A callback
// comes adapted to its JS arity, `f(a, b)`.
import { EQ, LT, type Option, type Ordering, type Result, err, none, ok, some } from "./data.ts";
import { alloc, item } from "../internal.ts";

type List<A> = ReadonlyArray<A>;

export const identity = <A>(x: A): A => x;

export const listMap = <A, B>(f: (a: A) => B, xs: List<A>): Array<B> => {
  const n = xs.length;
  const out = alloc<B>(n);
  for (let i = 0; i < n; i++) out[i] = f(item(xs, i));
  return out;
};
export const listMapIndexed = <A, B>(f: (i: number, a: A) => B, xs: List<A>): Array<B> => {
  const n = xs.length;
  const out = alloc<B>(n);
  for (let i = 0; i < n; i++) out[i] = f(i, item(xs, i));
  return out;
};
export const listFold = <A, B>(f: (acc: B, a: A) => B, init: B, xs: List<A>): B => {
  let acc = init;
  for (let i = 0, n = xs.length; i < n; i++) acc = f(acc, item(xs, i));
  return acc;
};

export const listFoldRight = <A, B>(f: (a: A, acc: B) => B, init: B, xs: List<A>): B => {
  let acc = init;
  for (let i = xs.length - 1; i >= 0; i--) acc = f(item(xs, i), acc);
  return acc;
};

export const listFilter = <A>(p: (a: A) => boolean, xs: List<A>): Array<A> => {
  const out: Array<A> = [];
  for (let i = 0, n = xs.length; i < n; i++) {
    const x = item(xs, i);
    if (p(x)) out.push(x);
  }
  return out;
};

export const listFilterMap = <A, B>(f: (a: A) => Option<B>, xs: List<A>): Array<B> => {
  const out: Array<B> = [];
  for (let i = 0, n = xs.length; i < n; i++) {
    const o = f(item(xs, i));
    if (o._tag === "Some") out.push(o.value);
  }
  return out;
};

export const listFlatMap = <A, B>(f: (a: A) => List<B>, xs: List<A>): Array<B> => {
  const out: Array<B> = [];
  for (let i = 0, n = xs.length; i < n; i++) {
    const ys = f(item(xs, i));
    for (let j = 0, m = ys.length; j < m; j++) out.push(item(ys, j));
  }
  return out;
};

/** `Applicative.map2` of lists: every pair, the first list outermost. */
export const listMap2 = <A, B, C>(f: (a: A, b: B) => C, xs: List<A>, ys: List<B>): Array<C> => {
  const n = xs.length;
  const m = ys.length;
  const out = alloc<C>(n * m);
  let k = 0;
  for (let i = 0; i < n; i++) {
    const x = item(xs, i);
    for (let j = 0; j < m; j++) out[k++] = f(x, item(ys, j));
  }
  return out;
};

export const optionMap2 = <A, B, C>(f: (a: A, b: B) => C, x: Option<A>, y: Option<B>): Option<C> =>
  x._tag === "Some" && y._tag === "Some" ? some(f(x.value, y.value)) : none;

export const optionAll = <A>(xs: List<Option<A>>): Option<Array<A>> => {
  const n = xs.length;
  // Probe leading elements before allocating so an early `None` returns in O(1) without heap churn.
  const probe = n < 8 ? n : 8;
  for (let i = 0; i < probe; i++) {
    if (item(xs, i)._tag === "None") return none;
  }
  const out = alloc<A>(n);
  for (let i = 0; i < n; i++) {
    const v = item(xs, i);
    if (v._tag === "None") return none;
    out[i] = v.value;
  }
  return some(out);
};

export const resultMap2 = <A, B, C, E>(f: (a: A, b: B) => C, x: Result<A, E>, y: Result<B, E>): Result<C, E> =>
  x._tag === "Failure" ? x : y._tag === "Failure" ? y : ok(f(x.success, y.success));

/** `map2` of a `Validation`: the errors of both, combined, or `f` of both values. */
export const validationMap2 = <A, B, C, E>(
  combine: (a: E, b: E) => E,
  f: (a: A, b: B) => C,
  x: Result<A, E>,
  y: Result<B, E>,
): Result<C, E> => {
  if (x._tag === "Failure") return y._tag === "Failure" ? err(combine(x.failure, y.failure)) : x;
  return y._tag === "Failure" ? y : ok(f(x.success, y.success));
};

export const listFind = <A>(p: (a: A) => boolean, xs: List<A>): Option<A> => {
  for (let i = 0, n = xs.length; i < n; i++) {
    const x = item(xs, i);
    if (p(x)) return some(x);
  }
  return none;
};

export const listFindIndex = <A>(p: (a: A) => boolean, xs: List<A>): Option<number> => {
  for (let i = 0, n = xs.length; i < n; i++) {
    if (p(item(xs, i))) return some(i);
  }
  return none;
};

export const listAny = <A>(p: (a: A) => boolean, xs: List<A>): boolean => {
  for (let i = 0, n = xs.length; i < n; i++) {
    if (p(item(xs, i))) return true;
  }
  return false;
};
export const listAll = <A>(p: (a: A) => boolean, xs: List<A>): boolean => {
  for (let i = 0, n = xs.length; i < n; i++) {
    if (!p(item(xs, i))) return false;
  }
  return true;
};

export const listPartition = <A>(p: (a: A) => boolean, xs: List<A>): [Array<A>, Array<A>] => {
  const yes: Array<A> = [];
  const no: Array<A> = [];
  for (let i = 0, n = xs.length; i < n; i++) {
    const x = item(xs, i);
    (p(x) ? yes : no).push(x);
  }
  return [yes, no];
};

const order = (o: Ordering): -1 | 0 | 1 => (o._tag === LT._tag ? -1 : o._tag === EQ._tag ? 0 : 1);

/** An Effect `Order` from a Flick comparison, for the bindings of `effect/*`. */
export const flickOrder =
  <A>(cmp: (a: A, b: A) => Ordering) =>
  (a: A, b: A): -1 | 0 | 1 =>
    order(cmp(a, b));

/** A stable sort: `Array.prototype.sort` is stable, on a copy. */
export const listSortBy = <A>(cmp: (a: A, b: A) => Ordering, xs: List<A>): Array<A> =>
  xs.toSorted((a, b) => order(cmp(a, b)));

const cmpInt = (a: number, b: number): number => a - b;
const cmpFloat = (a: number, b: number): number =>
  a < b ? -1 : a > b ? 1 : a === b ? 0 : Number.isNaN(a) ? (Number.isNaN(b) ? 0 : 1) : -1;
const cmpOrd = <A extends string | bigint | boolean>(a: A, b: A): number => (a < b ? -1 : a > b ? 1 : 0);

/** Stable numeric-comparator sorts for primitive `Ord` instances (#1071). */
export const listSortInt = (xs: List<number>): Array<number> => {
  const n = xs.length;
  if (n <= 32) return xs.toSorted(cmpInt);
  const tmp = new Int32Array(n);
  for (let i = 0; i < n; i++) tmp[i] = item(xs, i);
  tmp.sort();
  const out = alloc<number>(n);
  for (let i = 0; i < n; i++) out[i] = tmp[i] ?? 0;
  return out;
};
export const listSortFloat = (xs: List<number>): Array<number> => xs.toSorted(cmpFloat);
export const listSortOrd = <A extends string | bigint | boolean>(xs: List<A>): Array<A> => xs.toSorted(cmpOrd);
export const listSortByNum = <A>(cmp: (a: A, b: A) => number, xs: List<A>): Array<A> => xs.toSorted(cmp);

export const listLength = <A>(xs: List<A>): number => xs.length;

const index = (i: number, n: number): boolean => Number.isInteger(i) && i >= 0 && i < n;

export const listGet = <A>(i: number, xs: List<A>): Option<A> => (index(i, xs.length) ? some(item(xs, i)) : none);

export const listSet = <A>(i: number, x: A, xs: List<A>): List<A> => (index(i, xs.length) ? xs.with(i, x) : xs);

export const listSingleton = <A>(x: A): Array<A> => [x];

const count = (n: number): number => Math.max(0, Math.trunc(n)) || 0;

export const listRepeat = <A>(n: number, x: A): Array<A> => {
  const k = count(n);
  const out = alloc<A>(k);
  for (let i = 0; i < k; i++) out[i] = x;
  return out;
};

export const listRange = (from: number, until: number): Array<number> => {
  if (!(from < until)) return [];
  const diff = until - from;
  if (Number.isSafeInteger(from) && Number.isSafeInteger(until) && diff <= 0x1000000) {
    const out = alloc<number>(diff);
    for (let i = 0; i < diff; i++) out[i] = from + i;
    return out;
  }
  const out: Array<number> = [];
  for (let x = from; x < until; x++) {
    out.push(x);
    // past 2^53 the step may not change `x`
    if (x + 1 === x) break;
  }
  return out;
};

export const listMapRange = <B>(f: (x: number) => B, from: number, until: number): Array<B> => {
  if (!(from < until)) return [];
  const diff = until - from;
  if (Number.isSafeInteger(from) && Number.isSafeInteger(until) && diff <= 0x1000000) {
    const out = alloc<B>(diff);
    for (let i = 0; i < diff; i++) out[i] = f(from + i);
    return out;
  }
  const out: Array<B> = [];
  for (let x = from; x < until; x++) {
    out.push(f(x));
    if (x + 1 === x) break;
  }
  return out;
};

export const listFoldRange = <B>(f: (acc: B, x: number) => B, init: B, from: number, until: number): B => {
  let acc = init;
  if (!(from < until)) return acc;
  if (Number.isSafeInteger(from) && Number.isSafeInteger(until)) {
    for (let x = from; x < until; x++) acc = f(acc, x);
    return acc;
  }
  for (let x = from; x < until; x++) {
    acc = f(acc, x);
    if (x + 1 === x) break;
  }
  return acc;
};

export const listInitialize = <A>(n: number, f: (i: number) => A): Array<A> => {
  const k = count(n);
  const out = alloc<A>(k);
  for (let i = 0; i < k; i++) out[i] = f(i);
  return out;
};

export const listReverse = <A>(xs: List<A>): Array<A> => xs.toReversed();
export const listConcat = <A>(xss: List<List<A>>): Array<A> => {
  let total = 0;
  for (let i = 0, n = xss.length; i < n; i++) total += item(xss, i).length;
  const out = alloc<A>(total);
  let k = 0;
  for (let i = 0, n = xss.length; i < n; i++) {
    const xs = item(xss, i);
    for (let j = 0, m = xs.length; j < m; j++) out[k++] = item(xs, j);
  }
  return out;
};
export const listTake = <A>(n: number, xs: List<A>): Array<A> => xs.slice(0, Math.max(0, n));
export const listDrop = <A>(n: number, xs: List<A>): Array<A> => xs.slice(Math.max(0, n));
export const listSlice = <A>(start: number, end: number, xs: List<A>): Array<A> => xs.slice(start, end);

export const listZip = <A, B>(xs: List<A>, ys: List<B>): Array<[A, B]> => {
  const n = Math.min(xs.length, ys.length);
  const out = alloc<[A, B]>(n);
  for (let i = 0; i < n; i++) out[i] = [item(xs, i), item(ys, i)];
  return out;
};

export const listUnzip = <A, B>(pairs: List<readonly [A, B]>): [Array<A>, Array<B>] => {
  const n = pairs.length;
  const left = alloc<A>(n);
  const right = alloc<B>(n);
  for (let i = 0; i < n; i++) {
    const p = item(pairs, i);
    left[i] = p[0];
    right[i] = p[1];
  }
  return [left, right];
};

export const nonEmptyFromList = <A>(xs: List<A>): Option<List<A>> => (xs.length > 0 ? some(xs) : none);
export const nonEmptyCons = <A>(x: A, xs: List<A>): Array<A> => [x, ...xs];
export const nonEmptyHead = <A>(xs: readonly [A, ...Array<A>]): A => xs[0];

export const jsArrayMake = <A>(): Array<A> => [];
export const jsArrayFromList = <A>(xs: List<A>): Array<A> => [...xs];
export const jsArrayPush = <A>(array: Array<A>, x: A): void => {
  array.push(x);
};
export const jsArraySet = <A>(i: number, x: A, array: Array<A>): void => {
  if (index(i, array.length + 1)) array[i] = x;
};
