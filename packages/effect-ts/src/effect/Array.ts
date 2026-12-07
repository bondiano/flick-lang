// Effect's `Array` for the bindings of the standard library, and the
// adapters where a Flick value differs from what Effect takes.
import { Array as Arr, type Option, type Result } from "effect";

import type { Ordering } from "../data.ts";
import { flickOrder } from "../stdlib/list.ts";

export * from "effect/Array";

type List<A> = ReadonlyArray<A>;
type NonEmpty<A> = Arr.NonEmptyReadonlyArray<A>;
type Eqv<A> = (a: A, b: A) => boolean;

export const flickFindLast = <A>(p: (a: A) => boolean, self: List<A>): Option.Option<A> => Arr.findLast(self, p);
export const flickFindLastIndex = <A>(p: (a: A) => boolean, self: List<A>): Option.Option<number> =>
  Arr.findLastIndex(self, p);
export const flickFindFirstWithIndex = <A>(p: (a: A) => boolean, self: List<A>): Option.Option<[A, number]> =>
  Arr.findFirstWithIndex(self, p);
export const flickCountBy = <A>(p: (a: A) => boolean, self: List<A>): number => Arr.countBy(self, p);
export const flickContainsWith = <A>(eq: Eqv<A>, a: A, self: List<A>): boolean => Arr.containsWith(eq)(self, a);
export const flickDedupeWith = <A>(eq: Eqv<A>, self: List<A>): Array<A> => Arr.dedupeWith(self, eq);
export const flickDedupeAdjacentWith = <A>(eq: Eqv<A>, self: List<A>): Array<A> => Arr.dedupeAdjacentWith(self, eq);
export const flickDifferenceWith = <A>(eq: Eqv<A>, that: List<A>, self: List<A>): Array<A> =>
  Arr.differenceWith(eq)(self, that);
export const flickIntersectionWith = <A>(eq: Eqv<A>, that: List<A>, self: List<A>): Array<A> =>
  Arr.intersectionWith(eq)(self, that);
export const flickUnionWith = <A>(that: List<A>, eq: Eqv<A>, self: List<A>): Array<A> => Arr.unionWith(self, that, eq);
export const flickGroupBy = <A>(f: (a: A) => string, self: List<A>): Record<string, Arr.NonEmptyArray<A>> =>
  Arr.groupBy(self, f);
export const flickJoin = (separator: string, self: List<string>): string => Arr.join(self, separator);
export const flickTakeRight = <A>(n: number, self: List<A>): Array<A> => Arr.takeRight(self, n);
export const flickDropRight = <A>(n: number, self: List<A>): Array<A> => Arr.dropRight(self, n);
export const flickTakeWhile = <A>(p: (a: A) => boolean, self: List<A>): Array<A> => Arr.takeWhile(self, p);
export const flickDropWhile = <A>(p: (a: A) => boolean, self: List<A>): Array<A> => Arr.dropWhile(self, p);
export const flickTakeWhileFilter = <A, B, E>(f: (a: A) => Result.Result<B, E>, self: List<A>): Array<B> =>
  Arr.takeWhileFilter(self, f);
export const flickDropWhileFilter = <A, B, E>(f: (a: A) => Result.Result<B, E>, self: List<A>): Array<A> =>
  Arr.dropWhileFilter(self, f);
export const flickSpan = <A>(p: (a: A) => boolean, self: List<A>): [Array<A>, Array<A>] => Arr.span(self, p);
export const flickSplitAt = <A>(n: number, self: List<A>): [Array<A>, Array<A>] => Arr.splitAt(self, n);
export const flickSplit = <A>(n: number, self: List<A>): Array<Array<A>> => Arr.split(self, n);
export const flickSplitWhere = <A>(p: (a: A) => boolean, self: List<A>): [Array<A>, Array<A>] => Arr.splitWhere(self, p);
export const flickChunksOf = <A>(n: number, self: List<A>): Array<Arr.NonEmptyArray<A>> => Arr.chunksOf(self, n);
export const flickWindow = <A>(n: number, self: List<A>): Array<Array<A>> => Arr.window(self, n);
export const flickChop = <A, B>(f: (self: NonEmpty<A>) => readonly [B, List<A>], self: List<A>): Array<B> =>
  Arr.chop(self, f);
export const flickPad = <A>(n: number, fill: A, self: Array<A>): Array<A> => Arr.pad(self, n, fill);
export const flickRotate = <A>(n: number, self: List<A>): Array<A> => Arr.rotate(self, n);
export const flickInsertAt = <A>(i: number, b: A, self: List<A>): Option.Option<Arr.NonEmptyArray<A>> =>
  Arr.insertAt(self, i, b);
export const flickRemove = <A>(i: number, self: List<A>): Array<A> => Arr.remove(self, i);
export const flickModify = <A>(i: number, f: (a: A) => A, self: List<A>): Option.Option<Array<A>> =>
  Arr.modify(self, i, f);
export const flickReplace = <A>(i: number, b: A, self: List<A>): Option.Option<Array<A>> => Arr.replace(self, i, b);
export const flickIntersperse = <A>(middle: A, self: List<A>): Array<A> => Arr.intersperse(self, middle);
export const flickAppendAll = <A>(that: List<A>, self: List<A>): Array<A> => Arr.appendAll(self, that);
export const flickCartesianWith = <A, B, C>(that: List<B>, f: (a: A, b: B) => C, self: List<A>): Array<C> =>
  Arr.cartesianWith(self, that, f);
export const flickCartesian = <A, B>(that: List<B>, self: List<A>): Array<[A, B]> => Arr.cartesian(self, that);
export const flickZipWith = <A, B, C>(that: List<B>, f: (a: A, b: B) => C, self: List<A>): Array<C> =>
  Arr.zipWith(self, that, f);
export const flickMapAccum = <S, A, B>(s: S, f: (s: S, a: A) => readonly [S, B], self: List<A>): [S, Array<B>] =>
  Arr.mapAccum(self, s, f);
export const flickScan = <A, B>(b: B, f: (b: B, a: A) => B, self: List<A>): Arr.NonEmptyArray<B> =>
  Arr.scan(self, b, f);
export const flickScanRight = <A, B>(b: B, f: (b: B, a: A) => B, self: List<A>): Arr.NonEmptyArray<B> =>
  Arr.scanRight(self, b, f);
export const flickExtend = <A, B>(f: (suffix: List<A>) => B, self: List<A>): Array<B> => Arr.extend(self, f);
export const flickPartition = <A, B, E>(f: (a: A) => Result.Result<B, E>, self: List<A>): [Array<B>, Array<E>] =>
  Arr.partition(self, f);
export const flickLiftOption = <A, B>(f: (a: A) => Option.Option<B>, a: A): Array<B> => Arr.liftOption(f)(a);
export const flickLiftPredicate = <A>(p: (a: A) => boolean, a: A): Array<A> => Arr.liftPredicate(p)(a);
export const flickLiftResult = <A, B, E>(f: (a: A) => Result.Result<B, E>, a: A): Array<B> => Arr.liftResult(f)(a);
export const flickMatch = <A, B>(
  options: { readonly onEmpty: (u: undefined) => B; readonly onNonEmpty: (self: NonEmpty<A>) => B },
  self: List<A>,
): B => Arr.match(self, { onEmpty: () => options.onEmpty(undefined), onNonEmpty: options.onNonEmpty });

export const flickAppend = <A>(value: A, self: List<A>): Arr.NonEmptyArray<A> => Arr.append(self, value);
export const flickReplicate = <A>(n: number, value: A): Arr.NonEmptyArray<A> => Arr.replicate(value, n);
export const flickModifyHeadNonEmpty = <A>(f: (value: A) => A, self: NonEmpty<A>): Arr.NonEmptyArray<A> =>
  Arr.modifyHeadNonEmpty(self, f);
export const flickSetHeadNonEmpty = <A>(value: A, self: NonEmpty<A>): Arr.NonEmptyArray<A> =>
  Arr.setHeadNonEmpty(self, value);
export const flickModifyLastNonEmpty = <A>(f: (value: A) => A, self: NonEmpty<A>): Arr.NonEmptyArray<A> =>
  Arr.modifyLastNonEmpty(self, f);
export const flickSetLastNonEmpty = <A>(value: A, self: NonEmpty<A>): Arr.NonEmptyArray<A> =>
  Arr.setLastNonEmpty(self, value);
export const flickSplitAtNonEmpty = <A>(n: number, self: NonEmpty<A>): [Arr.NonEmptyArray<A>, Array<A>] =>
  Arr.splitAtNonEmpty(self, n);
export const flickGroupWith = <A>(same: Eqv<A>, self: NonEmpty<A>): Arr.NonEmptyArray<Arr.NonEmptyArray<A>> =>
  Arr.groupWith(self, same);

/** `NonEmpty.max_by`: the greatest element by a Flick comparison. */
export const flickArrayMax = <A>(cmp: (a: A, b: A) => Ordering, self: NonEmpty<A>): A => Arr.max(self, flickOrder(cmp));
export const flickMax =
  <A>(cmp: (a: A, b: A) => Ordering) =>
  (self: NonEmpty<A>): A =>
    flickArrayMax(cmp, self);

/** `NonEmpty.min_by`: the least element by a Flick comparison. */
export const flickArrayMin = <A>(cmp: (a: A, b: A) => Ordering, self: NonEmpty<A>): A => Arr.min(self, flickOrder(cmp));
export const flickMin =
  <A>(cmp: (a: A, b: A) => Ordering) =>
  (self: NonEmpty<A>): A =>
    flickArrayMin(cmp, self);

/** `List.match_left`: `onNonEmpty` is a curried Flick function of the head and the tail. */
export const flickArrayMatchLeft = <A, B>(
  options: { readonly onEmpty: (u: undefined) => B; readonly onNonEmpty: (head: A) => (tail: Array<A>) => B },
  self: List<A>,
): B =>
  Arr.matchLeft(self, {
    onEmpty: () => options.onEmpty(undefined),
    onNonEmpty: (head, tail) => options.onNonEmpty(head)(tail),
  });
export const flickMatchLeft =
  <A, B>(options: { readonly onEmpty: (u: undefined) => B; readonly onNonEmpty: (head: A) => (tail: Array<A>) => B }) =>
  (self: List<A>): B =>
    flickArrayMatchLeft(options, self);

/** `List.match_right`: `onNonEmpty` is a curried Flick function of the init and the last. */
export const flickArrayMatchRight = <A, B>(
  options: { readonly onEmpty: (u: undefined) => B; readonly onNonEmpty: (init: Array<A>) => (last: A) => B },
  self: List<A>,
): B =>
  Arr.matchRight(self, {
    onEmpty: () => options.onEmpty(undefined),
    onNonEmpty: (init, last) => options.onNonEmpty(init)(last),
  });
export const flickMatchRight =
  <A, B>(options: { readonly onEmpty: (u: undefined) => B; readonly onNonEmpty: (init: Array<A>) => (last: A) => B }) =>
  (self: List<A>): B =>
    flickArrayMatchRight(options, self);
