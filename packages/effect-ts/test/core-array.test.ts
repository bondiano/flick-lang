import * as CoreArray from "@flick-lang/runtime/core/Array";
import * as CoreIterable from "@flick-lang/runtime/core/Iterable";
import * as EffectArray from "../src/effect/Array.ts";
import * as EffectIterable from "../src/effect/Iterable.ts";
import { type Case, type Impl, counts, each, err, finite, indices, none, ok, registerParityTests, some } from "./core-parity.ts";

// oxlint-disable typescript/no-unsafe-call, typescript/no-unsafe-member-access, typescript/no-unsafe-return, typescript/no-unsafe-argument

const lists: ReadonlyArray<ReadonlyArray<number>> = [[], [1], [1, 2], [3, 1, 2, 3, 1], [1, 1, 2, 2, 2, 1], [5, 4, 3, 2, 1, 0]];
const odd = (x: number) => x % 2 === 1;
const small = (x: number) => x < 3;
const mod3 = (a: number, b: number) => a % 3 === b % 3;
const close = (a: number, b: number) => Math.abs(a - b) <= 1;
const half = (x: number) => (x % 2 === 0 ? ok(x / 2) : err(`odd ${x}`));
const over = (f: (xs: ReadonlyArray<number>) => unknown) => lists.map(f);
const listEach = (f: (m: Impl, xs: ReadonlyArray<number>) => unknown): Array<Case> => [(m) => over((xs) => f(m, xs))];
const results = [ok(1), err("a"), ok(2), err("b")];
const cases = { onEmpty: (u: undefined) => ["empty", u], onNonEmpty: (xs: unknown) => ["non-empty", xs] };

const arrayCases: Record<string, Array<Case>> = {
  flickFindLast: [(m) => over((xs) => m.flickFindLast(odd, xs)), (m) => over((xs) => m.flickFindLast(small, xs))],
  flickFindLastIndex: [
    (m) => over((xs) => m.flickFindLastIndex(odd, xs)),
    (m) => over((xs) => m.flickFindLastIndex(small, xs)),
  ],
  flickFindFirstWithIndex: [
    (m) => over((xs) => m.flickFindFirstWithIndex(odd, xs)),
    (m) => over((xs) => m.flickFindFirstWithIndex(small, xs)),
  ],
  flickCountBy: listEach((m, xs) => m.flickCountBy(odd, xs)),
  flickContainsWith: each([0, 1, 4, 9], (x) => (m) => over((xs) => m.flickContainsWith(mod3, x, xs))),
  flickDedupeWith: [(m) => over((xs) => m.flickDedupeWith(mod3, xs)), (m) => over((xs) => m.flickDedupeWith(close, xs))],
  flickDedupeAdjacentWith: [
    (m) => over((xs) => m.flickDedupeAdjacentWith(close, xs)),
    (m) => over((xs) => m.flickDedupeAdjacentWith(mod3, xs)),
  ],
  flickDifferenceWith: lists.map((ys) => (m) => over((xs) => m.flickDifferenceWith(close, ys, xs))),
  flickIntersectionWith: lists.map((ys) => (m) => over((xs) => m.flickIntersectionWith(close, ys, xs))),
  flickUnionWith: lists.map((ys) => (m) => over((xs) => m.flickUnionWith(ys, close, xs))),
  flickGroupBy: [
    (m) => over((xs) => m.flickGroupBy((x: number) => (odd(x) ? "odd" : "even"), xs)),
    (m) => over((xs) => m.flickGroupBy((x: number) => (x === 1 ? "__proto__" : String(x)), xs)),
  ],
  flickJoin: each(["", ", "], (sep) => (m) => [[], ["a"], ["a", "b", "c"]].map((xs) => m.flickJoin(sep, xs))),
  flickTakeRight: counts.map((n) => (m) => over((xs) => m.flickTakeRight(n, xs))),
  flickDropRight: counts.map((n) => (m) => over((xs) => m.flickDropRight(n, xs))),
  flickTakeWhile: [(m) => over((xs) => m.flickTakeWhile(odd, xs)), (m) => over((xs) => m.flickTakeWhile(small, xs))],
  flickDropWhile: [(m) => over((xs) => m.flickDropWhile(odd, xs)), (m) => over((xs) => m.flickDropWhile(small, xs))],
  flickTakeWhileFilter: [
    (m) => over((xs) => m.flickTakeWhileFilter(half, xs)),
    (m) => over((xs) => m.flickTakeWhileFilter((x: number) => ok(x), xs)),
  ],
  flickDropWhileFilter: [
    (m) => over((xs) => m.flickDropWhileFilter(half, xs)),
    (m) => over((xs) => m.flickDropWhileFilter((x: number) => ok(x), xs)),
  ],
  flickSpan: [(m) => over((xs) => m.flickSpan(odd, xs)), (m) => over((xs) => m.flickSpan(small, xs))],
  flickSplitAt: counts.map((n) => (m) => over((xs) => m.flickSplitAt(n, xs))),
  flickSplit: counts.map((n) => (m) => over((xs) => m.flickSplit(n, xs))),
  flickSplitWhere: [(m) => over((xs) => m.flickSplitWhere(odd, xs)), (m) => over((xs) => m.flickSplitWhere(small, xs))],
  flickChunksOf: counts.map((n) => (m) => over((xs) => m.flickChunksOf(n, xs))),
  flickWindow: counts.map((n) => (m) => over((xs) => m.flickWindow(n, xs))),
  flickChop: listEach((m, xs) => m.flickChop((ys: ReadonlyArray<number>) => [ys.length, ys.slice(2)], xs)),
  flickPad: finite.map((n) => (m) => over((xs) => m.flickPad(n, 9, xs))),
  flickRotate: [-7, -5, -2, -1, -0.4, 0, 1, 1.5, 2, 5, 6, 12, Number.NaN, Infinity].map(
    (n) => (m) => over((xs) => m.flickRotate(n, xs)),
  ),
  flickInsertAt: indices.concat([5, 6]).map((i) => (m) => over((xs) => m.flickInsertAt(i, 9, xs))),
  flickRemove: indices.concat([5, 6]).map((i) => (m) => over((xs) => m.flickRemove(i, xs))),
  flickModify: [-1, 0, 1, 1.9, 5, 6].map((i) => (m) => over((xs) => m.flickModify(i, (x: number) => x * 10, xs))),
  flickReplace: [-1, 0, 1, 1.9, 5, 6].map((i) => (m) => over((xs) => m.flickReplace(i, 9, xs))),
  flickIntersperse: listEach((m, xs) => m.flickIntersperse(0, xs)),
  flickAppendAll: lists.map((ys) => (m) => over((xs) => m.flickAppendAll(ys, xs))),
  flickCartesian: lists.map((ys) => (m) => over((xs) => m.flickCartesian(ys, xs))),
  flickCartesianWith: lists.map((ys) => (m) => over((xs) => m.flickCartesianWith(ys, (a: number, b: number) => a * 10 + b, xs))),
  flickZipWith: lists.map((ys) => (m) => over((xs) => m.flickZipWith(ys, (a: number, b: number) => [a, b], xs))),
  flickMapAccum: listEach((m, xs) => m.flickMapAccum(0, (s: number, a: number) => [s + a, s * a], xs)),
  flickScan: listEach((m, xs) => m.flickScan(0, (b: number, a: number) => b * 2 + a, xs)),
  flickScanRight: listEach((m, xs) => m.flickScanRight(0, (b: number, a: number) => b * 2 + a, xs)),
  flickExtend: listEach((m, xs) => m.flickExtend((ys: ReadonlyArray<number>) => ys.length, xs)),
  flickPartition: listEach((m, xs) => m.flickPartition(half, xs)),
  flickLiftOption: [(m) => [0, 1, 2].map((a) => m.flickLiftOption((x: number) => (x > 0 ? some(x) : none), a))],
  flickLiftPredicate: [(m) => [0, 1, 2].map((a) => m.flickLiftPredicate(odd, a))],
  flickLiftResult: [(m) => [0, 1, 2].map((a) => m.flickLiftResult(half, a))],
  flickMatch: listEach((m, xs) => m.flickMatch(cases, xs)),
  flickArrayMatchLeft: listEach((m, xs) =>
    m.flickArrayMatchLeft({ onEmpty: cases.onEmpty, onNonEmpty: (h: number) => (t: unknown) => [h, t] }, xs),
  ),
  flickArrayMatchRight: listEach((m, xs) =>
    m.flickArrayMatchRight({ onEmpty: cases.onEmpty, onNonEmpty: (i: unknown) => (l: number) => [i, l] }, xs),
  ),
  findLast: [(m) => over(m.findLast(odd)), (m) => over(m.findLast(small))],
  findLastIndex: [(m) => over(m.findLastIndex(odd)), (m) => over(m.findLastIndex(small))],
  findFirstWithIndex: [(m) => over(m.findFirstWithIndex(odd)), (m) => over(m.findFirstWithIndex(small))],
  countBy: [(m) => over(m.countBy(odd))],
  containsWith: each([0, 1, 4, 9], (x) => (m) => over(m.containsWith(mod3)(x))),
  dedupeWith: [(m) => over(m.dedupeWith(mod3)), (m) => over(m.dedupeWith(close))],
  dedupeAdjacentWith: [(m) => over(m.dedupeAdjacentWith(close)), (m) => over(m.dedupeAdjacentWith(mod3))],
  differenceWith: lists.map((ys) => (m) => over(m.differenceWith(close)(ys))),
  intersectionWith: lists.map((ys) => (m) => over(m.intersectionWith(close)(ys))),
  unionWith: lists.map((ys) => (m) => over(m.unionWith(ys, close))),
  groupBy: [
    (m) => over(m.groupBy((x: number) => (odd(x) ? "odd" : "even"))),
    (m) => over(m.groupBy((x: number) => (x === 1 ? "__proto__" : String(x)))),
  ],
  join: each(["", ", "], (sep) => (m) => [[], ["a"], ["a", "b", "c"]].map((xs) => m.join(sep)(xs))),
  takeRight: counts.map((n) => (m) => over(m.takeRight(n))),
  dropRight: counts.map((n) => (m) => over(m.dropRight(n))),
  takeWhile: [(m) => over(m.takeWhile(odd)), (m) => over(m.takeWhile(small))],
  dropWhile: [(m) => over(m.dropWhile(odd)), (m) => over(m.dropWhile(small))],
  takeWhileFilter: [(m) => over(m.takeWhileFilter(half)), (m) => over(m.takeWhileFilter((x: number) => ok(x)))],
  dropWhileFilter: [(m) => over(m.dropWhileFilter(half)), (m) => over(m.dropWhileFilter((x: number) => ok(x)))],
  span: [(m) => over(m.span(odd)), (m) => over(m.span(small))],
  splitAt: counts.map((n) => (m) => over(m.splitAt(n))),
  split: counts.map((n) => (m) => over(m.split(n))),
  splitWhere: [(m) => over(m.splitWhere(odd)), (m) => over(m.splitWhere(small))],
  chunksOf: counts.map((n) => (m) => over(m.chunksOf(n))),
  window: counts.map((n) => (m) => over(m.window(n))),
  chop: [(m) => over(m.chop((xs: ReadonlyArray<number>) => [xs.length, xs.slice(2)]))],
  tail: [(m) => over(m.tail)],
  init: [(m) => over(m.init)],
  pad: finite.map((n) => (m) => over(m.pad(n, 9))),
  rotate: [-7, -5, -2, -1, -0.4, 0, 1, 1.5, 2, 5, 6, 12, Number.NaN, Infinity].map((n) => (m) => over(m.rotate(n))),
  insertAt: indices.concat([5, 6]).map((i) => (m) => over(m.insertAt(i, 9))),
  remove: indices.concat([5, 6]).map((i) => (m) => over(m.remove(i))),
  modify: [-1, 0, 1, 1.9, 5, 6].map((i) => (m) => over(m.modify(i, (x: number) => x * 10))),
  replace: [-1, 0, 1, 1.9, 5, 6].map((i) => (m) => over(m.replace(i, 9))),
  intersperse: [(m) => over(m.intersperse(0))],
  appendAll: lists.map((ys) => (m) => over(m.appendAll(ys))),
  cartesian: lists.map((ys) => (m) => over(m.cartesian(ys))),
  cartesianWith: lists.map((ys) => (m) => over(m.cartesianWith(ys, (a: number, b: number) => a * 10 + b))),
  zipWith: lists.map((ys) => (m) => over(m.zipWith(ys, (a: number, b: number) => [a, b]))),
  mapAccum: [(m) => over(m.mapAccum(0, (s: number, a: number) => [s + a, s * a]))],
  scan: [(m) => over(m.scan(0, (b: number, a: number) => b * 2 + a))],
  scanRight: [(m) => over(m.scanRight(0, (b: number, a: number) => b * 2 + a))],
  extend: [(m) => over(m.extend((xs: ReadonlyArray<number>) => xs.length))],
  getSomes: [(m) => m.getSomes([]), (m) => m.getSomes([some(1), none, some(2), none])],
  getFailures: [(m) => m.getFailures([]), (m) => m.getFailures(results)],
  getSuccesses: [(m) => m.getSuccesses([]), (m) => m.getSuccesses(results)],
  separate: [(m) => m.separate([]), (m) => m.separate(results)],
  partition: [(m) => over(m.partition(half))],
  unfold: [
    (m) => m.unfold(1, (n: number) => (n > 100 ? none : some([n, n * 3]))),
    (m) => m.unfold(0, () => none),
  ],
  liftOption: [(m) => [0, 1, 2].map(m.liftOption((x: number) => (x > 0 ? some(x) : none)))],
  liftPredicate: [(m) => [0, 1, 2].map(m.liftPredicate(odd))],
  liftResult: [(m) => [0, 1, 2].map(m.liftResult(half))],
  match: listEach((m, xs) => m.match(cases)(xs)),
  flickMatchLeft: listEach((m, xs) =>
    m.flickMatchLeft({ onEmpty: cases.onEmpty, onNonEmpty: (h: number) => (t: unknown) => [h, t] })(xs),
  ),
  flickMatchRight: listEach((m, xs) =>
    m.flickMatchRight({ onEmpty: cases.onEmpty, onNonEmpty: (i: unknown) => (l: number) => [i, l] })(xs),
  ),
};

const iterableCases: Record<string, Array<Case>> = {
  flickFilterMapWhile: [(m) => over(m.flickFilterMapWhile(half)), (m) => over(m.flickFilterMapWhile(ok))],
  flickRepeat: finite.map((n) => (m) => over(m.flickRepeat(n))),
};

registerParityTests([
  {
    module: "Array",
    files: ["List/Search.fl", "List/Slice.fl", "List/Transform.fl"],
    core: CoreArray,
    effect: EffectArray,
    cases: arrayCases,
  },
  { module: "Iterable", files: ["List/Transform.fl"], core: CoreIterable, effect: EffectIterable, cases: iterableCases },
]);
