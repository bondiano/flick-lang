import assert from "node:assert/strict";
import { test } from "node:test";
import { EQ, LT, equals, hash } from "../src/core/data.ts";
import {
  durationAdd,
  durationCompare,
  durationFormat,
  durationInfinity,
  durationIsFinite,
  durationMillis,
  durationNanos,
  durationZero,
} from "../src/rt/duration.ts";
import {
  flickDivide,
  flickSubtract,
  flickTimes,
  isZero,
  toNanos,
} from "../src/rt/effect/Duration.ts";

test("millisecond and nanosecond durations have equal values and hashes", () => {
  const millis = durationMillis(5);
  const nanos = durationNanos(5_000_000n);
  assert.equal(millis._tag, "Success");
  assert.equal(nanos._tag, "Success");
  if (millis._tag !== "Success" || nanos._tag !== "Success") return;
  assert.equal(equals(millis.success, nanos.success), true);
  assert.equal(hash(millis.success), hash(nanos.success));
  assert.equal(durationFormat(nanos.success), "5ms");
});

test("nanosecond durations remain distinct beyond millisecond precision", () => {
  const first = durationNanos(1_000_000_000_000_000_000n);
  const second = durationNanos(1_000_000_000_000_000_001n);
  assert.equal(first._tag, "Success");
  assert.equal(second._tag, "Success");
  if (first._tag !== "Success" || second._tag !== "Success") return;
  assert.equal(equals(first.success, second.success), false);
  assert.notEqual(durationCompare(first.success, second.success)._tag, durationCompare(second.success, first.success)._tag);
});

test("a zero duration is written 0, as Effect's and the go runtime's format write it", () => {
  const zero = durationMillis(0);
  const nanos = durationNanos(0n);
  assert.equal(zero._tag, "Success");
  assert.equal(nanos._tag, "Success");
  if (zero._tag !== "Success" || nanos._tag !== "Success") return;
  assert.equal(durationFormat(zero.success), "0");
  assert.equal(durationFormat(nanos.success), "0");
});

test("a duration of nanoseconds too many for a number is finite, its days written as Effect writes them", () => {
  const huge = durationNanos(10n ** 400n + 38_296_453_340_842n);
  assert.equal(huge._tag, "Success");
  if (huge._tag !== "Success") return;
  // what Effect 4.1.2's `Duration.format` gives for the same nanoseconds
  assert.equal(durationFormat(huge.success), "Infinityd 4h 24m 56s 453ms 340842ns");
});

const unwrap = <T>(r: { readonly _tag: string; readonly success?: T }): T => {
  assert.equal(r._tag, "Success");
  if (r.success === undefined) throw new Error("expected Success");
  return r.success;
};

const unwrapSome = <T>(o: { readonly _tag: string; readonly value?: T }): T => {
  assert.equal(o._tag, "Some");
  if (o.value === undefined) throw new Error("expected Some");
  return o.value;
};

test("times, divide, add, and subtract preserve exact nanoseconds beyond 2^53", () => {
  const exact = 9_007_199_254_740_993n;
  const d = unwrap(durationNanos(exact));
  const one = unwrap(durationNanos(1n));

  assert.equal(unwrapSome(toNanos(unwrap(flickTimes(1)(d)))), exact);
  assert.equal(unwrapSome(toNanos(unwrap(flickDivide(1)(d)))), exact);
  assert.equal(unwrapSome(toNanos(unwrap(flickTimes(2)(d)))), exact * 2n);
  assert.equal(unwrapSome(toNanos(unwrap(flickDivide(2)(d)))), exact / 2n);
  // 9007199254740993 / 2 = 4503599627370496.5 -> ties away from zero = 4503599627370497n
  assert.equal(unwrapSome(toNanos(unwrap(flickTimes(0.5)(d)))), 4_503_599_627_370_497n);
  assert.equal(isZero(unwrap(flickTimes(0)(d))), true);
  assert.equal(unwrapSome(toNanos(durationAdd(d, durationZero))), exact);
  assert.equal(unwrapSome(toNanos(unwrap(flickSubtract(durationZero)(d)))), exact);
  assert.equal(unwrapSome(toNanos(unwrap(flickSubtract(one)(d)))), exact - 1n);

  // Integer division on nanos truncates toward zero, and fractional divisors fail
  const eleven = unwrap(durationNanos(11n));
  assert.equal(unwrapSome(toNanos(unwrap(flickDivide(3)(eleven)))), 3n);
  assert.equal(flickDivide(1.5)(eleven)._tag, "Failure");
  assert.equal(flickDivide(0)(eleven)._tag, "Failure");
  assert.equal(flickDivide(-2)(eleven)._tag, "Failure");
  assert.equal(flickDivide(Infinity)(eleven)._tag, "Failure");
  assert.equal(flickDivide(Number.NaN)(eleven)._tag, "Failure");
});

test("infinity and finite cross-products match Effect and Go without throwing", () => {
  const oneNano = unwrap(durationNanos(1n));
  const fiveMs = unwrap(durationMillis(5));
  const zeroNano = unwrap(durationNanos(0n));

  // Subtract with infinity
  const infMinusNano = unwrap(flickSubtract(oneNano)(durationInfinity));
  assert.equal(durationIsFinite(infMinusNano), false);
  assert.equal(durationCompare(infMinusNano, durationInfinity), EQ);

  const infMinusMs = unwrap(flickSubtract(fiveMs)(durationInfinity));
  assert.equal(durationIsFinite(infMinusMs), false);

  const infMinusInf = unwrap(flickSubtract(durationInfinity)(durationInfinity));
  assert.equal(isZero(infMinusInf), true);
  assert.equal(durationIsFinite(infMinusInf), true);
  assert.equal(durationCompare(infMinusInf, durationZero), EQ);

  assert.equal(flickSubtract(durationInfinity)(oneNano)._tag, "Failure");
  assert.equal(flickSubtract(durationInfinity)(fiveMs)._tag, "Failure");

  // Times with infinity and zero
  assert.equal(isZero(unwrap(flickTimes(0)(durationInfinity))), true);
  assert.equal(durationIsFinite(unwrap(flickTimes(2)(durationInfinity))), false);
  assert.equal(durationIsFinite(unwrap(flickTimes(Infinity)(durationInfinity))), false);
  assert.equal(flickTimes(-1)(durationInfinity)._tag, "Failure");
  assert.equal(flickTimes(Number.NaN)(durationInfinity)._tag, "Failure");

  assert.equal(isZero(unwrap(flickTimes(Infinity)(durationZero))), true);
  assert.equal(isZero(unwrap(flickTimes(Infinity)(zeroNano))), true);
  assert.equal(durationIsFinite(unwrap(flickTimes(Infinity)(oneNano))), false);
  assert.equal(durationIsFinite(unwrap(flickTimes(Infinity)(fiveMs))), false);

  // Divide with infinity
  assert.equal(durationIsFinite(unwrap(flickDivide(2)(durationInfinity))), false);
  assert.equal(durationIsFinite(unwrap(flickDivide(0.5)(durationInfinity))), false);
  assert.equal(flickDivide(0)(durationInfinity)._tag, "Failure");
  assert.equal(flickDivide(-1)(durationInfinity)._tag, "Failure");
  assert.equal(flickDivide(Infinity)(durationInfinity)._tag, "Failure");
  assert.equal(flickDivide(Number.NaN)(durationInfinity)._tag, "Failure");
});

test("huge nanosecond durations remain finite across comparisons and arithmetic", () => {
  const hugeVal = 10n ** 400n;
  const huge = unwrap(durationNanos(hugeVal));
  const oneNano = unwrap(durationNanos(1n));

  assert.equal(durationIsFinite(huge), true);
  assert.equal(equals(huge, durationInfinity), false);
  assert.equal(durationCompare(huge, durationInfinity), LT);
  assert.equal(unwrapSome(toNanos(huge)), hugeVal);
  assert.equal(unwrapSome(toNanos(durationAdd(huge, oneNano))), hugeVal + 1n);
  assert.equal(unwrapSome(toNanos(unwrap(flickSubtract(oneNano)(huge)))), hugeVal - 1n);
  assert.equal(unwrapSome(toNanos(unwrap(flickTimes(1)(huge)))), hugeVal);
  assert.equal(unwrapSome(toNanos(unwrap(flickDivide(1)(huge)))), hugeVal);
});
