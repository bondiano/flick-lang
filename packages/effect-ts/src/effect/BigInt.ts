// Effect's `BigInt` for the bindings of the standard library, and the
// adapters where a Flick value differs from what Effect takes.
import { BigInt as BI } from "effect";

import type { Ordering } from "../data.ts";
import { toOrdering } from "./ordering.ts";

export * from "effect/BigInt";

export const flickSum = (that: bigint, self: bigint): bigint => BI.sum(self, that);
export const flickSubtract = (that: bigint, self: bigint): bigint => BI.subtract(self, that);
export const flickMultiply = (that: bigint, self: bigint): bigint => BI.multiply(self, that);
export const flickGcd = (that: bigint, self: bigint): bigint => BI.gcd(self, that);
export const flickLcm = (that: bigint, self: bigint): bigint => BI.lcm(self, that);
export const flickMin = (that: bigint, self: bigint): bigint => BI.min(self, that);
export const flickMax = (that: bigint, self: bigint): bigint => BI.max(self, that);
export const flickIsLessThan = (that: bigint, self: bigint): boolean => BI.isLessThan(self, that);
export const flickIsLessThanOrEqualTo = (that: bigint, self: bigint): boolean => BI.isLessThanOrEqualTo(self, that);
export const flickIsGreaterThan = (that: bigint, self: bigint): boolean => BI.isGreaterThan(self, that);
export const flickIsGreaterThanOrEqualTo = (that: bigint, self: bigint): boolean =>
  BI.isGreaterThanOrEqualTo(self, that);
export const flickBetween = (bounds: { readonly minimum: bigint; readonly maximum: bigint }, self: bigint): boolean =>
  BI.between(self, bounds);
export const flickClamp = (bounds: { readonly minimum: bigint; readonly maximum: bigint }, self: bigint): bigint =>
  BI.clamp(self, bounds);

/** `BigInt.sign`: as Flick's `Ordering`. */
export const flickSign = (n: bigint): Ordering => toOrdering(BI.sign(n));
