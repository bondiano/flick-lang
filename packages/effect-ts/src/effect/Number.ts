// Effect's `Number` for the bindings of the standard library, and the
// adapters where a Flick value differs from what Effect takes.
import { Number as Num, type Option } from "effect";

export * from "effect/Number";
export { flickSign } from "@flick-lang/runtime/core/Number";

export const flickMin = (that: number, self: number): number => Num.min(self, that);
export const flickMax = (that: number, self: number): number => Num.max(self, that);
export const flickSum = (that: number, self: number): number => Num.sum(self, that);
export const flickSubtract = (that: number, self: number): number => Num.subtract(self, that);
export const flickMultiply = (that: number, self: number): number => Num.multiply(self, that);
export const flickDivide = (that: number, self: number): Option.Option<number> => Num.divide(self, that);
export const flickRemainder = (divisor: number, self: number): number => Num.remainder(self, divisor);
export const flickIsLessThan = (that: number, self: number): boolean => Num.isLessThan(self, that);
export const flickIsLessThanOrEqualTo = (that: number, self: number): boolean => Num.isLessThanOrEqualTo(self, that);
export const flickIsGreaterThan = (that: number, self: number): boolean => Num.isGreaterThan(self, that);
export const flickIsGreaterThanOrEqualTo = (that: number, self: number): boolean =>
  Num.isGreaterThanOrEqualTo(self, that);
export const flickBetween = (bounds: { readonly minimum: number; readonly maximum: number }, self: number): boolean =>
  Num.between(self, bounds);
export const flickClamp = (bounds: { readonly minimum: number; readonly maximum: number }, self: number): number =>
  Num.clamp(self, bounds);
export const flickRound = (precision: number, self: number): number => Num.round(self, precision);
