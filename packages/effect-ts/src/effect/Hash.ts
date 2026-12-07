// Effect's `Hash` for the bindings of the standard library.
import { Hash as H } from "effect";

export * from "effect/Hash";

export const flickCombine = (b: number, a: number): number => H.combine(a, b);
