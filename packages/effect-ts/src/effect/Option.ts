// Effect's `Option` for the bindings of the standard library.
import { Option as Opt } from "effect";

export * from "effect/Option";

export const flickProductMany = <A>(
  others: ReadonlyArray<Opt.Option<A>>,
  self: Opt.Option<A>,
): Opt.Option<[A, ...Array<A>]> => Opt.productMany(self, others);
