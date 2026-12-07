// Effect's `Result` for the bindings of the standard library.
import { type Option, Result as Res } from "effect";

export * from "effect/Result";

export const flickFilterOrFail = <A, E>(
  p: (a: A) => boolean,
  orFailWith: (a: A) => E,
  self: Res.Result<A, E>,
): Res.Result<A, E> => Res.filterOrFail(self, p, orFailWith);

export const flickLiftPredicate = <A, E>(
  p: (a: A) => boolean,
  orFailWith: (a: A) => E,
  a: A,
): Res.Result<A, E> => Res.liftPredicate(a, p, orFailWith);

export const flickMapBoth = <A, E, A2, E2>(
  f: { readonly onFailure: (e: E) => E2; readonly onSuccess: (a: A) => A2 },
  self: Res.Result<A, E>,
): Res.Result<A2, E2> => Res.mapBoth(self, f);

export const flickMatch = <A, E, B>(
  cases: { readonly onFailure: (e: E) => B; readonly onSuccess: (a: A) => B },
  self: Res.Result<A, E>,
): B => Res.match(self, cases);

export const flickOrElse = <A, E, E2>(
  that: (e: E) => Res.Result<A, E2>,
  self: Res.Result<A, E>,
): Res.Result<A, E2> => Res.orElse(self, that);

export const flickTransposeMapOption = <A, B, E>(
  f: (a: A) => Res.Result<B, E>,
  self: Option.Option<A>,
): Res.Result<Option.Option<B>, E> => Res.transposeMapOption(self, f);
