// Effect's `Scope` for the bindings of the standard library: finalizers
// added to the scope of the owner a call runs in.
import { Effect, Exit, Option, Scope } from "effect";

import { type FlickExit, RawCause } from "../cause.ts";
import { traceFinalizer } from "../owner.ts";
import { flickExit } from "../stdlib/outcome.ts";

export * from "effect/Scope";

/** `Scope.add_finalizer`: into the scope of the call. */
export const flickAddFinalizer = <R>(finalizer: Effect.Effect<void, never, R>): Effect.Effect<void, never, R | Scope.Scope> =>
  Effect.flatMap(Effect.context<R>(), (context) =>
    Effect.flatMap(Effect.scope, (scope) =>
      Effect.flatMap(traceFinalizer(scope, "add_finalizer"), (ran) =>
        Scope.addFinalizer(scope, Effect.andThen(ran, Effect.provideContext(finalizer, context))),
      ),
    ),
  );

const asVoidEffect = <R>(value: void | Effect.Effect<void, never, R>): Effect.Effect<void, never, R> =>
  Effect.isEffect(value) ? value : Effect.void;

/** `Scope.add_finalizer_exit`: `finalizer` sees the cause of a failure. */
export const flickAddFinalizerExit = <R>(
  finalizer: (cause: Option.Option<RawCause>) => Effect.Effect<void, never, R>,
): Effect.Effect<void, never, R | Scope.Scope> =>
  Effect.flatMap(Effect.context<R>(), (context) =>
    Effect.flatMap(Effect.scope, (scope) =>
      Effect.flatMap(traceFinalizer(scope, "add_finalizer_exit"), (ran) =>
        Scope.addFinalizerExit(scope, (exit) =>
          Effect.andThen(
            ran,
            Effect.provideContext(
              asVoidEffect(finalizer(Exit.isSuccess(exit) ? Option.none() : Option.some(new RawCause(exit.cause)))),
              context,
            ),
          ),
        ),
      ),
    ),
  );

/** What `Resource.own` adds: `finalizer` sees how the scope's body ended, as Flick's `Exit`. */
export const flickAddClose = <R>(
  finalizer: (exit: FlickExit<unknown>) => Effect.Effect<void, never, R>,
): Effect.Effect<void, never, R | Scope.Scope> =>
  Effect.flatMap(Effect.context<R>(), (context) =>
    Effect.flatMap(Effect.scope, (scope) =>
      Effect.flatMap(traceFinalizer(scope, "add_close"), (ran) =>
        Scope.addFinalizerExit(scope, (exit) =>
          Effect.andThen(ran, Effect.provideContext(asVoidEffect(finalizer(flickExit(exit))), context)),
        ),
      ),
    ),
  );
