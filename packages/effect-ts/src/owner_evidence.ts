// Internal lexical owner channel. Transport is independent of resource ownership.
import { traceCaller, tracing } from "@flick-lang/runtime/rt/trace";
import { Context, Effect } from "effect";

/** Opaque, nonowning identity; crossing runtimes must not materialize it. */
export type OwnerEvidence = object | undefined;
export const OwnerEvidenceContext = /*#__PURE__*/ Context.Reference<OwnerEvidence>("@flick-lang/runtime/OwnerEvidence", {
  defaultValue: () => undefined,
});
export const readOwnerEvidence = (): Effect.Effect<OwnerEvidence> => Effect.service(OwnerEvidenceContext);
/** The site of what a fiber acquires in a traced run: the Flick line, `path:line`, of the innermost call that passed owner evidence. */
export const TraceSite = /*#__PURE__*/ Context.Reference<string>("@flick-lang/runtime/TraceSite", { defaultValue: () => "" });
export const withOwnerEvidence = <A, E, R>(owner: OwnerEvidence, thunk: () => Effect.Effect<A, E, R>): Effect.Effect<A, E, R> => {
  const site = tracing ? traceCaller(withOwnerEvidence) : "";
  const task = site === "" ? Effect.suspend(thunk) : Effect.provideService(Effect.suspend(thunk), TraceSite, site);
  return Effect.flatMap(readOwnerEvidence(), (current) => current === owner
    ? task
    : Effect.provideService(task, OwnerEvidenceContext, owner));
};
