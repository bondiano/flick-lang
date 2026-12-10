// Internal lexical owner channel. Transport is independent of resource ownership.
import { traceCaller, tracing } from "@flick-lang/runtime/rt/trace";
import { Context, Effect } from "effect";

/** Opaque, nonowning identity; crossing runtimes must not materialize it. */
export type OwnerEvidence = object | undefined;
export const OwnerEvidenceContext = /*#__PURE__*/ Context.Reference<OwnerEvidence>("@flick-lang/runtime/OwnerEvidence", {
  defaultValue: () => undefined,
});
export const readOwnerEvidence = (): Effect.Effect<OwnerEvidence> => Effect.service(OwnerEvidenceContext);
/** By fiber, the site of what it acquires in a traced run: the Flick line, `path:line`, of the last call that passed it owner evidence. */
export const traceSites: WeakMap<object, string> = /*#__PURE__*/ new WeakMap<object, string>();
export const withOwnerEvidence = <A, E, R>(owner: OwnerEvidence, thunk: () => Effect.Effect<A, E, R>): Effect.Effect<A, E, R> => {
  const site = tracing ? traceCaller(withOwnerEvidence) : "";
  // noted on the fiber that runs the call, which keeps its context
  const task = site === ""
    ? Effect.suspend(thunk)
    : Effect.withFiber((fiber) => {
        traceSites.set(fiber, site);
        return Effect.suspend(thunk);
      });
  return Effect.flatMap(readOwnerEvidence(), (current) => current === owner
    ? task
    : Effect.provideService(task, OwnerEvidenceContext, owner));
};
