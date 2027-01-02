// Effect's `Fiber` for the bindings of the standard library, and the
// adapters over Flick's `Fiber e a`: a child spawned into an owner.
import { Effect, Fiber, Option } from "effect";

import { type FlickExit, observed } from "../cause.ts";
import type { FlickFiber } from "../owner.ts";

export * from "effect/Fiber";

const natives = <A, E>(fibers: ReadonlyArray<FlickFiber<A, E>>): Array<Fiber.Fiber<A, E>> => fibers.map((f) => f.fiber);

export const flickAwait = <A, E>(fiber: FlickFiber<A, E>): Effect.Effect<FlickExit<A>> =>
  Effect.flatMap(Fiber.await(fiber.fiber), observed);
export const flickAwaitAll = <A, E>(fibers: ReadonlyArray<FlickFiber<A, E>>): Effect.Effect<Array<FlickExit<A>>> =>
  Effect.flatMap(Fiber.awaitAll(natives(fibers)), (exits) => Effect.forEach(exits, observed));
export const flickJoinAll = <A, E>(fibers: ReadonlyArray<FlickFiber<A, E>>): Effect.Effect<ReadonlyArray<A>, E> =>
  Fiber.joinAll(natives(fibers));
export const flickInterrupt = <A, E>(fiber: FlickFiber<A, E>): Effect.Effect<void> => Fiber.interrupt(fiber.fiber);
export const flickInterruptAs =
  (fiberId: Option.Option<number>) =>
  <A, E>(fiber: FlickFiber<A, E>): Effect.Effect<void> =>
    Fiber.interruptAs(fiber.fiber, Option.getOrUndefined(fiberId));
export const flickInterruptAll = <A, E>(fibers: ReadonlyArray<FlickFiber<A, E>>): Effect.Effect<void> =>
  Fiber.interruptAll(natives(fibers));
export const flickInterruptAllAs =
  (fiberId: number) =>
  <A, E>(fibers: ReadonlyArray<FlickFiber<A, E>>): Effect.Effect<void> =>
    Fiber.interruptAllAs(natives(fibers), fiberId);
