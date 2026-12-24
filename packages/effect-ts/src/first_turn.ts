// The first turn of a child fiber, from its start to its first wait. An
// interruption is held until the turn ends, so the child always gets to
// register the cleanup of what it was given. Effect has no such state: this
// replaces two methods of the fiber for that long.
import type { Fiber } from "effect";

type AnyFiber = Fiber.Fiber<unknown, unknown>;

interface Child {
  readonly currentOpCount: number;
  evaluate: (effect: unknown) => void;
  interruptUnsafe: AnyFiber["interruptUnsafe"];
}

const firstTurns = new WeakSet<object>();

export const inFirstTurn = (fiber: AnyFiber): boolean => firstTurns.has(fiber);

/** Holds interruptions of `fiber`, just forked, until its first turn ends. */
export const holdFirstTurn = (fiber: AnyFiber): void => {
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the class of every fiber of the verified release has them
  const child = fiber as unknown as Child;
  // the fork gave way to it: the turn is over, and nobody could interrupt it
  if (child.currentOpCount !== 0) return;
  const { evaluate, interruptUnsafe } = child;
  let held: Parameters<typeof interruptUnsafe> | undefined;
  firstTurns.add(child);
  child.interruptUnsafe = (...args) => {
    held ??= args;
  };
  child.evaluate = (effect) => {
    child.evaluate = evaluate;
    child.evaluate(effect);
    child.interruptUnsafe = interruptUnsafe;
    firstTurns.delete(child);
    if (held !== undefined) child.interruptUnsafe(...held);
  };
};
