// Reads see the last committed value, even while a writer is suspended.
import type { Run } from "../fiber.ts";
import * as Latch from "./Latch.ts";

interface Cell {
  value: unknown;
  readonly available: Latch.Latch;
}

export const make = (value: unknown): Cell => ({ value, available: Latch.make(true) });
export const get = (self: Cell): unknown => self.value;

type Update = (value: unknown) => unknown;
type Result = "old" | "new" | "unit" | "modify";

function optional(change: unknown, previous: unknown): unknown {
  if (typeof change === "object" && change !== null && "_tag" in change) {
    if (change._tag === "None") return previous;
    if (change._tag === "Some" && "value" in change) return change.value;
  }
  throw new TypeError("expected an Option from SynchronizedRef update");
}

function* write(self: Cell, f: Update, result: Result, partial: boolean, effectful: boolean): Run {
  // All waiters wake together. Recheck after each wake so only one writer
  // enters, and cancellation of a waiter cannot strand a transferred lock.
  while (!Latch.close(self.available)) yield Latch.await(self.available);
  try {
    const old = self.value;
    const change = effectful ? yield f(old) : f(old);
    let next = change;
    let output: unknown;
    if (result === "modify") {
      if (!Array.isArray(change) || change.length !== 2) throw new TypeError("expected a pair from SynchronizedRef.modify");
      const pair: unknown[] = change;
      [output, next] = pair;
    }
    self.value = partial ? optional(next, old) : next;
    if (result === "old") return old;
    if (result === "new") return self.value;
    return output;
  } finally {
    Latch.open(self.available);
  }
}

const operation = (result: Result, partial = false) => {
  const build = (effectful: boolean) => (f: Update) => (self: Cell): Run =>
    write(self, f, result, partial, effectful);
  return [build(false), build(true)] as const;
};

export const [getAndUpdate, getAndUpdateEffect] = operation("old");
export const [getAndUpdateSome, getAndUpdateSomeEffect] = operation("old", true);
export const [modify, modifyEffect] = operation("modify");
export const [modifySome, modifySomeEffect] = operation("modify", true);
export const [update, updateEffect] = operation("unit");
export const [updateAndGet, updateAndGetEffect] = operation("new");
export const [updateSome, updateSomeEffect] = operation("unit", true);
export const [updateSomeAndGet, updateSomeAndGetEffect] = operation("new", true);

export const getAndSet = (value: unknown) => getAndUpdate(() => value);
export const set = (value: unknown) => update(() => value);
export const setAndGet = (value: unknown) => updateAndGet(() => value);
