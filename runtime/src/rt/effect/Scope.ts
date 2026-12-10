// The bindings of `Scope` on the kernel: finalizers added to the owner of a call.
import { none, some } from "../../core/data.ts";
import type { Exit } from "../cause.ts";
import { currentCtx } from "../fiber.ts";
import { RawCause } from "../outcome.ts";
import { addTo } from "../owner.ts";

export const flickAddFinalizer = (finalizer: () => unknown): unknown =>
  addTo(currentCtx().owner, () => finalizer(), false, "add_finalizer");

export const flickAddFinalizerExit = (finalizer: (cause: unknown) => unknown): unknown =>
  addTo(
    currentCtx().owner,
    (exit: Exit) => finalizer(exit.cause === undefined ? none : some(new RawCause(exit.cause))),
    false,
    "add_finalizer_exit",
  );

/** What `Resource.own` adds: the finalizer sees how the owner's body ended, as Flick's `Exit`. */
export const flickAddClose = (finalizer: (exit: Exit) => unknown): unknown => addTo(currentCtx().owner, finalizer, false, "add_close");
