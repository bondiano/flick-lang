// Tasks as values: a task is a function of nothing that runs when called, and
// these are the functions over them that compiled code and the built-in modules
// name. What a task or a runtime function gives is a value or a call, which the
// driver tells apart, so each of these takes either.
import type { Seq } from "../core/seq.ts";
import { equals, fromNullable } from "../core/data.ts";
import { seq } from "../core/seq.ts";
import { causeHooks, fail, raise } from "./cause.ts";
import { type Ctx, type Run, currentCtx, inCtx } from "./fiber.ts";
import { mapped } from "./fiber_ops.ts";
export { mapped };
import { args, env, vars, writeStderr, writeStdout } from "./host.ts";

/** Runs a task in the calling fiber. */
export const awaitEff = (task: () => unknown): unknown => task();

causeHooks.equals = equals;

/** A foreign `effect` with `catch`: a throw of its factory, or of `read` with its result, becomes the mapped error. */
export function* foreignEffect(make: () => unknown, mapping: (error: unknown) => unknown, read?: (value: unknown) => unknown): Run {
  let made: unknown;
  try {
    made = make();
  } catch (error) {
    return raise(fail(mapping(error)));
  }
  const value: unknown = yield made;
  if (read === undefined) return value;
  try {
    return read(value);
  } catch (error) {
    return raise(fail(mapping(error)));
  }
}

export const succeed =
  (value: unknown) =>
  (): unknown =>
    value;

export const fromResult = (result: { readonly _tag: string; readonly success?: unknown; readonly failure?: unknown }): unknown =>
  result._tag === "Success" ? result.success : raise(fail(result.failure));

function* bindStep(task: () => unknown, f: (value: unknown) => () => unknown): Run {
  return f(yield task())();
}

function* map2Step(f: (a: unknown, b: unknown) => unknown, x: () => unknown, y: () => unknown): Run {
  const a: unknown = yield x();
  const b: unknown = yield y();
  return f(a, b);
}

export const bindEff =
  (task: () => unknown, f: (value: unknown) => () => unknown) =>
  (): Run =>
    bindStep(task, f);

export const flatMapEff =
  (f: (value: unknown) => () => unknown, task: () => unknown) =>
  (): Run =>
    bindStep(task, f);

export const mapEff =
  (f: (value: unknown) => unknown, task: () => unknown) =>
  (): unknown =>
    mapped(task(), f);

export const map2Eff =
  (f: (a: unknown, b: unknown) => unknown, x: () => unknown, y: () => unknown) =>
  (): Run =>
    map2Step(f, x, y);

export function* listMapEffect(f: (a: unknown) => unknown, xs: ReadonlyArray<unknown>): Run {
  const out: Array<unknown> = [];
  for (const x of xs) out.push(yield f(x));
  return out;
}

export function* listEachEffect(f: (a: unknown) => unknown, xs: ReadonlyArray<unknown>): Run {
  for (const x of xs) yield f(x);
  return undefined;
}

export function* listFoldEffect(f: (acc: unknown, a: unknown) => unknown, init: unknown, xs: ReadonlyArray<unknown>): Run {
  let acc = init;
  for (const x of xs) acc = yield f(acc, x);
  return acc;
}

export function* seqEachEffect(f: (a: unknown) => unknown, xs: Iterable<unknown>): Run {
  for (const x of xs) yield f(x);
  return undefined;
}

export function* seqFoldEffect(f: (acc: unknown, a: unknown) => unknown, init: unknown, xs: Iterable<unknown>): Run {
  let acc = init;
  for (const x of xs) acc = yield f(acc, x);
  return acc;
}

/** The evidence of the stage at hand, for a sequence whose steps read it later. */
export const syncContext = (): Ctx => currentCtx();

function* seqInIter<A>(ctx: Ctx, gen: () => Iterator<A>): Generator<A> {
  const steps = gen();
  try {
    for (;;) {
      const step = inCtx(ctx, () => steps.next());
      if (step.done === true) return;
      yield step.value;
    }
  } finally {
    inCtx(ctx, () => steps.return?.());
  }
}

/** The sequence of a `for` whose body makes Sync calls: each step runs with `ctx`. */
export const seqIn = <A>(ctx: Ctx, gen: () => Iterator<A>): Seq<A> =>
  seq(() => seqInIter(ctx, gen));

export const stdoutLine = (text: string): void => writeStdout(`${text}\n`);
export const stderrLine = (text: string): void => writeStderr(`${text}\n`);
export const stdoutWrite = (text: string): void => writeStdout(text);
export const platformArgs = (): Array<string> => args();
export const platformEnv = (name: string): unknown => fromNullable(env(name));
export const platformVars = (): Array<[string, string]> => vars();
