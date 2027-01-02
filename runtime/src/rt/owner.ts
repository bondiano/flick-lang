// Lexical owners (docs/formal/runtime.md §3.3). Each `scope` has one: its
// children, the foreign calls it waits for, closing hooks and a stack of
// finalizers. Closing it is a fixed sequence of phases: admission ends (C0),
// hooks run (C1), children are asked to stop (C2) and each is awaited with its
// supervisor (C3), foreign calls settle (C4), finalizers run, last added first
// (C5), arena storage is retired, and the causes join (C6).
import {
  type Cause,
  type Exit,
  Failure,
  Raise,
  raise,
  combine,
  concat,
  elect,
  empty,
  fail,
  failed,
  hasDies,
  hasFails,
  hasInterruptsOnly,
  succeeded,
  traceEvent,
  traceId,
  traceSites,
  tracing,
} from "./cause.ts";
import {
  type Ctx,
  type OwnerEvidence,
  type Fiber,
  type Run,
  Suspend,
  Under,
  asExit,
  atMask,
  awaitFiber,
  currentCtx,
  isRun,
  currentFiber,
  exitOf,
  fork,
  startNow,
  owned,
  raiseOf,
  uninterruptible,
} from "./fiber.ts";
import { cleanupAfter } from "./handle.ts";

/** Optional hook filled when `rt/arena-owner` loads, keeping arenas off the base startup path. */
export const arenaOwnerHooks: { close?: (owner: Owner) => void } = {};

/** A finalizer: the evidence it was added with, what it runs, and its place in the trace. */
interface Finalizer {
  readonly c: Ctx;
  readonly r: (exit: Exit) => unknown;
  readonly p: number;
}

/** Defects of supervisors under the root: the entry runner reports them and fails. */
const reported: Array<Cause> = [];
export const reportedDefects = (): ReadonlyArray<Cause> => reported;


export class Owner {
  /** C0 not yet: it admits children. */
  open = true;
  /** @internal */ declare _c: Set<Fiber> | undefined;
  /** @internal */ declare _w: Set<Fiber> | undefined;
  /** @internal */ declare _p: Set<Promise<unknown>> | undefined;
  /** @internal */ declare _k: Set<() => unknown> | undefined;
  /** Failures of supervisors: the root's fail the program, a test's fail the test. */
  declare readonly defects: Array<Cause>;
  /** @internal */ declare _f: Array<Finalizer> | undefined;
  /** Its id in the trace, 0 when not traced, and the finalizers Flick added to it. */
  trace = 0;
  fins = 0;
  /** 0 = no arena, 1 = has arena, 2 = retired. */
  arenas = 0;
  /** C5 has started: a finalizer added now runs at once, with this exit. */
  finalizing = false;
  declare exit: Exit | undefined;

  constructor(defects: Array<Cause> = reported) {
    this.defects = defects;
  }

  get closing(): ReadonlySet<() => unknown> { return (this._k ??= new Set()); }
  /**
   * Adds a hook that runs when the owner closes, before its children are asked
   * to stop. False once C5 has started: nobody would run it, so the caller does.
   */
  onClose(hook: () => unknown): boolean {
    if (this.finalizing) return false;
    const hooks = (this._k ??= new Set()).add(hook);
    if (this.trace !== 0) traceEvent({ e: "hook", o: this.trace, h: hooks.size });
    return true;
  }
  get finalizers(): Array<Finalizer> { return (this._f ??= []); }
  get pending(): Set<Promise<unknown>> { return (this._p ??= new Set()); }

  track(promise: Promise<unknown>): void {
    const pending = (this._p ??= new Set());
    pending.add(promise);
    const traced = this.trace !== 0 ? { o: this.trace, t: traceId() } : undefined;
    if (traced) traceEvent({ e: "track", ...traced });
    const done = (): void => {
      pending.delete(promise);
      if (traced) traceEvent({ e: "settle", ...traced });
    };
    promise.then(done, done);
  }

  /** Writes a phase of its close to the trace. */
  phase(phase: string): void {
    if (this.trace !== 0) traceEvent({ e: "phase", o: this.trace, c: phase });
  }
}

/** How a fiber ended, as the trace names it. */
export const traceExit = (exit: Exit): string => {
  if (exit.cause === undefined) return "ok";
  return hasFails(exit.cause) || hasDies(exit.cause) ? "fail" : "int";
};

const settle = async (owner: Owner): Promise<void> => {
  while (owner._p?.size) {
    // a settling promise may start more foreign work: wait again until none is left
    // oxlint-disable-next-line no-await-in-loop -- each round waits for what the previous one started
    await Promise.allSettled(owner._p);
  }
};

/** Runs a finalizer, masked, with the evidence it was added with: what it failed with. */
function* runFinalizer(finalizer: Finalizer, owner: Owner, exit: Exit): Run {
  if (finalizer.p !== 0) traceEvent({ e: "run", o: owner.trace, i: finalizer.p });
  return yield uninterruptible(() => new Under(finalizer.c, () => finalizer.r(exit)));
}

/** Runs the hooks that have not run, those added meanwhile as well. */
function* runClosingHooks(owner: Owner, ran: Set<() => unknown>, cause: Cause): Generator<unknown, Cause, unknown> {
  if (!owner._k) return cause;
  for (const hook of owner._k) {
    if (ran.has(hook)) continue;
    ran.add(hook);
    if (owner.trace !== 0) traceEvent({ e: "hooked", o: owner.trace, h: ran.size });
    const closed = asExit(yield exitOf(hook));
    if (closed.cause !== undefined) cause = combine(cause, closed.cause);
  }
  return cause;
}

const emptyOwner = (o: Owner): boolean =>
  !(o._c?.size || o._w?.size || o._p?.size || o._k?.size || o._f?.length);

const retireArenas = (o: Owner): void => {
  if (o.arenas === 1) arenaOwnerHooks.close?.(o);
  o.arenas = 2;
};

const closeEmpty = <T>(owner: Owner, exit: Exit, out: T): T => {
  owner.open = false;
  owner.finalizing = true;
  owner.exit = exit;
  retireArenas(owner);
  if (owner.trace !== 0) for (let i = 0; i < 7; i++) owner.phase(`C${i}`);
  return out;
};

function* closeSteps(owner: Owner, exit: Exit, wrap: boolean): Run {
  owner.open = false;
  owner.phase("C0");
  let cause: Cause = empty;
  const ran = new Set<() => unknown>();
  owner.phase("C1");
  cause = yield* runClosingHooks(owner, ran, cause);
  owner.phase("C2");
  if (owner._c?.size) {
    const children = [...owner._c];
    const fiber = currentFiber();
    if (owner.trace !== 0) {
      for (const child of children) {
        const f = spawned.get(child);
        if (f !== undefined) traceEvent({ e: "interrupt", o: owner.trace, f });
      }
    }
    for (const child of children) child.interrupt(fiber.id);
    for (const child of children) yield awaitFiber(child);
  }
  if (owner._w) for (const next of owner._w) yield awaitFiber(next);
  owner.phase("C3");
  for (;;) {
    cause = yield* runClosingHooks(owner, ran, cause);
    // nothing comes between the last hook and this look at the calls
    if (!owner._p?.size) break;
    yield new Suspend((resolve, reject) => { settle(owner).then(resolve, reject); });
  }
  owner.phase("C4");
  owner.finalizing = true;
  owner.exit = exit;
  owner.phase("C5");
  let released: Cause = empty;
  for (let finalizer = owner._f?.pop(); finalizer !== undefined; finalizer = owner._f?.pop()) {
    const ended = asExit(yield exitOf(() => runFinalizer(finalizer, owner, exit)));
    if (ended.cause !== undefined) released = concat(released, ended.cause);
  }
  retireArenas(owner);
  owner.phase("C6");
  cause = combine(cause, released);
  if (wrap) return cause.reasons.length === 0 ? exit : failed(combine(exit.cause ?? empty, cause));
  return cause.reasons.length === 0 ? OK_UNIT : failed(cause);
}

const OK_UNIT = /*#__PURE__*/ succeeded(undefined);

const closeMode = (owner: Owner, exit: Exit, wrap: boolean): Exit | Run =>
  emptyOwner(owner) ? closeEmpty(owner, exit, wrap ? exit : OK_UNIT) : closeSteps(owner, exit, wrap);

/** The close of `owner` after its body ended with `exit`: how the region ends. */
export const close = (owner: Owner, exit: Exit): Exit | Run => closeMode(owner, exit, true);

/** The close of `owner` after what it held ended with `exit`: how its hooks and finalizers ended. */
export const closeOwn = (owner: Owner, exit: Exit): Exit | Run => closeMode(owner, exit, false);

/** Runs `task` with `owner` as the owner of what it acquires and spawns. */
export const inside = (owner: Owner, task: () => unknown): Under => new Under(owned(currentCtx(), owner), task);

/** Writes that `owner`, of `kind`, opened inside `outer`, when the run is traced. */
export const traceOpen = (owner: Owner, outer: Owner | undefined, kind: string): void => {
  if (!tracing) return;
  owner.trace = traceId();
  traceEvent({ e: "open", o: owner.trace, p: outer?.trace ?? 0, k: kind });
};

/**
 * Runs `body(owner, outer)` as the owner of a fresh scope, then closes it. The
 * body is interruptible, as the caller was; the close is not. An owner of a
 * `kind` (main, scope, provide, launch, task, facade, repl) is traced.
 */
export function* withOwner(
  body: (owner: Owner, outer: Owner | undefined) => unknown,
  kind?: string,
  setEvidence = false,
): Run {
  const fiber = currentFiber();
  const baseCtx = currentCtx();
  const outer = baseCtx.owner;
  const depth = fiber.mask;
  fiber.mask = depth + 1;
  try {
    const owner = new Owner(outer?.defects);
    if (kind !== undefined) traceOpen(owner, outer, kind);
    const ctx = setEvidence ? owned(baseCtx, owner, owner) : owned(baseCtx, owner);
    const exit = asExit(yield exitOf(() => atMask(depth, () => new Under(ctx, () => body(owner, outer)))));
    const closed = close(owner, exit);
    return raiseOf(isRun(closed) ? asExit(yield closed) : closed);
  } finally {
    fiber.mask = depth;
  }
}

/** The exit of a test body and that of its cleanup, apart, and the failures of its supervisors. */
export class OwnedExits {
  declare readonly exit: Exit;
  declare readonly cleanup: Exit;
  declare readonly defects: ReadonlyArray<Cause>;
  constructor(exit: Exit, cleanup: Exit, defects: ReadonlyArray<Cause>) {
    this.exit = exit;
    this.cleanup = cleanup;
    this.defects = defects;
  }
}

/** Runs `body(owner)` as the owner of a fresh scope and closes it, for the test runner. */
export function* ownedExits(body: (owner: Owner) => unknown): Run {
  const fiber = currentFiber();
  const depth = fiber.mask;
  fiber.mask = depth + 1;
  try {
    const owner = new Owner([]);
    const ctx = owned(currentCtx(), owner, owner);
    const exit = asExit(yield exitOf(() => atMask(depth, () => new Under(ctx, () => body(owner)))));
    const cleanup = asExit(yield close(owner, OK_UNIT));
    return new OwnedExits(exit, cleanup, owner.defects);
  } finally {
    fiber.mask = depth;
  }
}

/** `Scope.run f`, which `scope s { body }` stands for. */
export const scopeRun = (f: (owner: Owner) => unknown): Run => withOwner(f, "scope", true);

/** `Scope.current ()`: the owner around, which a nested `scope` may acquire into. */
export const scopeCurrent = (): Owner | undefined => currentCtx().owner;

/** Optional conversion at RAW activation only; evidence transport never calls it. */
export const ownerHooks: { within?: (owner: object, call: () => unknown) => unknown } = {};
/** A raw call acquiring into the compiler-selected lexical owner. */
export const within = (owner: OwnerEvidence, call: () => unknown): unknown => {
  if (owner instanceof Owner) return currentCtx().owner === owner ? call() : inside(owner, call);
  if (owner !== undefined && ownerHooks.within !== undefined) return ownerHooks.within(owner, call);
  throw new Error("owner evidence is absent or belongs to another runtime");
};

/**
 * A finalizer on the stack of `owner`, or run at once when its finalizers have
 * started. The trace has what Flick adds, by the binding `api`; `silent` is
 * one of the runtime's own.
 */
export const addTo = (owner: Owner | undefined, run: (exit: Exit) => unknown, silent = false, api?: string): unknown => {
  if (owner === undefined) return undefined;
  const traced = !silent && owner.trace !== 0;
  const place = traced ? ++owner.fins : 0;
  const finalizer: Finalizer = { c: currentCtx(), r: run, p: place };
  // with the site of the acquisition; a field that is unknown is left out
  if (traced) traceEvent({ e: owner.finalizing ? "now" : "fin", o: owner.trace, i: place, api, at: traceSites.read?.() });
  if (owner.finalizing) return runFinalizer(finalizer, owner, owner.exit ?? OK_UNIT);
  (owner._f ??= []).push(finalizer);
  return undefined;
};

/** `Scope.add_finalizer`: into the owner of the call. */
export const addFinalizer = (finalizer: () => unknown): unknown => addTo(currentCtx().owner, () => finalizer());

/** A finalizer that sees how the owner's body ended. */
export const addFinalizerExit = (finalizer: (exit: Exit) => unknown): unknown => addTo(currentCtx().owner, finalizer);

/** A resource released when the owner the call runs in closes. */
export function* acquireRelease(acquire: () => unknown, release: (resource: unknown) => unknown): Run {
  const fiber = currentFiber();
  fiber.mask++;
  try {
    const resource: unknown = yield acquire();
    yield addTo(currentCtx().owner, () => release(resource), false, "acquire_release");
    return resource;
  } finally {
    fiber.mask--;
  }
}

/** `bracket`: `release` runs after `use`, and may fail with a typed error. */
export function* bracket(acquire: () => unknown, use: (resource: unknown) => unknown, release: (resource: unknown) => unknown): Run {
  const fiber = currentFiber();
  const depth = fiber.mask;
  fiber.mask = depth + 1;
  try {
    const resource: unknown = yield acquire();
    const used = asExit(yield exitOf(() => atMask(depth, () => use(resource))));
    const released = asExit(yield cleanupAfter(used, () => release(resource)));
    return raiseOf(finalize(used, released));
  } finally {
    fiber.mask = depth;
  }
}

/** What ended with `exit`, then a finalizer that ended with `fin`: a failure of both elects its defects. */
export const finalize = (exit: Exit, fin: Exit): Exit => {
  if (fin.cause === undefined) return exit;
  if (exit.cause === undefined) return fin.cause.reasons.length === 0 ? exit : failed(fin.cause);
  return failed(elect(combine(exit.cause, fin.cause)));
};

/** `Fiber e a`: a child spawned into an owner. */
export class FlickFiber {
  declare readonly fiber: Fiber;
  constructor(fiber: Fiber) {
    this.fiber = fiber;
    Object.freeze(this);
  }
}

const spawned = /*#__PURE__*/ new WeakMap<Fiber, number>();

/**
 * `Fiber.spawn owner supervisor task`: runs `task` as a child of `owner`. A
 * failure of the child, its interruption by a closing owner included, goes to
 * `supervisor`; a failure of the supervisor goes to the root. The child and
 * the supervisor acquire into `owner`. Nothing here yields, so nothing splits
 * registering the child from registering its watcher.
 */
export const fiberSpawn = (owner: Owner, supervisor: (failure: Failure) => unknown, task: () => unknown): FlickFiber => {
  const traced = owner.trace !== 0;
  if (!owner.open) {
    if (traced) traceEvent({ e: "refuse", o: owner.trace });
    throw new Error("the owner is closing: it admits no new children");
  }
  const ctx = owned(currentCtx(), owner, owner);
  const child = fork(task, ctx);
  // it reaches its first wait whatever happens, so the cleanup of what it was given is in place by then
  child._t = true;
  (owner._c ??= new Set()).add(child);
  const id = traced ? traceId() : 0;
  if (traced) spawned.set(child, id);
  const watcher = fork(() => watch(owner, child, supervisor, id), ctx, 1);
  const watchers = (owner._w ??= new Set());
  watchers.add(watcher);
  watcher.observe(() => watchers.delete(watcher));
  if (traced) traceEvent({ e: "spawn", o: owner.trace, f: id });
  return new FlickFiber(child);
};

/** A child registered before it starts, run on this stack until its first wait. */
export const fiberSpawnNow = (owner: Owner, supervisor: (failure: Failure) => unknown, task: () => unknown): FlickFiber => {
  const spawnedFiber = fiberSpawn(owner, supervisor, task);
  startNow(spawnedFiber.fiber);
  return spawnedFiber;
};

function* watch(owner: Owner, child: Fiber, supervisor: (failure: Failure) => unknown, id: number): Run {
  const exit = asExit(yield awaitFiber(child));
  owner._c?.delete(child);
  const traced = id !== 0;
  if (traced) traceEvent({ e: "end", o: owner.trace, f: id, x: traceExit(exit) });
  if (exit.cause !== undefined) {
    const shutdown = !owner.open && hasInterruptsOnly(exit.cause);
    if (traced) traceEvent({ e: "sup", o: owner.trace, f: id });
    const failure = new Failure(exit.cause, shutdown);
    const supervised = asExit(yield exitOf(() => supervisor(failure)));
    if (supervised.cause !== undefined) owner.defects.push(supervised.cause);
  }
  if (traced) traceEvent({ e: "watched", o: owner.trace, f: id });
  return undefined;
}

/** `Fiber.join fiber`: its result, or its failure with the original cause. */
export function* fiberJoin(fiber: FlickFiber): Run {
  return raiseOf(asExit(yield awaitFiber(fiber.fiber)));
}

/**
 * A foreign `async` call: `start(signal)` makes the promise when the call runs.
 * An interruption aborts `signal`; the promise may still ignore it, so the
 * innermost owner waits for it to settle before it releases anything. A throw
 * or rejection is a defect, or with `mapping` (`catch`) a typed error.
 */
export const foreignAsync = (start: (signal: AbortSignal) => unknown, mapping?: (error: unknown) => unknown): Suspend => {
  const owner = currentCtx().owner;
  return new Suspend((resolve, reject) => {
    const failure = (error: unknown): void => {
      try {
        reject(mapping ? new Raise(fail(mapping(error))) : error);
      } catch (defect) {
        reject(defect);
      }
    };
    const controller = new AbortController();
    let promise: Promise<unknown>;
    try {
      promise = Promise.resolve(start(controller.signal));
    } catch (error) {
      failure(error);
      return undefined;
    }
    owner?.track(promise);
    promise.then(resolve, failure);
    return () => controller.abort();
  });
};


/** A foreign `sync` call with `catch`: a throw becomes the mapped error. */
export const foreignSync = (run: () => unknown, mapping: (error: unknown) => unknown): unknown => {
  try {
    return run();
  } catch (error) {
    return raise(fail(mapping(error)));
  }
};
