// Fibers and their driver. Compiled runtime code is a generator: it yields what
// it calls, and the driver keeps the frames on the heap, so a call chain is as
// deep as memory allows and a suspension costs nothing per frame. What a
// generator yields or returns is one of:
//   a generator    a call: a new frame on top (returned: a tail call, the frame replaced);
//   an Instruction what only the driver can do: suspend, change the context, capture;
//   anything else  the value of a call that needed no frame.
// The driver checks for interruption before every step, so a step of the driver
// is an interruption point; a plain function called between two is not.
import {
  type Exit,
  Raise,
  causeOf,
  failed,
  flushEachLine,
  flushStdout,
  interrupt,
  raise,
  stressing,
  succeeded,
  traceSites,
  withInterruption,
} from "./cause.ts";
import type { Owner } from "./owner.ts";

export { asExit, raiseOf } from "./cause.ts";

/** Lexical identity; transport never acquires or validates it. */
export type OwnerEvidence = object | undefined;

/** Services, default owner and independent lexical evidence. */
export class Ctx {
  declare readonly tag: object | null;
  declare readonly impl: unknown;
  declare readonly next: Ctx | null;
  declare readonly owner: Owner | undefined;
  /** Inert lexical candidate, independent of work/cancellation ownership. */
  declare readonly stageOwner: OwnerEvidence;
  /** Context supplied by the Effect adapter, when a crossing provides one. */
  declare readonly host: unknown;
  /** Effect Context derived from this evidence, cached for later crossings. */
  declare bridged: unknown;
  constructor(tag: object | null, impl: unknown, next: Ctx | null, owner: Owner | undefined, host: unknown = next?.host, evidence?: OwnerEvidence) {
    this.tag = tag;
    this.impl = impl;
    this.next = next;
    this.owner = owner;
    this.host = host;
    // Omission inherits; explicit undefined clears evidence.
    this.stageOwner = arguments.length > 5 ? evidence : next?.stageOwner;
  }
}

/** The evidence `ctx` with `impl` for `tag` on top. */
export const extend = (ctx: Ctx, tag: object, impl: unknown): Ctx => new Ctx(tag, impl, ctx, ctx.owner);

/** Change the default owner of `ctx` (and optionally its lexical owner evidence). */
export const owned = (ctx: Ctx, owner: Owner | undefined, evidence: OwnerEvidence = ctx.stageOwner): Ctx =>
  ctx.owner === owner && ctx.stageOwner === evidence ? ctx : new Ctx(null, undefined, ctx, owner, ctx.host, evidence);

/** The evidence `ctx` with a host Context from the Effect adapter. */
export const hosted = (ctx: Ctx, host: unknown): Ctx => new Ctx(null, undefined, ctx, ctx.owner, host);

/** Replace only lexical evidence, including explicit absence. */
export const evidenced = (ctx: Ctx, owner: OwnerEvidence): Ctx =>
  ctx.stageOwner === owner ? ctx : new Ctx(null, undefined, ctx, ctx.owner, ctx.host, owner);

/** Optional observer hooks for child-fiber metrics and test-clock scheduling. */
export const fiberHooks: {
  started?: (ctx: Ctx, fiber: Fiber) => void;
  schedule?: ((task: () => void) => () => void) | undefined;
} = {};

const ROOT = /*#__PURE__*/ new Ctx(null, undefined, null, undefined);

let context: Ctx = ROOT;
let current: Fiber | undefined;

/** Whether a native fiber is executing on this stack. */
export const inNativeFiber = (): boolean => current !== undefined;

/** The evidence in effect now. */
export const currentCtx = (): Ctx => context;

/** The owner of what runs now, the innermost `scope`'s. */
export const currentOwner = (): Owner | undefined => context.owner;

/**
 * Checks interruption and counts a synchronous chunk step; returns `true` when
 * a tight pure loop should yield a turn to sibling fibers.
 */
export const chunkShouldYield = (): boolean => {
  if (current === undefined) return false;
  if (current._q !== 0 && current.mask === 0) raise(interrupt(current._q));
  if (current._n !== 0) return false;
  if (++current._p >= BUDGET || (stress !== undefined && !current._t && stress() < 0.05)) {
    current._p = 0;
    return true;
  }
  return false;
};

/** Current fiber; lazily created outside the driver. */
export const currentFiber = (): Fiber => {
  current ??= new Fiber();
  return current;
};

/** The implementation of `tag` in the evidence. */
export const lookup = (tag: object): unknown => {
  for (let c: Ctx | null = context; c !== null; c = c.next) {
    if (c.tag === tag) return c.impl;
  }
  return undefined;
};

export const readOwnerEvidence = (): OwnerEvidence => currentCtx().stageOwner;

export const withOwnerEvidence = (owner: OwnerEvidence, thunk: () => unknown): Under => {
  // a traced run notes on the fiber where a Flick call passed the evidence: the site of what it acquires
  traceSites.note?.(withOwnerEvidence);
  return new Under(evidenced(context, owner), thunk);
};

/** Calls `f` with `ctx` as the evidence. */
export const inCtx = <A>(ctx: Ctx, f: () => A): A => {
  const saved = context;
  context = ctx;
  try {
    return f();
  } finally {
    context = saved;
  }
};

/** A running call. */
export type Run = Generator<unknown, unknown, unknown>;

/** Generator objects inherit from this function's prototype: `instanceof` tells them apart in one check. */
function Generators(): void {}
const generatorFunction: unknown = /*#__PURE__*/ Object.getPrototypeOf(function* () {});
Reflect.set(Generators, "prototype", Reflect.get(Object(generatorFunction), "prototype"));

export const isRun = (value: unknown): value is Run => value instanceof Generators;

/** What only the driver can do. */
export abstract class Instruction {
  /** Moves the fiber on; `true` when it suspended. A throw fails the frame on top. */
  abstract exec(fiber: Fiber): boolean;
}

const NEXT = 0;
const THROW = 1;

const stress = /*#__PURE__*/ stressing();

/** Generator, execution context and caller frame. */
export class Frame {
  declare gen: Run;
  declare readonly ctx: Ctx;
  declare prev: Frame | null;
  /** The handler whose body starts at this frame. */
  declare readonly prompt: object | null;
  /** Below it is the JS stack of a Sync stage: nothing captures across it. */
  declare readonly barrier: boolean;
  constructor(gen: Run, ctx: Ctx, prev: Frame | null, prompt: object | null, barrier: boolean) {
    this.gen = gen;
    this.ctx = ctx;
    this.prev = prev;
    this.prompt = prompt;
    this.barrier = barrier;
  }
}

interface WaitSlot {
  s: number;
  c: (() => void) | undefined;
  readonly r: (v: unknown) => void;
  readonly j: (e: unknown) => void;
  readonly x: () => void;
}
const BUDGET = 2048;

/** How many wakes may nest on a stack: a longer chain of them goes on from the scheduler, or it would overflow. */
const WAKES_ON_A_STACK = 64;
let wakes = 0;

let fiberIds = 0;

export class Fiber {
  readonly id: number = ++fiberIds;
  top: Frame | null = null;
  mode: 0 | 1 = NEXT;
  declare value: unknown;
  /** The mask depth: interruptible at zero. */
  mask = 0;
  /** The newest handler a cleanup cuts off (`cleanupAfter` in handle.ts). */
  cut = 0;
  /** @internal */ _s = false;
  /** @internal */ declare _c: (() => void) | undefined;
  declare exit: Exit | undefined;
  /** @internal */ _a = false;
  /** @internal */ _n = 0;
  /** @internal */ _q = 0;
  /** @internal In its first turn: an interruption is held in `_h` until the turn ends. */ _t = false;
  /** @internal */ _h = 0;
  /** @internal */ _o: Array<(exit: Exit) => void> = [];
  /** @internal */ _p = 0;
  /** @internal */ declare w: WaitSlot | undefined;

  /** Runs `f` when it ends, at once if it has; removes it with the function returned. */
  observe(f: (exit: Exit) => void): () => void {
    if (this.exit !== undefined) {
      f(this.exit);
      return () => {};
    }
    this._o.push(f);
    return () => {
      const i = this._o.indexOf(f);
      if (i >= 0) this._o.splice(i, 1);
    };
  }

  /** Asks it to stop; a suspended interruptible fiber stops waiting at once. */
  interrupt(by: number): void {
    if (this.exit !== undefined) return;
    if (this._t) {
      if (this._h === 0) this._h = by;
      return;
    }
    if (this._q === 0) this._q = by;
    if (this._s && this.mask === 0) {
      this._c?.();
      wakeFiber(this, THROW, new Raise(interrupt(this._q)));
    }
  }

  /** @internal It suspended or ended for the first time: an interruption held until now reaches it. */
  _e(): void {
    this._t = false;
    if (this._h !== 0) this.interrupt(this._h);
  }
}

/** Moves a suspended fiber on: at once on this stack, as a wait that ended does. */
const wakeFiber = (fiber: Fiber, mode: 0 | 1, value: unknown): void => {
  fiber._s = false;
  fiber._c = undefined;
  fiber.mode = mode;
  fiber.value = value;
  if (fiber._n !== 0) return;
  if (wakes < WAKES_ON_A_STACK) {
    wakes++;
    try {
      evaluate(fiber);
    } finally {
      wakes--;
    }
  } else {
    schedule(() => evaluate(fiber));
  }
};

/** Gives others a turn, keeping what it is about to do. */
const pauseFiber = (fiber: Fiber): void => {
  let waiting = true;
  fiber._s = true;
  fiber._c = (): void => {
    waiting = false;
  };
  schedule(() => {
    if (waiting) wakeFiber(fiber, fiber.mode, fiber.value);
  });
};

const runInstruction = (fiber: Fiber, instruction: Instruction): boolean => {
  try {
    return instruction.exec(fiber);
  } catch (thrown) {
    fiber.mode = THROW;
    fiber.value = thrown;
    return false;
  }
};

/** Runs frames until the one on top is `base`, or it suspends: whether it suspended. */
const driveFiber = (fiber: Fiber, base: Frame | null): boolean => {
  for (;;) {
    const frame = fiber.top;
    if (frame === base) return false;
    if (frame === null) throw new Error("a fiber ran past its base frame");
    if (fiber._q !== 0 && fiber.mask === 0) {
      const stop = interrupt(fiber._q);
      fiber.value = new Raise(fiber.mode === NEXT ? stop : withInterruption(causeOf(fiber.value), stop));
      fiber.mode = THROW;
    }
    if ((++fiber._p >= BUDGET || (stress !== undefined && !fiber._t && stress() < 0.05)) && fiber._n === 0) {
      fiber._p = 0;
      pauseFiber(fiber);
      return true;
    }
    context = frame.ctx;
    let step: IteratorResult<unknown, unknown>;
    try {
      step = fiber.mode === THROW ? frame.gen.throw(fiber.value) : frame.gen.next(fiber.value);
    } catch (thrown) {
      fiber.top = frame.prev;
      fiber.mode = THROW;
      fiber.value = thrown;
      continue;
    }
    const value = step.value;
    fiber.mode = NEXT;
    fiber.value = undefined;
    if (step.done === true) {
      if (isRun(value)) frame.gen = value;
      else {
        fiber.top = frame.prev;
        fiber.value = value;
        if (value instanceof Instruction && runInstruction(fiber, value)) return true;
      }
    } else if (isRun(value)) {
      fiber.top = new Frame(value, frame.ctx, frame, null, false);
    } else if (value instanceof Instruction) {
      if (runInstruction(fiber, value)) return true;
    } else {
      fiber.value = value;
    }
  }
};

const endFiber = (fiber: Fiber): void => {
  fiber.exit = fiber.mode === THROW ? failed(causeOf(fiber.value)) : succeeded(fiber.value);
  const observers = fiber._o;
  fiber._o = [];
  for (const f of observers) f(fiber.exit);
};

/** Runs `fiber` on this stack until it suspends or ends. */
const evaluate = (fiber: Fiber): void => {
  const fb = current;
  const cb = context;
  current = fiber;
  try {
    if (!driveFiber(fiber, null)) endFiber(fiber);
  } finally {
    current = fb;
    context = cb;
  }
  if (fiber._t) fiber._e();
  // woken by a timer or I/O, outside a round: the fibers wait again, and no round comes to write stdout out
  if (fb === undefined && !running) flushStdout();
};

// The scheduler: tasks run in order on microtasks, a turn for timers and I/O
// now and then so that they are not starved while fibers keep running.
let tasks: Array<() => void> = [];
let taskHead = 0;
let running = false;
const hasImmediate = typeof setImmediate === "function";
const TICKS_BEFORE_TIMER = 2048;

const round = (depth: number): void => {
  const raw = taskHead ? tasks.slice(taskHead) : tasks;
  tasks = [];
  taskHead = 0;
  const batch =
    stress === undefined
      ? raw
      : raw.map((task) => [stress(), task] as const).toSorted((x, y) => x[0] - y[0]).map(([, task]) => task);
  for (const task of batch) task();
  if (tasks.length === 0) {
    running = false;
    flushStdout();
  } else if (depth >= TICKS_BEFORE_TIMER) {
    (hasImmediate ? setImmediate : setTimeout)(() => round(0), 0);
  } else {
    queueMicrotask(() => round(depth + 1));
  }
};

/** Runs `task` on a later turn of the scheduler. */
export const schedule = (task: () => void): void => {
  tasks.push(fiberHooks.schedule !== undefined ? fiberHooks.schedule(task) : task);
  if (!running) {
    running = true;
    queueMicrotask(() => round(1));
  }
};

/** How many Sync stages are on the JS stack, of any fiber. */
let atOnce = 0;

/** Whether a Sync stage is on the JS stack: a fiber it waits for cannot wait for a promise either. */
export const underSync = (): boolean => atOnce > 0;

/** Runs tasks until `done` holds; whether it does. A Sync stage waits for the fibers it needs this way. */
const runTasksUntil = (done: () => boolean): boolean => {
  while (!done()) {
    if (taskHead >= tasks.length) {
      tasks.length = taskHead = 0;
      return false;
    }
    tasks[taskHead++]?.();
  }
  if (taskHead >= tasks.length) tasks.length = taskHead = 0;
  return true;
};

const makeFiber = (task: () => unknown, ctx: Ctx, mask: number, startedNow: boolean): Fiber => {
  if (current !== undefined) flushEachLine();
  const fiber = new Fiber();
  fiber.mask = mask;
  fiber.top = new Frame(started(task), ctx, null, null, false);
  fiber._a = startedNow;
  fiber._s = !startedNow;
  fiberHooks.started?.(ctx, fiber);
  return fiber;
};

/** Starts a fiber of `task`, with the evidence `ctx`, on a later turn. */
export const fork = (task: () => unknown, ctx: Ctx, mask = 0): Fiber => {
  const fiber = makeFiber(task, ctx, mask, false);
  schedule(() => {
    if (fiber._s && !fiber._a && fiber.exit === undefined) {
      fiber._a = true;
      wakeFiber(fiber, NEXT, undefined);
    }
  });
  return fiber;
};

/** Starts a registered child on this stack, up to its first suspension. */
export const startNow = (fiber: Fiber): void => {
  if (fiber._a || fiber.exit !== undefined) return;
  fiber._a = true;
  wakeFiber(fiber, NEXT, undefined);
};

// oxlint-disable-next-line require-yield -- what it returns is a call, or a value
function* started(task: () => unknown): Run {
  return task();
}

/** Starts a fiber of `task` on this stack, up to where it first suspends. */
export const forkNow = (task: () => unknown, ctx: Ctx, mask = 0): Fiber => {
  const fiber = makeFiber(task, ctx, mask, true);
  evaluate(fiber);
  return fiber;
};

// oxlint-disable-next-line require-yield -- the driver runs what it returns
function* instructed(instruction: Instruction): Run {
  return instruction;
}

/** Runs what a runtime call gave to its end, in the fiber at hand, on this
 * stack: what a Sync stage does with a function of a row it knows holds nothing
 * that suspends. A wait for another fiber of such a row runs that fiber here.
 */
const toRun = (value: unknown): Run | undefined =>
  isRun(value) ? value : value instanceof Instruction ? instructed(value) : undefined;

export const runIn = (run: unknown): unknown => {
  const gen = toRun(run);
  if (gen === undefined) return run;
  const outside = current === undefined;
  const fiber = currentFiber();
  const saved = context;
  const base = fiber.top;
  fiber.top = new Frame(gen, context, base, null, true);
  fiber.mode = NEXT;
  fiber.value = undefined;
  fiber._n++;
  atOnce++;
  try {
    while (driveFiber(fiber, base)) {
      if (fiber._t) fiber._e();
      if (!runTasksUntil(() => !fiber._s)) {
        fiber._s = false;
        fiber._c?.();
        fiber._c = undefined;
        fiber.mode = THROW;
        fiber.value = new Error("a stage that runs at once waited for something that has not happened");
      }
    }
  } finally {
    fiber._n--;
    atOnce--;
    context = saved;
    if (outside) current = undefined;
  }
  // the driver that called this may be in the middle of an instruction
  const { mode, value } = fiber;
  fiber.mode = NEXT;
  fiber.value = undefined;
  if (mode === THROW) throw value;
  return value;
};

const waitSlot = (fiber: Fiber): WaitSlot => {
  if (fiber.w === undefined) {
    const slot: WaitSlot = {
      s: 0,
      c: undefined,
      r: (v) => end(NEXT, v),
      j: (e) => end(THROW, e),
      x: () => {
        slot.s = 0;
        fiber.w = undefined;
        const c = slot.c;
        slot.c = undefined;
        c?.();
      },
    };
    const end = (mode: 0 | 1, value: unknown): void => {
      const s = slot.s;
      if (s === 0) return;
      slot.s = 0;
      slot.c = undefined;
      if (s === 1) {
        fiber.mode = mode;
        fiber.value = value;
      } else {
        wakeFiber(fiber, mode, value);
      }
    };
    fiber.w = slot;
  }
  return fiber.w;
};

/** A wait: `start` gets the functions that end it, and may give what stops it. */
export class Suspend extends Instruction {
  declare private readonly s: (resolve: (value: unknown) => void, reject: (error: unknown) => void) => (() => void) | void;
  constructor(start: (resolve: (value: unknown) => void, reject: (error: unknown) => void) => (() => void) | void) {
    super();
    this.s = start;
  }
  exec(fiber: Fiber): boolean {
    const slot = fiber.w ?? waitSlot(fiber);
    slot.s = 1;
    let cancel: (() => void) | void;
    try {
      cancel = this.s(slot.r, slot.j);
    } catch (err) {
      slot.s = 0;
      fiber.w = undefined;
      throw err;
    }
    if (slot.s === 0) {
      cancel?.();
      return false;
    }
    if (fiber._q !== 0 && fiber.mask === 0) {
      slot.s = 0;
      cancel?.();
      fiber.mode = THROW;
      fiber.value = new Raise(interrupt(fiber._q));
      return false;
    }
    slot.s = 2;
    slot.c = cancel ?? undefined;
    fiber._s = true;
    fiber._c = slot.x;
    return true;
  }
}

/** `thunk` run with the evidence `ctx`, as a frame of its own if it is a call. */
export class Under extends Instruction {
  declare private readonly c: Ctx;
  declare private readonly t: () => unknown;
  declare private readonly p: object | null;
  constructor(ctx: Ctx, thunk: () => unknown, prompt: object | null = null) {
    super();
    this.c = ctx;
    this.t = thunk;
    this.p = prompt;
  }
  exec(fiber: Fiber): boolean {
    const value = inCtx(this.c, this.t);
    const gen = toRun(value);
    if (gen !== undefined) fiber.top = new Frame(gen, this.c, fiber.top, this.p, false);
    else fiber.value = value;
    return false;
  }
}

const YIELD_NOW = /*#__PURE__*/ new Suspend((resolve) => {
  schedule(() => resolve(undefined));
});

/** Gives the fiber's turn to the others. */
export const yieldNow = (): Instruction => YIELD_NOW;

/** Waits for `fiber` to end; its exit. */
export const awaitFiber = (fiber: Fiber): Instruction =>
  new Suspend((resolve) => fiber.observe(resolve));

/** `task` at the mask depth `mask`, which ends with it. */
export function* atMask(mask: number, task: () => unknown): Run {
  const fiber = currentFiber();
  const saved = fiber.mask;
  fiber.mask = mask;
  try {
    return yield task();
  } finally {
    fiber.mask = saved;
  }
}

/** `task` one mask deeper. */
export function* uninterruptible(task: () => unknown): Run {
  const fiber = currentFiber();
  fiber.mask++;
  try {
    return yield task();
  } finally {
    fiber.mask--;
  }
}

/** How `task` ends, as a value; an interruption delivered to it is an ending like any other. */
export function* exitOf(task: () => unknown): Run {
  try {
    return succeeded(yield task());
  } catch (thrown) {
    return failed(causeOf(thrown));
  }
}
