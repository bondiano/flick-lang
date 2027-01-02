// Handlers of effects (docs/formal/core.md): deep, found dynamically in the
// evidence. An effect's implementation is a record of curried operations. A
// `tail` arm is a direct call, run with the evidence of the place of the
// handler, and its failure is the handler's. The field of a record, as `provide
// S impl` gives it, is such an arm that fails where it is called. An `abort` arm
// throws to the handler and runs there. A `control` arm captures the frames
// between the operation and the handler: it holds them through `resume`, which
// puts them back once; if it ends without doing so, they are discontinued, a
// failure thrown into them that closes their scopes.
import {
  type Cause,
  type Exit,
  Raise,
  Signal,
  causeOf,
  elect,
  fail,
  failed,
  fromReasons,
  hasFails,
  hasInterrupts,
  hasRealDie,
  interrupt,
  isFail,
  raise,
  signalOf,
  stripSignals,
  succeeded,
  unwinds,
  withInterruption,
} from "./cause.ts";
import {
  type Ctx,
  type Fiber,
  type Frame,
  Instruction,
  type Run,
  Under,
  asExit,
  currentCtx,
  currentFiber,
  exitOf,
  extend,
  evidenced,
  inCtx,
  isRun,
  lookup,
  runIn,
} from "./fiber.ts";

/** Filled by the optional Effect adapter when generated code crosses into it. */
export const bridgeHooks: {
  operation: ((tag: object) => unknown) | undefined;
  ran: (value: unknown) => unknown;
  identity?: (fiber: Fiber) => number;
} = { operation: undefined, ran: (value) => value };

/**
 * An operation of a handler: its name, arm, class, and how many dictionaries and
 * arguments it takes. A `record` is as `tail`, but fails where it is called.
 */
export type OpInstall = readonly [
  name: string,
  arm: unknown,
  operation: "tail" | "record" | "abort" | "control",
  dicts: number,
  arity: number,
];

/** One effect a handler installs. */
export type Install = readonly [tag: object, operations: ReadonlyArray<OpInstall>];

// Only effect-handler installs are partial. A layer or a raw service record
// remains a complete provider, even when a malformed record omits an operation.
const partialImplementations = /*#__PURE__*/ new WeakSet<object>();

const isRecord = (x: unknown): x is Readonly<Record<string, unknown>> => typeof x === "object" && x !== null;

/** Internal bridge metadata: this record supplies only its own operation arms. */
export const isPartialImplementation = (impl: unknown): impl is object =>
  isRecord(impl) && partialImplementations.has(impl);

/** The nearest provider of this operation, not merely of its effect's tag. */
const operationImplementation = (tag: object, name: string): unknown => {
  for (let ctx: Ctx | null = currentCtx(); ctx !== null; ctx = ctx.next) {
    if (ctx.tag !== tag) continue;
    if (isPartialImplementation(ctx.impl) && !Object.hasOwn(ctx.impl, name)) continue;
    return ctx.impl;
  }
  return undefined;
};

const tags = /*#__PURE__*/ new Map<string, Readonly<{ key: string }>>();

/**
 * A service's tag, compared by identity: one per key, `Module.Service`, so
 * every lookup of a key gives the same tag and the runtime reaches the
 * services that a program declares.
 */
export const service = (key: string): Readonly<{ key: string }> => {
  let tag = tags.get(key);
  if (tag === undefined) tags.set(key, (tag = Object.freeze({ key })));
  return tag;
};

const EMPTY_DICTS: ReadonlyArray<unknown> = /*#__PURE__*/ Object.freeze([]);

const isCallable = (f: unknown): f is (arg: unknown) => unknown => typeof f === "function";

/** `f a` for a curried function of the program. */
const apply = (f: unknown, a: unknown): unknown => {
  if (!isCallable(f)) throw new TypeError("the function takes fewer arguments");
  return f(a);
};

const applyAll = (f: unknown, args: ReadonlyArray<unknown>): unknown => args.reduce(apply, f);

// Handler wrappers know their terminal runtime stage. The bridge must defer its
// invocation, not inspect an already invoked arm: that arm can capture context.
const operationEntries = /*#__PURE__*/ new WeakSet<object>();
export const isOperationEntry = (value: unknown): boolean =>
  typeof value === "function" && operationEntries.has(value);

/** The function of `arity` arguments that gives `f` all of them at once, after its dictionaries. */
const collected = (dicts: number, arity: number, f: (given: ReadonlyArray<unknown>, args: ReadonlyArray<unknown>) => unknown): unknown => {
  const collect = (given: ReadonlyArray<unknown>, args: ReadonlyArray<unknown>): unknown => {
    if (args.length === arity) return f(given, args);
    const next = (a: unknown): unknown => collect(given, [...args, a]);
    if (args.length + 1 === arity) operationEntries.add(next);
    return next;
  };
  return dicts === 0 ? collect([], []) : (...given: ReadonlyArray<unknown>) => collect(given, []);
};

const dictsApplied = (f: unknown, given: ReadonlyArray<unknown>): unknown => {
  if (given.length === 0) return f;
  if (typeof f !== "function") throw new TypeError("the operation takes no dictionaries");
  const applied: unknown = Reflect.apply(f, undefined, given);
  return applied;
};

const invoke = (impl: unknown, name: string, dicts: ReadonlyArray<unknown>, args: ReadonlyArray<unknown>): unknown =>
  applyAll(dictsApplied(Reflect.get(Object(impl), name), dicts), args);

const SERVED = /*#__PURE__*/ Symbol();

interface ServedLike {
  readonly [SERVED]: true;
  readonly impl: unknown;
  call(name: string, given: ReadonlyArray<unknown>, args: ReadonlyArray<unknown>): unknown;
}

const isServed = (x: unknown): x is ServedLike => isRecord(x) && SERVED in x;

/** `S.op` given its last argument: the implementation `impl` the evidence has for it now, applied. */
const performed = (impl: unknown, tag: object, name: string, dicts: ReadonlyArray<unknown>, args: ReadonlyArray<unknown>): unknown => {
  if (impl === undefined) {
    const fromHost = bridgeHooks.operation?.(tag);
    if (fromHost !== undefined) return bridgeHooks.ran(invoke(fromHost, name, dicts, args));
    throw new Error(`no handler of \`${String(Reflect.get(tag, "key"))}\` is in effect`);
  }
  if (isServed(impl)) return impl.call(name, dicts, args);
  return invoke(impl, name, dicts, args);
};

/**
 * `S.op`: a function of the operation's arguments that looks the implementation
 * up when the last one is given, in the evidence at that moment. What it gives
 * is a value, or a call for the caller to run. One of one argument and no
 * dictionaries, the most common, collects nothing into an array.
 */
export const operation = (tag: object, name: string, arity: number, dicts: ReadonlyArray<unknown> = EMPTY_DICTS): unknown => {
  if (arity === 1 && dicts.length === 0) {
    return (a: unknown): unknown => {
      const impl = operationImplementation(tag, name);
      if (impl === undefined || isServed(impl)) return performed(impl, tag, name, EMPTY_DICTS, [a]);
      return apply(isRecord(impl) ? impl[name] : Reflect.get(Object(impl), name), a);
    };
  }
  const collect = (args: ReadonlyArray<unknown>): unknown =>
    args.length === arity ? performed(operationImplementation(tag, name), tag, name, dicts, args) : (a: unknown) => collect([...args, a]);
  return collect([]);
};

/** A failure of a `tail` arm is the handler's, not that of the body in between. */
const armFailure = (thrown: unknown, token: object): unknown => {
  const cause = causeOf(thrown);
  if (hasFails(cause) && !hasRealDie(cause) && !unwinds(cause)) {
    return new Raise(fail(new Signal(token, undefined, cause, false)));
  }
  return thrown;
};

function* tailRun(run: unknown, token: object): Run {
  try {
    return yield run;
  } catch (thrown) {
    throw armFailure(thrown, token);
  }
}

/** The call of a record's operation: run with the evidence of its handler. */
const recordCall = (prompt: Prompt, called: () => unknown): unknown => {
  const ctx = evidenced(prompt.c, currentCtx().stageOwner);
  const out = inCtx(ctx, called);
  return isRun(out) || out instanceof Instruction ? new Under(ctx, () => out) : out;
};

/** A `tail` arm's call: run with the evidence of its handler, a failure the handler's. */
const tailCall = (prompt: Prompt, called: () => unknown): unknown => {
  const token = prompt.t;
  const ctx = evidenced(prompt.c, currentCtx().stageOwner);
  let out: unknown;
  try {
    out = inCtx(ctx, called);
  } catch (thrown) {
    throw armFailure(thrown, token);
  }
  return isRun(out) || out instanceof Instruction ? new Under(ctx, () => tailRun(out, token)) : out;
};

interface Segment {
  readonly t: Frame;
  readonly b: Frame;
  readonly m: number;
  u: boolean;
}

/** How many handlers have started: each one's number orders them. */
let prompts = 0;

/** A handler while it runs. */
interface Prompt {
  readonly t: object;
  readonly q: number;
  readonly f: Fiber;
  readonly c: Ctx;
  m: number;
}

const makePrompt = (fiber: Fiber, ctx: Ctx): Prompt => ({
  t: {},
  q: ++prompts,
  f: fiber,
  c: ctx,
  m: fiber.mask,
});

const wrongFiber = (kind: string): never => {
  throw new Error(`${kind} operation ran in a fiber other than its handler's`);
};

/** A `control` operation: captures up to its handler's body and runs the arm on what is below. */
class Control extends Instruction {
  private readonly p: Prompt;
  private readonly a: unknown;
  constructor(prompt: Prompt, arm: unknown) {
    super();
    this.p = prompt;
    this.a = arm;
  }
  exec(fiber: Fiber): boolean {
    if (fiber !== this.p.f) wrongFiber("a `control`");
    if (this.p.q <= fiber.cut) {
      fiber.mode = 1;
      fiber.value = new Raise(fail(cut));
      return false;
    }
    const top = fiber.top;
    let bottom = top;
    while (bottom !== null && bottom.prompt !== this.p) {
      if (bottom.barrier) throw new Error("a `control` operation ran under a stage that runs at once");
      bottom = bottom.prev;
    }
    if (top === null || bottom === null) throw new Error("a `control` operation ran after its handler ended");
    const segment: Segment = { t: top, b: bottom, m: fiber.mask, u: false };
    fiber.top = bottom.prev;
    bottom.prev = null;
    fiber.mask = this.p.m;
    const { a } = this;
    return new Under(evidenced(this.p.c, currentCtx().stageOwner), () => armRun(this.p, segment, a)).exec(fiber);
  }
}

/** Puts a segment back on top of the arm that resumes it, or unwinds it on discontinue. */
class Restore extends Instruction {
  private readonly p: Prompt;
  private readonly s: Segment;
  private readonly v: unknown;
  private readonly d: boolean;
  constructor(prompt: Prompt, segment: Segment, value: unknown, discontinue: boolean) {
    super();
    this.p = prompt;
    this.s = segment;
    this.v = value;
    this.d = discontinue;
  }
  exec(fiber: Fiber): boolean {
    if (!this.d && this.s.u) throw new Error("`resume` ran twice: the rest of a computation resumes once");
    this.s.u = true;
    this.p.m = fiber.mask;
    this.s.b.prev = fiber.top;
    fiber.top = this.s.t;
    fiber.mask = this.s.m;
    if (this.d) {
      fiber.mode = 1;
      fiber.value = new Raise(fail(new Signal(this.p.t, undefined, undefined, true)));
    } else {
      fiber.value = this.v;
    }
    return false;
  }
}

/** What a cut-off `control` operation throws: it unwinds the cleanup and adds nothing to the cause. */
const cut = /*#__PURE__*/ new Signal({}, undefined, undefined, true);

/**
 * How `cleanup` ends after a body that ended with `exit`. A body that was
 * interrupted, or unwinds to a handler, did not end normally: a `control`
 * operation of a handler older than the cleanup is then cut off, its arm does
 * not run and the cleanup stops there, so the interruption or the unwind goes
 * on as it was (docs/formal/runtime.md, cleanup off the normal path).
 */
export function* cleanupAfter(exit: Exit, cleanup: () => unknown): Run {
  if (exit.cause === undefined || !(hasInterrupts(exit.cause) || unwinds(exit.cause))) return yield exitOf(cleanup);
  const fiber = currentFiber();
  const outer = fiber.cut;
  fiber.cut = prompts;
  try {
    const ended = asExit(yield exitOf(cleanup));
    if (ended.cause === undefined) return ended;
    const rest = ended.cause.reasons.filter((r) => !(r._tag === "Fail" && r.error === cut));
    return rest.length === 0 ? succeeded(undefined) : failed(fromReasons(rest));
  } finally {
    fiber.cut = outer;
  }
}

function* armRun(prompt: Prompt, segment: Segment, arm: unknown): Run {
  const resume = (value: unknown): Instruction => new Restore(prompt, segment, value, false);
  let out: unknown;
  try {
    out = yield apply(arm, resume);
  } catch (thrown) {
    if (!segment.u) {
      try {
        yield new Restore(prompt, segment, undefined, true);
      } catch {
        // the failure of the arm is what the handler ends with
      }
    }
    throw thrown;
  }
  if (!segment.u) yield new Restore(prompt, segment, undefined, true);
  return out;
}

/** The frame the body of a handler starts at: how its end, whichever, makes the handler's value. */
function* bodyRun(
  prompt: Prompt,
  body: () => unknown,
  ret: ((value: unknown) => unknown) | undefined,
  errors: ((error: unknown, unhandled: () => never) => (() => unknown) | undefined) | undefined,
): Run {
  let value: unknown;
  const fiber = prompt.f;
  try {
    value = yield body();
  } catch (thrown) {
    fiber.mask = prompt.m;
    const cause = causeOf(thrown);
    if (hasRealDie(cause)) {
      if (errors === undefined) {
        const cleaned = stripSignals(cause);
        if (cleaned !== cause) return raise(cleaned);
        throw thrown;
      }
    } else {
      const signal = signalOf(cause, prompt.t);
      if (signal !== undefined) {
        if (signal.discontinue) return undefined;
        if (signal.arm !== undefined) return new Under(prompt.c, signal.arm);
        return raise(signal.cause ?? cause);
      }
      if (errors === undefined || unwinds(cause)) throw thrown;
    }
    return new Under(prompt.c, () => recovered(cause, errors));
  }
  fiber.mask = prompt.m;
  if (ret === undefined) return value;
  return new Under(prompt.c, () => ret(value));
}

/**
 * A failure in a fiber asked to stop while it is interruptible skips the
 * handler that caught it: its typed failures dropped, the interruption added.
 * Each recovery calls it; what must run whatever happens does not.
 */
export const skipHandler = (fiber: Fiber, cause: Cause): void => {
  if (fiber._q === 0 || fiber.mask !== 0) return;
  return raise(withInterruption(fromReasons(cause.reasons.filter((r) => !isFail(r))), interrupt(fiber._q)));
};

/**
 * What a `try` does with a cause: a defect turns the failures into defects, the
 * first failure goes to the arm that matches, and otherwise the cause goes on.
 * Deferred selectors retain `unhandled` to rethrow this exact cause after guards.
 */
const recovered = (cause: Cause, handler: (error: unknown, unhandled: () => never) => (() => unknown) | undefined): unknown => {
  skipHandler(currentFiber(), cause);
  if (hasRealDie(cause)) return raise(elect(cause));
  if (unwinds(cause)) return raise(cause);
  for (const r of cause.reasons) {
    if (r._tag === "Fail") {
      const handled = handler(r.error, () => raise(cause));
      if (handled !== undefined) return handled();
      break;
    }
  }
  return raise(cause);
};

/** `try body with arms`, in a generator. */
export function* tryWith(body: () => unknown, handler: (error: unknown, unhandled: () => never) => (() => unknown) | undefined): Run {
  let value: unknown;
  try {
    value = yield body();
  } catch (thrown) {
    return recovered(causeOf(thrown), handler);
  }
  return value;
}

/** `try body with arms` in a stage that runs at once: `body` runs on the stack. */
export const trySync = (body: () => unknown, handler: (error: unknown, unhandled: () => never) => (() => unknown) | undefined): unknown => {
  try {
    return body();
  } catch (thrown) {
    return runIn(recovered(causeOf(thrown), handler));
  }
};

/** An arm of `installs` as the implementation of its operation. */
const armOf = (prompt: Prompt, [, arm, kind, dicts, arity]: OpInstall): unknown => {
  const token = prompt.t;
  const called = (given: ReadonlyArray<unknown>, args: ReadonlyArray<unknown>): unknown =>
    applyAll(dictsApplied(arm, given), args);
  if (kind === "control") {
    return collected(dicts, arity, (given, args) => new Control(prompt, called(given, args)));
  }
  if (kind === "abort") {
    return collected(dicts, arity, (given, args) => {
      const f = currentFiber();
      const id = bridgeHooks.identity;
      if (f !== prompt.f && (!id || id(f) !== id(prompt.f))) wrongFiber("an `abort`");
      const ctx = evidenced(prompt.c, currentCtx().stageOwner);
      return raise(fail(new Signal(token, () => new Under(ctx, () => called(given, args)), undefined, false)));
    });
  }
  const call = kind === "record" ? recordCall : tailCall;
  return collected(dicts, arity, (given, args) => call(prompt, () => called(given, args)));
};

/**
 * The handler of `installs` around `body`: `ret` makes its value of the body's,
 * and `errors` handles the body's typed errors as the arms of a `try` do; their
 * values are the handler's.
 */
export const handle = (
  installs: ReadonlyArray<Install>,
  body: () => unknown,
  ret: ((value: unknown) => unknown) | undefined,
  errors: ((error: unknown, unhandled: () => never) => (() => unknown) | undefined) | undefined,
): Under => {
  const ctx = currentCtx();
  const prompt = makePrompt(currentFiber(), ctx);
  let inner = ctx;
  for (const [tag, operations] of installs) {
    const impl = Object.fromEntries<unknown>(operations.map((op) => [op[0], armOf(prompt, op)]));
    partialImplementations.add(impl);
    inner = extend(inner, tag, impl);
  }
  return new Under(inner, () => bodyRun(prompt, body, ret, errors), prompt);
};

/**
 * A service a layer built, in effect as a handler: each of its operations is
 * a `tail` arm, which runs with the evidence of the place of the `provide`, as
 * the arms of `provide S impl` do (docs/formal/runtime.md §3.5).
 */
class Served implements ServedLike {
  readonly [SERVED] = true as const;
  declare private readonly p: Prompt;
  declare readonly impl: unknown;
  constructor(prompt: Prompt, impl: unknown) {
    this.p = prompt;
    this.impl = impl;
  }
  call(name: string, given: ReadonlyArray<unknown>, args: ReadonlyArray<unknown>): unknown {
    return tailCall(this.p, () => invoke(this.impl, name, given, args));
  }
}

/** The implementation of `tag` in the evidence, whether a layer or a record gave it. */
export const implementation = (tag: object): unknown => {
  const impl = lookup(tag);
  return isServed(impl) ? impl.impl : impl;
};

/** `body` under the handlers of `services` on top of `ctx`; their operations run with the evidence here. */
export const serving = (ctx: Ctx, services: ReadonlyArray<readonly [tag: object, impl: unknown]>, body: () => unknown): Under => {
  const prompt = makePrompt(currentFiber(), currentCtx());
  const inner = services.reduce((c: Ctx, [tag, impl]) => extend(c, tag, new Served(prompt, impl)), ctx);
  return new Under(inner, () => bodyRun(prompt, body, undefined, undefined), prompt);
};
