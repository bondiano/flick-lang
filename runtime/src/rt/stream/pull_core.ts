// Minimal pull/stream core types and `runWith` so lightweight stream pipelines
// avoid parsing the full channel/sink/broadcast helpers in `pull.ts`.
import { type Option, none, some } from "../../core/data.ts";
import { type Cause, causeOf, raise } from "../cause.ts";
import {
  Instruction,
  type Run,
  asExit,
  atMask,
  currentFiber,
  currentOwner,
  exitOf,
  isRun,
  raiseOf,
} from "../fiber.ts";
import { Owner, close } from "../owner.ts";
import type { Queue } from "../effect/Queue.ts";

export const DEFAULT_CHUNK_SIZE = 4096;

/** Normal completion of a pull, carrying the channel's done value. */
export class Done {
  declare readonly value: unknown;
  constructor(value: unknown) {
    this.value = value;
  }
}

export const DONE_UNIT: Done = /*#__PURE__*/ new Done(undefined);

export const doneOf = (value: unknown): Done => (value === undefined ? DONE_UNIT : new Done(value));
export const isDone = (value: unknown): value is Done => value instanceof Done;

/** Whether a pull or callback returned a driver step instead of a ready value. */
export const isStep = (value: unknown): value is Run | Instruction => isRun(value) || value instanceof Instruction;

/** A pull gives the next element, a `Done`, or a `Run`/`Instruction` resolving to one; failures throw `Raise`. */
export type Pull = () => unknown;

export const haltPull: Pull = () => DONE_UNIT;

export const failPull =
  (cause: Cause): Pull =>
  () =>
    raise(cause);

/** A channel turns an upstream pull and scope into its own pull. */
export class Channel {
  declare readonly transform: (upstream: Pull, scope: Owner) => Pull;
  constructor(transform: (upstream: Pull, scope: Owner) => Pull) {
    this.transform = transform;
  }
}

/** Linear pipeline metadata used by full-stream runners (`runFold`, etc.) to avoid intermediate chunk arrays and per-element generator wrappers. */
export type StreamPlan =
  | { readonly kind: "range"; readonly lo: number; readonly hi: number }
  | { readonly kind: "array"; readonly xs: ReadonlyArray<unknown> }
  | { readonly kind: "queue"; readonly q: Queue }
  | { readonly kind: "map"; readonly src: RtStream; readonly f: (a: unknown) => unknown }
  | { readonly kind: "filter"; readonly p: (a: unknown) => boolean; readonly src: RtStream }
  | { readonly kind: "mapEffect"; readonly src: RtStream; readonly f: (a: unknown) => unknown };

/** A stream is a channel of non-empty JS arrays ended with `undefined`. */
export class RtStream {
  declare readonly ch: Channel;
  declare readonly plan: StreamPlan | undefined;
  constructor(ch: Channel, plan?: StreamPlan) {
    this.ch = ch;
    this.plan = plan;
  }
}

export const isRtStream = (value: unknown): value is RtStream => value instanceof RtStream;

export const channelOf = (value: unknown): Channel => {
  if (value instanceof Channel) return value;
  throw new TypeError("not a channel of this runtime");
};

export const streamOf = (value: unknown): RtStream => {
  if (value instanceof RtStream) return value;
  throw new TypeError("not a stream of this runtime");
};

export const asChunk = (value: unknown): ReadonlyArray<unknown> =>
  Array.isArray(value) ? value : [];

export const asNumber = (value: unknown): number => {
  if (typeof value === "number") return value;
  throw new TypeError("expected number");
};

export const asOption = (value: unknown): Option<unknown> => {
  if (typeof value === "object" && value !== null) {
    const t: unknown = Reflect.get(value, "_tag");
    if (t === "Some") return some(Reflect.get(value, "value"));
    if (t === "None") return none;
  }
  throw new TypeError("expected Option");
};

export const fromTransform = (transform: (upstream: Pull, scope: Owner) => Pull): Channel =>
  new Channel((upstream, scope) => {
    try {
      return transform(upstream, scope);
    } catch (thrown) {
      return failPull(causeOf(thrown));
    }
  });

export const transformPull = (self: Channel, f: (pull: Pull, scope: Owner) => Pull): Channel =>
  fromTransform((upstream, scope) => f(self.transform(upstream, scope), scope));

export const fromPull = (f: () => Pull): Channel => fromTransform(() => f());

export const toPullScoped = (self: Channel, scope: Owner): Pull => self.transform(haltPull, scope);

function* runBody(
  self: Channel,
  scope: Owner,
  body: (pull: Pull) => unknown,
  onHalt: ((done: unknown) => unknown) | undefined,
): Run {
  const pull = self.transform(haltPull, scope);
  const res = body(pull);
  const value = isStep(res) ? yield res : res;
  if (value instanceof Done) {
    return onHalt === undefined ? value.value : onHalt(value.value);
  }
  return value;
}

/** Runs `self` in a fresh scope closed with how the run ended; lexical owner is preserved. */
export function* runWith(
  self: Channel,
  body: (pull: Pull) => unknown,
  onHalt?: (done: unknown) => unknown,
): Run {
  const fiber = currentFiber();
  const depth = fiber.mask;
  const scope = new Owner(currentOwner()?.defects);
  fiber.mask = depth + 1;
  try {
    const exit = asExit(yield exitOf(() => atMask(depth, () => runBody(self, scope, body, onHalt))));
    const closed = close(scope, exit);
    return raiseOf(isRun(closed) ? asExit(yield closed) : closed);
  } finally {
    fiber.mask = depth;
  }
}
