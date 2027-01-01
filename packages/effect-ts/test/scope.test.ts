import assert from "node:assert/strict";
import { test } from "node:test";

import { Cause, Deferred, Effect, Exit, Fiber } from "effect";

import { type Owner, acquireRelease, bracket, fiberSpawn, foreignAsync, scope } from "../src/index.ts";
import { causeOf, errorsOf } from "./support.ts";
import * as FiberHandle from "../src/effect/FiberHandle.ts";
import * as FiberMap from "../src/effect/FiberMap.ts";
import { flickMake, flickRun } from "../src/effect/FiberSet.ts";
import { inside } from "../src/owner.ts";

const quiet = () => Effect.void;

test("a group made by a closing hook runs until its own closing hook", async () => {
  const log: Array<string> = [];
  await Effect.runPromise(scope((owner) => Effect.gen(function* () {
    yield* resource(log, "file");
    yield* owner.onClose(() => inside(owner, Effect.gen(function* () {
      const group = yield* flickMake<never, never>();
      yield* flickRun({ propagateInterruption: false, startImmediately: true })(
        Effect.ensuring(
          Effect.andThen(Effect.sync(() => log.push("started")), Effect.never),
          Effect.sync(() => log.push("stopped")),
        ),
      )(group);
    })));
  })));
  assert.deepEqual(log, ["acquire file", "started", "stopped", "release file"]);
});

test("a group made in a finalizer gives a stopped fiber and lets the finalizer go on", async () => {
  const options = { onlyIfMissing: false, propagateInterruption: false, startImmediately: true };
  const log: Array<string> = [];
  const task = Effect.sync(() => log.push("ran"));
  const groups = [
    Effect.flatMap(flickMake<number, never>(), flickRun(options)(task)),
    Effect.flatMap(FiberMap.flickMake<string, number, never>(), FiberMap.flickRun(options)("key")(task)),
    Effect.flatMap(FiberHandle.flickMake<number, never>(), FiberHandle.flickRun(options)(task)),
  ];
  for (const group of groups) {
    const late = Effect.gen(function* () {
      const { fiber } = yield* group;
      const exit = yield* Fiber.await(fiber);
      log.push(Exit.isFailure(exit) && Cause.hasInterruptsOnly(exit.cause) ? "stopped" : "ended");
    });
    // oxlint-disable-next-line no-await-in-loop -- one close after another
    await Effect.runPromise(scope((owner) => acquireRelease(Effect.void, () => inside(owner, late))));
  }
  assert.deepEqual(log, ["stopped", "stopped", "stopped"]);
});

test("a hook that another fiber adds as the last one ends runs before the children are stopped", async () => {
  // Effect lets another fiber run after 2048 steps: each count puts that at another place of the close
  for (let steps = 1900; steps < 2060; steps++) {
    const log: Array<string> = [];
    const body = (owner: Owner) =>
      Effect.gen(function* () {
        const close = { begun: false };
        yield* fiberSpawn(owner, quiet, Effect.onInterrupt(Effect.never, () => Effect.sync(() => log.push("stopped"))));
        yield* Effect.forkDetach(Effect.gen(function* () {
          while (!close.begun) yield* Effect.yieldNow;
          log.push("added");
          yield* owner.onClose(() => Effect.sync(() => log.push("hook")));
        }));
        yield* owner.onClose(() => Effect.gen(function* () {
          close.begun = true;
          for (let step = 0; step < steps; step++) yield* Effect.sync(() => step);
        }));
        yield* Effect.yieldNow;
      });
    // oxlint-disable-next-line no-await-in-loop -- one close after another
    await Effect.runPromise(scope(body));
    if (log[0] === "added") assert.equal(log[1], "hook", `after ${steps} steps`);
  }
});

const resource = (log: Array<string>, name: string) =>
  acquireRelease(
    Effect.sync(() => {
      log.push(`acquire ${name}`);
      return name;
    }),
    () => Effect.sync(() => log.push(`release ${name}`)),
  );

type Ending = readonly [
  outcome: string,
  end: Effect.Effect<unknown, unknown>,
  check: (exit: Exit.Exit<unknown, unknown>) => boolean,
];

const endings: ReadonlyArray<Ending> = [
  ["success", Effect.succeed(1), Exit.isSuccess],
  ["a typed error", Effect.fail({ _tag: "E" }), (e) => Exit.isFailure(e) && Cause.hasFails(e.cause)],
  ["a defect", Effect.die("boom"), (e) => Exit.isFailure(e) && Cause.hasDies(e.cause)],
  ["interruption", Effect.interrupt, (e) => Exit.isFailure(e) && Cause.hasInterruptsOnly(e.cause)],
];

for (const [outcome, end, check] of endings) {
  test(`a scope releases its resources on ${outcome}`, async () => {
    const log: Array<string> = [];
    const exit = await Effect.runPromiseExit(
      scope(() => Effect.flatMap(resource(log, "file"), () => end)),
    );
    assert.ok(check(exit), String(exit));
    assert.deepEqual(log, ["acquire file", "release file"]);
  });
}

test("a scope releases when the fiber running it is interrupted", async () => {
  const log: Array<string> = [];
  const started = Deferred.makeUnsafe();
  const fiber = Effect.runFork(
    scope(() =>
      Effect.flatMap(resource(log, "file"), () =>
        Effect.andThen(Deferred.succeed(started, undefined), Effect.never),
      ),
    ),
  );
  await Effect.runPromise(Deferred.await(started));
  await Effect.runPromise(Fiber.interrupt(fiber));
  assert.deepEqual(log, ["acquire file", "release file"]);
});

test("resources are released last first, after every child ended", async () => {
  const log: Array<string> = [];
  await Effect.runPromise(
    scope((owner) =>
      Effect.gen(function* () {
        yield* resource(log, "first");
        yield* fiberSpawn(
          owner,
          quiet,
          Effect.onInterrupt(Effect.never, () => Effect.sync(() => log.push("child interrupted"))),
        );
        yield* Effect.yieldNow;
        // registered after the child started: still released after it ended
        yield* resource(log, "second");
      }),
    ),
  );
  assert.deepEqual(log, [
    "acquire first",
    "acquire second",
    "child interrupted",
    "release second",
    "release first",
  ]);
});

test("an uninterruptible child delays the release", async () => {
  const log: Array<string> = [];
  await Effect.runPromise(
    scope((owner) =>
      Effect.gen(function* () {
        yield* resource(log, "file");
        yield* fiberSpawn(
          owner,
          quiet,
          Effect.uninterruptible(
            Effect.andThen(Effect.sleep(30), Effect.sync(() => log.push("child done"))),
          ),
        );
        yield* Effect.yieldNow;
      }),
    ),
  );
  assert.deepEqual(log, ["acquire file", "child done", "release file"]);
});

test("release waits for a foreign promise that ignores interruption", async () => {
  const log: Array<string> = [];
  const call = foreignAsync(
    () =>
      new Promise<void>((resolve) =>
        setTimeout(() => {
          log.push("promise settled");
          resolve();
        }, 30),
      ),
  );
  const fiber = Effect.runFork(
    scope((owner) =>
      Effect.gen(function* () {
        yield* resource(log, "socket");
        yield* fiberSpawn(owner, quiet, call);
        yield* Effect.yieldNow;
        yield* Effect.interrupt;
      }),
    ),
  );
  const exit = await Effect.runPromise(Fiber.await(fiber));
  assert.ok(Cause.hasInterruptsOnly(causeOf(exit)));
  assert.deepEqual(log, ["acquire socket", "promise settled", "release socket"]);
});

test("bracket releases with a typed error of its own", async () => {
  const log: Array<string> = [];
  const exit = await Effect.runPromiseExit(
    bracket(
      Effect.succeed("conn"),
      (c) => Effect.sync(() => log.push(`use ${c}`)),
      () => Effect.fail({ _tag: "CloseError" }),
    ),
  );
  assert.deepEqual(log, ["use conn"]);
  assert.deepEqual(errorsOf(exit), [{ _tag: "CloseError" }]);
});

test("a closing owner admits no new children", async () => {
  const saved: Owner = await Effect.runPromise(scope((owner) => Effect.succeed(owner)));
  const exit = await Effect.runPromiseExit(fiberSpawn(saved, quiet, Effect.void));
  assert.ok(Exit.isFailure(exit) && Cause.hasDies(exit.cause));
});

test("failed closing hooks preserve every failure and complete all shutdown stages", { timeout: 1000 }, async () => {
  const log: Array<string> = [];
  const started = Promise.withResolvers<void>();
  const supervised = Promise.withResolvers<void>();
  const settled = Promise.withResolvers<void>();
  const detachFailure = new Error("detach failed");
  const releaseFailure = new Error("release failed");
  const fiber = Effect.runFork(
    scope((owner) =>
      Effect.gen(function* () {
        yield* acquireRelease(Effect.void, () => Effect.sync(() => log.push("released last")));
        yield* acquireRelease(Effect.void, () =>
          Effect.andThen(Effect.sync(() => log.push("release failed")), Effect.die(releaseFailure)),
        );
        yield* owner.onClose(() => {
          log.push("detach failed");
          throw detachFailure;
        });
        yield* owner.onClose(() => Effect.andThen(Effect.sync(() => log.push("next hook")), Effect.fail("next hook failed")));
        yield* fiberSpawn(
          owner,
          () =>
            Effect.sync(() => {
              log.push("supervised");
              supervised.resolve();
            }),
          Effect.onInterrupt(
            foreignAsync(() => {
              started.resolve();
              return settled.promise.then(() => void log.push("foreign settled"));
            }),
            () => Effect.sync(() => log.push("interrupted")),
          ),
        );
        yield* Effect.promise(() => started.promise);
        return yield* Effect.fail("body failed");
      }),
    ),
  );
  try {
    await supervised.promise;
    assert.deepEqual(log, ["detach failed", "next hook", "interrupted", "supervised"]);
    settled.resolve();
    const exit = await Effect.runPromise(Fiber.await(fiber));
    assert.deepEqual(errorsOf(exit), ["body failed", "next hook failed"]);
    assert.deepEqual(
      causeOf(exit).reasons.filter(Cause.isDieReason).map((reason) => reason.defect),
      [detachFailure, releaseFailure],
    );
    assert.deepEqual(log, [
      "detach failed",
      "next hook",
      "interrupted",
      "supervised",
      "foreign settled",
      "release failed",
      "released last",
    ]);
  } finally {
    settled.resolve();
    await Effect.runPromise(Fiber.interrupt(fiber));
  }
});

test("a closing hook a supervisor adds while its owner closes runs before the finalizers", async () => {
  const order: Array<string> = [];
  await Effect.runPromise(
    scope((owner) =>
      Effect.gen(function* () {
        yield* acquireRelease(Effect.void, () => Effect.sync(() => order.push("finalizer")));
        const supervisor = () =>
          owner.onClose(() => Effect.sync(() => order.push("hook")));
        yield* fiberSpawn(owner, supervisor, Effect.never);
      }),
    ),
  );
  assert.deepEqual(order, ["hook", "finalizer"]);
});

test("a call that starts as the last one settles is waited for before the finalizers", async () => {
  // the close sees no call left some turns after the last one settled
  for (let turns = 0; turns < 24; turns++) {
    const seen: Array<string> = [];
    // oxlint-disable-next-line no-await-in-loop -- one close after another
    await Effect.runPromise(
      scope((owner) =>
        Effect.gen(function* () {
          yield* acquireRelease(Effect.void, () => Effect.sync(() => seen.push("finalizer")));
          const first = new Promise((resolve) => setTimeout(resolve, 1));
          owner.track(first);
          void first.then(async () => {
            // oxlint-disable-next-line no-await-in-loop -- each await is one turn
            for (let turn = 0; turn < turns; turn++) await Promise.resolve();
            if (owner.finalizing) return;
            owner.track(new Promise((resolve) => setTimeout(resolve, 2)).then(() => seen.push("settled")));
            seen.push("started");
          });
        }),
      ),
    );
    const all = seen.includes("started") ? ["started", "settled", "finalizer"] : ["finalizer"];
    assert.deepEqual(seen, all, `after ${turns} turns`);
  }
});

test("a closing hook added while foreign calls settle runs before the finalizers", async () => {
  const order: Array<string> = [];
  await Effect.runPromise(
    scope((owner) =>
      Effect.gen(function* () {
        yield* acquireRelease(Effect.void, () => Effect.sync(() => order.push("finalizer")));
        // the call settles after C3, while the closing waits for it (C4)
        const call = new Promise<void>((resolve) => setTimeout(resolve, 10)).then(() => {
          Effect.runSync(owner.onClose(() => Effect.sync(() => order.push("hook"))));
        });
        owner.track(call);
      }),
    ),
  );
  assert.deepEqual(order, ["hook", "finalizer"]);
});
