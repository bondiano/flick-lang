/* oxlint-disable require-yield, unicorn/consistent-function-scoping, typescript/no-unsafe-type-assertion -- generators that return a call are what the compiler emits */
// Owners of the kernel of `effect = "rt"`: the phases C0–C6 of closing.
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  type Failure,
  raise,
  type Run,
  acquireRelease,
  addFinalizer,
  addFinalizerExit,
  asExit,
  awaitFiber,
  bracket,
  currentCtx,
  die,
  exitOf,
  fail,
  fiberJoin,
  fiberSpawn,
  foreignAsync,
  ownedExits,
  runIn,
  scopeCurrent,
  scopeRun,
  type OwnedExits,
  type Owner,
  uninterruptible,
  within,
  withOwner,
  yieldNow,
} from "../src/rt/kernel.ts";
import { parallelExits } from "../src/rt/concurrency.ts";
import { root, sleep } from "./rt-support.ts";

const ignoreFailure = (): undefined => undefined;

const logger = (): { seen: Array<string>; say: (line: string) => () => void } => {
  const seen: Array<string> = [];
  return {
    seen,
    say: (line) => () => {
      seen.push(line);
    },
  };
};

test("finalizers run last added first, after the body, each once", async () => {
  const { seen, say } = logger();
  await root(() =>
    scopeRun(function* (): Run {
      yield addFinalizer(say("first added"));
      yield addFinalizer(say("last added"));
      seen.push("body");
      return undefined;
    }),
  );
  assert.deepEqual(seen, ["body", "last added", "first added"]);
});

test("a finalizer sees how the body ended, and a failure of the body still closes", async () => {
  const { seen, say } = logger();
  const exit = await root(() =>
    scopeRun(function* (): Run {
      yield addFinalizerExit((e) => seen.push(e.cause === undefined ? "ok" : "failed"));
      yield addFinalizer(say("released"));
      return raise(fail("typed"));
    }),
  );
  assert.deepEqual(seen, ["released", "failed"]);
  assert.equal(exit.cause?.reasons[0]?._tag, "Fail");
});

test("closing runs the hooks, stops the children, awaits supervisors, settles calls, then finalizers", async () => {
  const { seen, say } = logger();
  await root(() =>
    scopeRun(function* (owner: Owner): Run {
      yield addFinalizer(say("finalizer"));
      owner.onClose(say("hook"));
      fiberSpawn(
        owner,
        function* (): Run {
          yield sleep(1);
          seen.push("supervisor");
          return undefined;
        },
        function* (): Run {
          try {
            yield sleep(1000);
          } finally {
            seen.push("child stopped");
          }
          return undefined;
        },
      );
      yield foreignAsync(() =>
        new Promise((resolve) => {
          setTimeout(() => {
            seen.push("call settled");
            resolve(undefined);
          }, 5);
        }).then(() => undefined),
      );
      yield yieldNow();
      seen.push("body done");
      return undefined;
    }),
  );
  assert.deepEqual(seen, ["call settled", "body done", "hook", "child stopped", "supervisor", "finalizer"]);
});

test("a promise an interrupted call left running is waited for before the finalizers", async () => {
  const { seen, say } = logger();
  await root(() =>
    scopeRun(function* (owner: Owner): Run {
      yield addFinalizer(say("finalizer"));
      fiberSpawn(owner, ignoreFailure, () =>
        foreignAsync(
          () =>
            new Promise((resolve) => {
              setTimeout(() => {
                seen.push("late write");
                resolve(undefined);
              }, 5);
            }),
        ),
      );
      yield yieldNow();
      return undefined;
    }),
  );
  assert.deepEqual(seen, ["late write", "finalizer"]);
});

test("a closed owner refuses a child; a finalizer added once finalizers started runs at once", async () => {
  const { seen, say } = logger();
  let kept: Owner | undefined;
  const refused = await root(function* (): Run {
    yield scopeRun(function* (owner: Owner): Run {
      kept = owner;
      yield addFinalizer(function* (): Run {
        yield addFinalizer(say("late"));
        seen.push("first");
        return undefined;
      });
      return undefined;
    });
    if (kept === undefined) return undefined;
    return fiberSpawn(kept, ignoreFailure, () => undefined);
  });
  assert.deepEqual(seen, ["late", "first"]);
  assert.equal(refused.cause?.reasons[0]?._tag, "Die");
});

test("a child's finalizer goes on the stack while the owner closes, and runs after it", async () => {
  const { seen, say } = logger();
  await root(() =>
    scopeRun(function* (owner: Owner): Run {
      fiberSpawn(owner, ignoreFailure, () =>
        uninterruptible(function* (): Run {
          yield sleep(5);
          yield addFinalizer(say("close late"));
          seen.push("child uses late");
          yield sleep(1);
          seen.push("child done");
          return undefined;
        }),
      );
      yield yieldNow();
      seen.push("body done");
      return undefined;
    }),
  );
  assert.deepEqual(seen, ["body done", "child uses late", "child done", "close late"]);
});

test("a child's failure goes to its supervisor, and a supervisor's failure to the root's sink", async () => {
  const seen: Array<unknown> = [];
  const exits = await root(() =>
    ownedExits(function* (owner: Owner): Run {
      fiberSpawn(
        owner,
        (failure: Failure) => {
          seen.push(failure.cause.reasons[0]?._tag);
          return raise(die("supervisor died"));
        },
        () => {
          return raise(fail("child"));
        },
      );
      yield yieldNow();
      yield yieldNow();
      return "body";
    }),
  );
  const { exit, cleanup, defects } = exits.value as OwnedExits;
  assert.deepEqual(seen, ["Fail"]);
  assert.equal(exit.value, "body");
  assert.equal(cleanup.cause, undefined);
  assert.equal(defects[0]?.reasons[0]?._tag, "Die");
});

test("join gives the child's value or its failure; a stopped child reports a shutdown", async () => {
  const shut: Array<boolean> = [];
  const exit = await root(() =>
    scopeRun(function* (owner: Owner): Run {
      const good = fiberSpawn(owner, ignoreFailure, () => 7);
      const bad = fiberSpawn(owner, ignoreFailure, () => {
        return raise(fail("no"));
      });
      fiberSpawn(
        owner,
        (failure: Failure) => {
          shut.push(failure.shutdown);
        },
        () => sleep(1000),
      );
      const a: unknown = yield fiberJoin(good);
      const b = asExit(yield exitOf(() => fiberJoin(bad)));
      return [a, b.cause?.reasons[0]?._tag];
    }),
  );
  assert.deepEqual(exit.value, [7, "Fail"]);
  assert.deepEqual(shut, [true]);
});

test("a call that starts as the last one settles is waited for before the finalizers", async () => {
  // the close sees no call left some turns after the last one settled
  for (let turns = 0; turns < 16; turns++) {
    const { seen, say } = logger();
    // oxlint-disable-next-line no-await-in-loop -- one close at a time
    await root(() =>
      scopeRun(function* (owner: Owner): Run {
        yield addFinalizer(say("finalizer"));
        const first = new Promise((resolve) => setTimeout(resolve, 1));
        owner.track(first);
        void first.then(async () => {
          // oxlint-disable-next-line no-await-in-loop -- each await is one turn
          for (let turn = 0; turn < turns; turn++) await Promise.resolve();
          if (owner.finalizing) return;
          owner.track(new Promise((resolve) => setTimeout(resolve, 2)).then(say("settled")));
          seen.push("started");
        });
        return undefined;
      }),
    );
    const all = seen.includes("started") ? ["started", "settled", "finalizer"] : ["finalizer"];
    assert.deepEqual(seen, all, `after ${turns} turns`);
  }
});

test("the failures of hooks and finalizers join the body's: hooks and body by combine, finalizers by concat", async () => {
  const exit = await root(() =>
    scopeRun(function* (owner: Owner): Run {
      owner.onClose(() => {
        return raise(die("hook"));
      });
      yield addFinalizer(() => {
        return raise(die("same"));
      });
      yield addFinalizer(() => {
        return raise(die("same"));
      });
      return raise(fail("body"));
    }),
  );
  assert.deepEqual(
    exit.cause?.reasons.map((r) => r._tag),
    ["Fail", "Die", "Die"],
  );
});

test("an outer region takes what `within` acquires, and `Scope.current` names the owner", async () => {
  const { seen, say } = logger();
  await root(() =>
    scopeRun(function* (outer: Owner): Run {
      yield scopeRun(function* (): Run {
        yield within(outer, () => addFinalizer(say("outer's")));
        yield addFinalizer(say("inner's"));
        assert.notEqual(scopeCurrent(), outer);
        return undefined;
      });
      seen.push("inner closed");
      return undefined;
    }),
  );
  assert.deepEqual(seen, ["inner's", "inner closed", "outer's"]);
});

test("acquisition and release are masked; bracket elects a defect beside a failure", async () => {
  const { seen } = logger();
  const exit = await root(() =>
    scopeRun(function* (): Run {
      const r: unknown = yield acquireRelease(
        () => "res",
        (res) => {
          seen.push(`release ${String(res)}`);
        },
      );
      seen.push(`use ${String(r)}`);
      return yield bracket(
        () => "b",
        () => {
          return raise(fail("used"));
        },
        () => {
          return raise(die("released"));
        },
      );
    }),
  );
  assert.deepEqual(seen, ["use res", "release res"]);
  assert.deepEqual(
    exit.cause?.reasons.map((r) => r._tag),
    ["Die", "Die"],
  );
});

test("an interruption of the body closes the owner, and is delivered again on leaving", async () => {
  const { seen, say } = logger();
  function* body(): Run {
    const child = fiberSpawn(
      scopeCurrent() as Owner,
      ignoreFailure,
      () =>
        scopeRun(function* (): Run {
          yield addFinalizer(say("closed"));
          yield sleep(1000);
          return undefined;
        }),
    );
    yield yieldNow();
    child.fiber.interrupt(1);
    const exit = asExit(yield awaitFiber(child.fiber));
    return exit.cause?.reasons.map((r) => r._tag);
  }
  const exit = await root(() => withOwner(body));
  assert.deepEqual(exit.value, ["Interrupt"]);
  assert.deepEqual(seen, ["closed"]);
  assert.ok(currentCtx() !== undefined);
});

test("a child interrupted before it ran reaches its first wait, and its cleanup runs", async () => {
  const { seen, say } = logger();
  const waits = (name: string) => (): Run =>
    scopeRun(function* (): Run {
      yield addFinalizer(say(`${name} closed`));
      seen.push(name);
      yield sleep(1000);
      seen.push("not reached");
      return undefined;
    });
  await root(() =>
    withOwner(() => {
      const child = fiberSpawn(scopeCurrent() as Owner, ignoreFailure, waits("interrupted"));
      child.fiber.interrupt(1);
      return awaitFiber(child.fiber);
    }),
  );
  await root(() => withOwner(() => void fiberSpawn(scopeCurrent() as Owner, ignoreFailure, waits("left"))));
  assert.deepEqual(seen, ["interrupted", "interrupted closed", "left", "left closed"]);
});

test("a child that never waits is interrupted after it ran long", async () => {
  function* busy(): Run {
    for (;;) yield 0;
  }
  const exit = await root(() =>
    withOwner(() => {
      const child = fiberSpawn(scopeCurrent() as Owner, ignoreFailure, busy);
      child.fiber.interrupt(1);
      return awaitFiber(child.fiber);
    }),
  );
  assert.deepEqual(asExit(exit.value).cause?.reasons.map((r) => r._tag), ["Interrupt"]);
});

test("a stage that runs at once waits for branches that close scopes", async () => {
  const { seen, say } = logger();
  const exit = await root(() =>
    runIn(
      parallelExits([
        () =>
          scopeRun(function* (): Run {
            yield addFinalizer(say("released"));
            return 1;
          }),
      ]),
    ),
  );
  assert.equal(exit.cause, undefined);
  assert.deepEqual(seen, ["released"]);
});

test("an exception in an async failure mapper is a fiber defect", async () => {
  const broken = new Error("mapper failed");
  const exit = await Promise.race([
    root(() => foreignAsync(() => Promise.reject(new Error("read failed")), () => { throw broken; })),
    new Promise<never>((_resolve, reject) => setTimeout(() => reject(new Error("fiber did not settle")), 200)),
  ]);
  assert.deepEqual(exit.cause?.reasons, [{ _tag: "Die", defect: broken }]);
});
