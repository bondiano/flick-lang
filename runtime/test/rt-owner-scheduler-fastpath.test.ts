// Tests for #1078: empty-owner fast path, Fin-Now/spawn/Arena semantics, trace
// C0-C6 events, and scheduler fairness + wall/CPU ratio under yieldNow.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { readFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { performance } from "node:perf_hooks";
import { test } from "node:test";
import { succeeded } from "../src/rt/cause.ts";
import { type Exit } from "../src/rt/cause.ts";
import { type Run, Suspend, awaitFiber, currentCtx, currentFiber, fork, yieldNow } from "../src/rt/fiber.ts";
import { arenaMake } from "../src/rt/arena-owner.ts";
import {
  Owner,
  addFinalizerExit,
  close,
  fiberSpawn,
  inside,
  scopeRun,
} from "../src/rt/owner.ts";

const runRoot = (task: () => unknown): Promise<unknown> =>
  new Promise<unknown>((resolve, reject) => {
    const f = fork(task, currentCtx());
    f.observe((exit) => {
      if (exit.cause === undefined) resolve(exit.value);
      else reject(new Error(`fiber failed: ${JSON.stringify(exit.cause)}`));
    });
  });

test("empty-owner fast path preserves spawn refusal, Fin-Now, and Arena.make refusal", async () => {
  let captured: Owner | undefined;
  const result = await runRoot(() =>
    scopeRun((owner) => {
      captured = owner;
      return 42;
    }),
  );
  assert.equal(result, 42);
  assert.ok(captured !== undefined);
  const closedOwner = captured;

  // 1. Spawn into closed owner is refused
  assert.throws(
    () => {
      fiberSpawn(closedOwner, () => undefined, () => undefined);
    },
    /closing|closed/i,
  );

  // 2. Finalizer added after close runs immediately with the scope's exit (Fin-Now)
  let seenExit: Exit | undefined;
  await runRoot(function* (): Run {
    yield inside(closedOwner, () =>
      addFinalizerExit((exit) => {
        seenExit = exit;
        return undefined;
      }),
    );
    return undefined;
  });
  assert.ok(seenExit !== undefined);
  assert.equal(seenExit.cause, undefined);
  assert.equal(seenExit.value, 42);

  // 3. Arena.make into closed owner fails without needing a WeakMap write at close time
  await assert.rejects(
    runRoot(function* (): Run {
      yield inside(closedOwner, () => arenaMake());
      return undefined;
    }),
  );

  // 4. Direct close on an empty Owner also retires arenas
  const manual = new Owner([]);
  const closed = close(manual, succeeded("done"));
  assert.ok(!(closed instanceof Object && "next" in closed), "empty owner close returns Exit directly without a generator");
  await assert.rejects(
    runRoot(function* (): Run {
      yield inside(manual, () => arenaMake());
      return undefined;
    }),
  );
});

test("empty scope writes open and phases C0-C6 in order when FLICK_TRACE is set", () => {
  const dir = mkdtempSync(join(tmpdir(), "flick-trace-1078-"));
  const tracePath = join(dir, "trace.jsonl");
  try {
    const script = `
      import { fork, currentCtx } from "./dist/rt/fiber.js";
      import { scopeRun } from "./dist/rt/owner.js";
      await new Promise((resolve, reject) => {
        const f = fork(() => scopeRun(() => 7), currentCtx());
        f.observe((exit) => exit.cause === undefined ? resolve(exit.value) : reject(new Error(String(exit.cause))));
      });
    `;
    const res = spawnSync(process.execPath, ["--input-type=module", "-e", script], {
      cwd: new URL("..", import.meta.url).pathname,
      env: { ...process.env, FLICK_TRACE: tracePath },
      encoding: "utf8",
    });
    assert.equal(res.status, 0, res.stderr);
    const traceText = readFileSync(tracePath, "utf8");
    const events: Array<{ e: unknown; k?: unknown; c?: unknown }> = traceText
      .trim()
      .split("\n")
      .filter((l) => l.startsWith("{"))
      .map((l): { e: unknown; k?: unknown; c?: unknown } => {
        const parsed: unknown = JSON.parse(l);
        if (typeof parsed === "object" && parsed !== null) {
          return {
            e: Reflect.get(parsed, "e"),
            k: Reflect.get(parsed, "k"),
            c: Reflect.get(parsed, "c"),
          };
        }
        return { e: undefined };
      });
    const opened = events.find((ev) => ev.e === "open" && ev.k === "scope");
    assert.ok(opened !== undefined, `expected scope open event in trace: ${traceText}`);
    const phases = events.filter((ev) => ev.e === "phase").map((ev) => ev.c);
    assert.deepEqual(phases, ["C0", "C1", "C2", "C3", "C4", "C5", "C6"]);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("a yielding fiber lets a 10ms timer and file read complete within 50ms", async () => {
  let timerDoneAt = -1;
  let ioDoneAt = -1;
  const started = performance.now();

  const timer = new Promise<void>((resolve) => {
    setTimeout(() => {
      timerDoneAt = performance.now() - started;
      resolve();
    }, 10);
  });
  const io = readFile(new URL("../package.json", import.meta.url), "utf8").then((text) => {
    assert.ok(text.includes("@flick-lang/runtime"));
    ioDoneAt = performance.now() - started;
  });

  await runRoot(function* (): Run {
    while (performance.now() - started < 50) {
      yield yieldNow();
    }
    return undefined;
  });
  const loopEndedAt = performance.now() - started;
  await Promise.all([timer, io]);

  assert.ok(timerDoneAt >= 0 && timerDoneAt < loopEndedAt, `timer finished at ${timerDoneAt}ms, loop ended at ${loopEndedAt}ms`);
  assert.ok(ioDoneAt >= 0 && ioDoneAt < loopEndedAt, `file read finished at ${ioDoneAt}ms, loop ended at ${loopEndedAt}ms`);
});

test("100,000 yieldNow steps in one fiber take at most twice their CPU time in wall time", async () => {
  // Warm up
  await runRoot(function* (): Run {
    for (let i = 0; i < 5_000; i++) yield yieldNow();
    return undefined;
  });

  const cpuBefore = process.cpuUsage();
  const wallBefore = performance.now();
  await runRoot(function* (): Run {
    for (let i = 0; i < 100_000; i++) yield yieldNow();
    return undefined;
  });
  const wallMs = performance.now() - wallBefore;
  const cpuDiff = process.cpuUsage(cpuBefore);
  const cpuMs = (cpuDiff.user + cpuDiff.system) / 1000;

  assert.ok(
    wallMs <= Math.max(cpuMs * 2, cpuMs + 10),
    `100k yieldNow wall=${wallMs.toFixed(2)}ms exceeded 2x cpu=${cpuMs.toFixed(2)}ms`,
  );
});

test("reused waitSlot ignores a stale resolve from a cancelled wait and recovers from sync throw", async () => {
  let staleResolve: ((v: unknown) => void) | undefined;
  let cancelCount = 0;
  let secondWaitResult: unknown;

  await runRoot(function* (): Run {
    const child = fork(
      () =>
        scopeRun(function* (): Run {
          addFinalizerExit(() =>
            new Suspend((resolve) => {
              // Stale resolve from the cancelled wait fires while the cleanup wait is active.
              staleResolve?.("stale");
              setTimeout(() => {
                resolve("fresh");
              }, 5);
            }),
          );
          addFinalizerExit(() => {
            // Confirm a second wait in a finalizer completes cleanly with its own value.
            return (function* (): Run {
              secondWaitResult = yield new Suspend((resolve) => {
                staleResolve?.("stale");
                setTimeout(() => resolve("fresh"), 5);
              });
              return undefined;
            })();
          });
          yield new Suspend((resolve) => {
            staleResolve = resolve;
            return () => {
              cancelCount++;
            };
          });
          return undefined;
        }),
      currentCtx(),
    );
    yield yieldNow();
    child.interrupt(currentFiber().id);
    yield awaitFiber(child);
    return undefined;
  });

  assert.equal(cancelCount, 1);
  assert.equal(secondWaitResult, "fresh");

  // A synchronous throw from Suspend's start leaves the fiber clean for subsequent waits.
  const recovered = await runRoot(function* (): Run {
    let caught = "";
    try {
      yield new Suspend(() => {
        throw new Error("boom-in-start");
      });
    } catch (err) {
      caught = err instanceof Error ? err.message : String(err);
    }
    const next = yield new Suspend((resolve) => {
      setTimeout(() => resolve(`${caught}:ok`), 2);
    });
    return next;
  });
  assert.equal(recovered, "boom-in-start:ok");
});
