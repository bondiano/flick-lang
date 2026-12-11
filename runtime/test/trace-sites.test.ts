import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

// The trace is read from FLICK_TRACE when the runtime loads: a process of its own.
test("a finalizer names its binding and, when Flick code passed the owner evidence, that line", () => {
  const dir = mkdtempSync(join(tmpdir(), "flick-trace-sites-"));
  const tracePath = join(dir, "trace.jsonl");
  try {
    // `flick` stands for compiled Flick code: its frames name a .fl file, as a source map does
    const script = `
      import { fork, currentCtx, currentFiber, withOwnerEvidence } from "./dist/rt/fiber.js";
      import { acquireRelease, scopeRun } from "./dist/rt/owner.js";
      import { flickAddFinalizer } from "./dist/rt/effect/Scope.js";
      import { installTraceSites } from "./dist/rt/trace_sites.js";
      installTraceSites(currentFiber);
      const flick = eval("(owner, thunk) => withOwnerEvidence(owner, thunk)\\n//# sourceURL=/app/src/main.fl");
      const same = await new Promise((resolve, reject) => {
        const f = fork(() => scopeRun(function* (owner) {
          const plain = yield withOwnerEvidence(owner, () => currentCtx());
          yield withOwnerEvidence(owner, () => flickAddFinalizer(() => undefined));
          yield flick(owner, () => acquireRelease(() => 1, () => undefined));
          // noting the site changes nothing a program sees: the call keeps its context
          return plain === (yield flick(owner, () => currentCtx()));
        }), currentCtx());
        f.observe((exit) => exit.cause === undefined ? resolve(exit.value) : reject(new Error(String(exit.cause))));
      });
      process.stdout.write(String(same));
    `;
    const res = spawnSync(process.execPath, ["--input-type=module", "-e", script], {
      cwd: new URL("..", import.meta.url).pathname,
      env: { ...process.env, FLICK_TRACE: tracePath },
      encoding: "utf8",
    });
    assert.equal(res.status, 0, res.stderr);
    assert.equal(res.stdout, "true", "a traced call keeps the context of an untraced one");
    const added = readFileSync(tracePath, "utf8")
      .trim()
      .split("\n")
      .map((line): unknown => JSON.parse(line))
      .filter((e) => typeof e === "object" && e !== null && Reflect.get(e, "e") === "fin");
    assert.deepEqual(added, [
      { e: "fin", o: 1, i: 1, api: "add_finalizer" },
      { e: "fin", o: 1, i: 2, api: "acquire_release", at: "/app/src/main.fl:1" },
    ]);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
