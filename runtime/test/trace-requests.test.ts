import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

// The trace is read from FLICK_TRACE when the runtime loads: a process of its own.
test("a request opens an owner the trace names, inside the server's, and closes it", () => {
  const dir = mkdtempSync(join(tmpdir(), "flick-trace-requests-"));
  const tracePath = join(dir, "trace.jsonl");
  try {
    const script = `
      import { none } from "./dist/core/data.js";
      import { Suspend, currentCtx, fork } from "./dist/rt/fiber.js";
      import { addFinalizer, scopeRun } from "./dist/rt/owner.js";
      import { ownedServer } from "./dist/rt/http/node.js";
      import { flickText } from "./dist/rt/effect/http/HttpServerResponse.js";
      const defaults = { status: none, statusText: none, headers: none, cookies: none, contentType: none };
      const app = () => {
        addFinalizer(() => undefined);
        return flickText("ok", defaults);
      };
      await new Promise((resolve, reject) => {
        const f = fork(() => scopeRun(function* () {
          const server = yield ownedServer({ host: "127.0.0.1", port: 0, graceMillis: 1000 }, app);
          const url = "http://127.0.0.1:" + String(Reflect.get(Object(server), "port"));
          yield new Suspend((done) => void fetch(url).then((r) => r.text()).then(done));
        }), currentCtx());
        f.observe((exit) => exit.cause === undefined ? resolve(undefined) : reject(new Error(String(exit.cause))));
      });
    `;
    const res = spawnSync(process.execPath, ["--input-type=module", "-e", script], {
      cwd: new URL("..", import.meta.url).pathname,
      env: { ...process.env, FLICK_TRACE: tracePath },
      encoding: "utf8",
    });
    assert.equal(res.status, 0, res.stderr);
    const events = readFileSync(tracePath, "utf8")
      .trim()
      .split("\n")
      .map((line): Record<string, unknown> => {
        const parsed: unknown = JSON.parse(line);
        return typeof parsed === "object" && parsed !== null ? Object.fromEntries(Object.entries(parsed)) : {};
      });
    const scope = events.find((e) => e["e"] === "open" && e["k"] === "scope");
    const request = events.find((e) => e["e"] === "open" && e["k"] === "request");
    assert.ok(scope !== undefined && request !== undefined, JSON.stringify(events));
    assert.equal(request["p"], scope["o"]);
    const own = events.filter((e) => e["o"] === request["o"]).map((e) => (e["e"] === "phase" ? e["c"] : e["e"]));
    assert.deepEqual(own, ["open", "fin", "C0", "C1", "C2", "C3", "C4", "C5", "run", "C6"]);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
