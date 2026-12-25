// Exercise a built Conduit workspace, including one installed outside this repo.
import assert from "node:assert/strict";
import { execFileSync, spawn, spawnSync } from "node:child_process";
import { randomUUID } from "node:crypto";
import { once } from "node:events";
import { readdirSync } from "node:fs";
import { join } from "node:path";
import { setTimeout as sleep } from "node:timers/promises";
import {
  allocateEphemeralPort,
  startIsolatedPostgres,
  startServer,
  stopIsolatedPostgres,
  stopServer,
} from "./compat/runtime-env.mjs";

async function expectCount(containerId, sql, expected) {
  const deadline = Date.now() + 10_000;
  do {
    const count = execFileSync("docker", [
      "exec", containerId, "psql", "-U", "postgres", "-Atc", sql,
    ], { encoding: "utf8", timeout: 5_000 }).trim();
    if (count === expected) return;
    await sleep(100);
  } while (Date.now() < deadline);
  assert.fail(`Expected ${expected} for ${sql}`);
}

// Keep the lock held until PostgreSQL has observed the disconnect. A lost
// HTTP response alone would not prove cancellation of the borrowed connection.
async function interruptQuery(containerId, baseUrl) {
  const lock = spawn("docker", ["exec", "-i", containerId, "psql", "-U", "postgres", "-v", "ON_ERROR_STOP=1"]);
  const closed = once(lock, "close");
  const locks = "select count(*) from pg_locks where relation = 'tags'::regclass";
  const request = new AbortController();
  try {
    lock.stdin.write("begin; lock table tags in access exclusive mode;\n");
    await expectCount(containerId, locks + " and granted", "1");
    const pending = fetch(baseUrl + "/api/tags", { signal: request.signal }).catch(error => error);
    await expectCount(containerId, locks + " and not granted", "1");
    request.abort();
    assert.equal((await pending).name, "AbortError");
    await expectCount(containerId, locks + " and not granted", "0");
    await expectCount(containerId, locks + " and granted", "1");
  } finally {
    request.abort();
    lock.stdin.end();
    assert.deepEqual(await closed, [0, null]);
  }
  const response = await fetch(baseUrl + "/api/tags", { signal: AbortSignal.timeout(5_000) });
  assert.equal(response.status, 200);
  assert.deepEqual(await response.json(), { tags: [] });
}

export async function runRealWorld({ profile, suite, root = import.meta.dirname }) {
  assert.ok(["go", "node"].includes(profile));
  assert.ok(["api", "e2e"].includes(suite));
  const client = join(root, "client");
  const node = profile === "node";
  const abort = new AbortController();
  const interrupt = () => abort.abort();
  let pg, server;
  process.once("SIGINT", interrupt);
  process.once("SIGTERM", interrupt);
  try {
    pg = await startIsolatedPostgres();
    abort.signal.throwIfAborted();
    const binaryPath = join(root, "server/dist", node ? "flick-main.js" : "flick-main");
    const staticDir = join(client, "dist");
    const databaseUrl = `postgres://postgres:conduit@${pg.host}:${pg.port}/postgres`;
    const port = await allocateEphemeralPort();
    server = await startServer({
      binaryPath, staticDir, databaseUrl, jwtSecret: randomUUID(), port, node, apiOnly: suite === "api",
    });
    const { baseUrl, child } = server;
    abort.signal.throwIfAborted();
    const run = async (command, args, options) => {
      const testProcess = spawn(command, args, { stdio: "inherit", signal: abort.signal, ...options });
      assert.deepEqual(await once(testProcess, "close"), [0, null], command + " failed");
    };
    if (suite === "api") {
      // A second process can migrate, but the live listener owns its port.
      const duplicate = spawnSync(child.spawnfile, child.spawnargs.slice(1), {
        env: {
          ...process.env, STATIC_DIR: staticDir, DATABASE_URL: databaseUrl, JWT_SECRET: randomUUID(), PORT: String(port),
        },
        encoding: "utf8", timeout: 15_000, killSignal: "SIGKILL",
      });
      assert.equal(duplicate.status, 1, duplicate.stderr);
      assert.match(duplicate.stderr, /cannot serve/);
      assert.doesNotMatch(duplicate.stdout, /Conduit listens/);
      await interruptQuery(pg.containerId, baseUrl);
      const hurl = join(import.meta.dirname, "vendor/realworld/specs/api/hurl");
      const files = readdirSync(hurl).filter(file => file.endsWith(".hurl")).sort();
      assert.ok(files.length > 0);
      await run("hurl", [
        "--test", "--jobs", "1", "--variable", "host=" + baseUrl, "--variable", "uid=flick",
        ...files.map(file => join(hurl, file)),
      ]);
    } else {
      await run("pnpm", ["exec", "playwright", "test"], {
        cwd: client,
        env: { ...process.env, BASE_URL: baseUrl, NODE_PATH: join(client, "node_modules"), TEST_MODE: "fullstack" },
      });
    }
    await stopServer(child);
    assert.equal(child.exitCode, 143, server.logs.join(""));
    await assert.rejects(fetch(baseUrl + "/api/tags", { signal: AbortSignal.timeout(2_000) }), { name: "TypeError" });
    await expectCount(pg.containerId,
      "select count(*) from pg_stat_activity where backend_type='client backend' and pid <> pg_backend_pid()", "0");
  } finally {
    if (server) await stopServer(server.child);
    if (pg) stopIsolatedPostgres(pg.containerId);
    process.off("SIGINT", interrupt);
    process.off("SIGTERM", interrupt);
  }
}

if (import.meta.main) {
  const [, , profile, suite] = process.argv;
  await runRealWorld({ profile, suite });
}
