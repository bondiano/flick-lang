// Treat the framework as a third-party package. Fetch a tagged fixture through
// Git, then take away both its source and the release seed before rebuilding.
import assert from "node:assert/strict";
import { execFileSync, spawn, spawnSync } from "node:child_process";
import { once } from "node:events";
import { cpSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { test } from "node:test";
import { pathToFileURL } from "node:url";
import { binary, buildInstalled } from "./fixture.mjs";

const repo = resolve(import.meta.dirname, "../..");
const read = path => readFileSync(path, "utf8");
const remove = path => rmSync(path, { recursive: true, force: true });

// A second entry exercises the Worker host of the installed HTTP package.
// Overlapping requests must receive only their own environment.
function prepare(root, dir) {
  cpSync(join(import.meta.dirname, "src"), join(dir, "src"), { recursive: true });
  const manifest = read(join(import.meta.dirname, "flick.toml")).replace(
    'entry = "App.Main"', 'entries = { main = "App.Main", worker = { module = "App.Worker", runner = "Runner.Cloudflare" } }');
  writeFileSync(join(dir, "flick.toml"), manifest);
  writeFileSync(join(dir, "src/App/Worker.fl"), `module App.Worker exposing (main)

import Http.ServerResponse as Response exposing (ServerResponse)
import Runner.Cloudflare exposing (Env, Fetch)

main : Fetch ->{Env; AppError} ServerResponse
let main _ =
  let tenant = Option.with_default "guest" (Runner.Cloudflare.var "TENANT")
  Response.text tenant Response.defaults
`);
  const env = buildInstalled(root, dir, "js");
  assert.match(read(join(dir, "dist/flick-main.js")), /@flick-lang\/effect-ts/);
  return env;
}

async function checkWorker(dir) {
  const { default: worker } = await import(pathToFileURL(join(dir, "dist/flick-worker.js")));
  const request = async env => {
    const response = await worker.fetch(new Request("https://example.invalid/"), env);
    assert.equal(response.status, 200);
    return response.text();
  };
  assert.deepEqual(await Promise.all([
    request({ TENANT: "Ada" }), request({ TENANT: "Ben" }), request({}),
  ]), ["Ada", "Ben", "guest"]);
}

// Composition must leave service overlap visible at the application site.
// Exercise the same package and compiler cache used by the positive build.
function checkProviders(dir, env) {
  const file = join(dir, "src/App/Main.fl");
  const source = read(file);
  const check = (changed, code) => {
    assert.notEqual(changed, source);
    writeFileSync(file, changed);
    const result = spawnSync(binary, ["check", "--offline", "--diagnostics", "json"], {
      cwd: dir, env, encoding: "utf8",
    });
    assert.equal(result.status, 1, result.stderr);
    const errors = result.stderr.trim().split("\n").map(line => JSON.parse(line));
    assert.ok(errors.some(d => d.code === code && d.message.includes("Greeting")), result.stderr);
  };
  try {
    check(source.replace("Node.platform.layer", "(Layer.merge Node.platform.layer greetings.layer)"), "FLICK-E004");
    check(source.replace("greetings.layer", "Layer.empty"), "FLICK-E002");
  } finally {
    writeFileSync(file, source);
  }
}

// The emitted code resolves the same npm artifacts a release would publish.
function installRuntime(root, dir) {
  const dependencies = {};
  for (const folder of ["runtime", "packages/effect-ts"]) {
    const cwd = join(repo, folder);
    const { name } = JSON.parse(read(join(cwd, "package.json")));
    const archive = name.split("/")[1] + ".tgz";
    execFileSync("pnpm", ["pack", "--ignore-scripts", "--out", join(root, archive)], { cwd });
    dependencies[name] = "file:../" + archive;
  }
  writeFileSync(join(dir, "package.json"), JSON.stringify({ private: true, type: "module", dependencies }));
  writeFileSync(join(dir, "pnpm-workspace.yaml"), JSON.stringify({
    overrides: dependencies,
    storeDir: join(root, "pnpm-store"),
    cacheDir: join(root, "pnpm-cache"),
  }));
  // A workspace lock does not populate registry metadata for a new app.
  // Prime a private store and its policy metadata, then reinstall offline.
  const install = (...args) => execFileSync("pnpm", ["install", "--ignore-scripts", ...args], { cwd: dir });
  install("--no-frozen-lockfile");
  const lock = join(dir, "pnpm-lock.yaml");
  const pinned = read(lock);
  remove(join(dir, "node_modules"));
  install("--frozen-lockfile", "--offline");
  assert.equal(read(lock), pinned);
  for (const name of Object.keys(dependencies)) {
    assert.ok(realpathSync(join(dir, "node_modules", name)).startsWith(dir + "/"));
  }
}

async function call(origin, authorization) {
  const request = { _tag: "Request", id: "1", tag: "App.Main.greet", payload: null, headers: [] };
  const response = await fetch(origin + "/_flick/fn", {
    method: "POST",
    headers: { "content-type": "application/ndjson", authorization },
    body: JSON.stringify(request) + "\n",
    signal: AbortSignal.timeout(10000),
  });
  assert.equal(response.status, 200);
  return (await response.json()).exit;
}

async function exercise(dir, env) {
  const entry = "dist/flick-main.js";
  const token = "local-test-value";
  const options = { cwd: dir, env: { ...env, VOID_DEMO_TOKEN: token } };
  const invalid = spawnSync(process.execPath, [entry], {
    ...options, env: { ...options.env, PORT: "70000" }, encoding: "utf8", timeout: 15000,
  });
  assert.equal(invalid.status, 1, invalid.stderr);
  assert.match(invalid.stderr, /invalid PORT/);
  assert.equal(invalid.stdout.trim(), "node + greetings\nclosed");
  assert.ok(!(invalid.stdout + invalid.stderr).includes(token));

  const server = spawn(process.execPath, [entry], options);
  const done = once(server, "close");
  const timer = setTimeout(() => server.kill("SIGKILL"), 30000);
  let log = "";
  server.stdout.on("data", chunk => { log += chunk; });
  server.stderr.on("data", chunk => { log += chunk; });
  try {
    const origin = await new Promise((resolve, reject) => {
      server.stdout.on("data", () => {
        const ready = log.match(/ready (http:\/\/127\.0\.0\.1:\d+)\n/);
        if (ready) resolve(ready[1]);
      });
      done.then(() => reject(new Error("No ready listener: " + log)), reject);
    });
    const ready = await fetch(origin + "/health");
    assert.equal(ready.status, 200);
    assert.equal(await ready.text(), "ready");
    assert.equal((await fetch(origin + "/unknown")).status, 404);
    const [guest, member] = await Promise.all([call(origin, ""), call(origin, "Bearer " + token)]);
    assert.deepEqual(guest, { _tag: "Failure", cause: [{ _tag: "Fail", error: { _tag: "Unauthorized" } }] });
    assert.deepEqual(member, { _tag: "Success", value: "hello Ada" });
    server.kill("SIGTERM");
    assert.deepEqual(await done, [143, null], log);
    assert.equal(log.split("\n").filter(line => line === "closed").length, 1);
    assert.ok(!log.includes(token));
    await assert.rejects(fetch(origin + "/health", { signal: AbortSignal.timeout(2000) }));
  } finally {
    clearTimeout(timer);
    if (server.exitCode === null && !server.signalCode) server.kill("SIGKILL");
    await done;
  }
}

test("external locked Void application, startup, auth isolation and shutdown", { timeout: 150000 }, async () => {
  const root = realpathSync(mkdtempSync(join(tmpdir(), "void-consumer-")));
  const dir = join(root, "consumer");
  try {
    const env = prepare(root, dir);
    checkProviders(dir, env);
    installRuntime(root, dir);
    await exercise(dir, env);
    await checkWorker(dir);
  } finally {
    remove(root);
  }
});
