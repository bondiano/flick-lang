// Treat the framework as a third-party package. Fetch a tagged fixture through
// Git, then take away both its source and the release seed before rebuilding.
import assert from "node:assert/strict";
import { execFileSync, spawn, spawnSync } from "node:child_process";
import { once } from "node:events";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { test } from "node:test";
import { pathToFileURL } from "node:url";
import { buildSeed } from "../../tools/release/seed.mjs";

const repo = resolve(import.meta.dirname, "../..");
const binary = resolve(process.env.FLICK_BIN ?? join(repo, "target/e2e/flick"));
const source = "https://example.invalid/void-app";
const read = path => readFileSync(path, "utf8");
const remove = path => rmSync(path, { recursive: true, force: true });

function prepare(root, dir, env) {
  const pkg = join(root, "origin");
  mkdirSync(pkg);
  for (const file of ["src", "flick.toml"]) {
    cpSync(join(repo, "packages/void-app", file), join(pkg, file), { recursive: true });
  }
  const git = (...args) => execFileSync("git", args, { cwd: pkg, encoding: "utf8" }).trim();
  git("init", "--quiet");
  git("add", ".");
  git("-c", "user.name=Test", "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false",
    "commit", "--quiet", "-m", "test(void): package the fixture");
  git("tag", "v0.1.0");
  buildSeed({ packagesDir: join(repo, "packages"), outDir: env.FLICK_SEED_DIR });
  cpSync(join(import.meta.dirname, "src"), join(dir, "src"), { recursive: true });
  const manifest = read(join(import.meta.dirname, "flick.toml")).replace(
    'path = "../../packages/void-app"', 'git = "' + source + '", tag = "v0.1.0"');
  writeFileSync(join(dir, "flick.toml"), manifest);
  const local = {
    ...env, GIT_CONFIG_COUNT: "1",
    GIT_CONFIG_KEY_0: "url." + pathToFileURL(pkg).href + ".insteadOf",
    GIT_CONFIG_VALUE_0: source,
  };
  execFileSync(binary, ["install"], { cwd: dir, env: local });
  const lock = () => read(join(dir, "flick.lock"));
  const pinned = lock();
  assert.ok(pinned.includes(source) && pinned.includes(git("rev-parse", "HEAD")));
  assert.ok(!pinned.includes(repo) && !pinned.includes(root));
  remove(pkg);
  remove(env.FLICK_SEED_DIR);
  remove(join(dir, ".flick"));
  execFileSync(binary, ["install", "--locked", "--offline"], { cwd: dir, env });
  execFileSync(binary, ["build", "--offline", "--warnings-as-errors"], { cwd: dir, env });
  assert.equal(lock(), pinned);
  assert.match(read(join(dir, "dist/flick-main.js")), /@flick-lang\/effect-ts/);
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
  writeFileSync(join(dir, "pnpm-workspace.yaml"), JSON.stringify({ overrides: dependencies }));
  execFileSync("pnpm", ["install", "--offline", "--ignore-scripts"], { cwd: dir });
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
  const env = {
    ...process.env, FLICK_NO_CHECKOUT_STD: "1", NO_COLOR: "1",
    FLICK_SEED_DIR: join(root, "seed"), FLICK_STORE: join(root, "store"),
    XDG_CACHE_HOME: join(root, "cache"), FLICK_BACKENDS_PATH: join(repo, "backends"),
  };
  for (const key of ["FLICK_STD_PATH", "NODE_PATH", "PORT", "VOID_DEMO_TOKEN"]) delete env[key];
  try {
    prepare(root, dir, env);
    checkProviders(dir, env);
    installRuntime(root, dir);
    await exercise(dir, env);
  } finally {
    remove(root);
  }
});
