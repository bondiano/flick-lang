// Exercise the generated project outside any workspace. Only the test driver
// imports Playwright from the checkout. The application installs real tarballs.
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { once } from "node:events";
import { globSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";
import { stripVTControlCharacters } from "node:util";

import { allocateEphemeralPort } from "../../../../examples/conduit/compat/runtime-env.mjs";
import { taggedPackage } from "./fixture.mjs";
import { buildSeed } from "../../../../tools/release/seed.mjs";

const repo = resolve(import.meta.dirname, "../../../..");
const { chromium } = createRequire(join(repo, "examples/conduit/client/package.json"))("@playwright/test");
const binary = resolve(process.env.FLICK_BIN ?? join(repo, "target/e2e/flick"));
const read = (file) => readFileSync(file, "utf8");

function install(root, dir, env, externalStore) {
  buildSeed({ packagesDir: join(repo, "packages"), outDir: env.FLICK_SEED_DIR });
  execFileSync(binary, ["new", "todos", "--template", "fullstack"], { cwd: root, env });
  // Exercise an installed server-only module and its shared data type
  // without changing their imports or the generated entry points.
  let fixture;
  if (externalStore) {
    const sources = {};
    for (const name of ["App/Todo.fl", "App/Store.fl"]) {
      const file = join(dir, "src", name);
      sources[name] = read(file);
      rmSync(file);
    }
    fixture = taggedPackage(root, env, sources);
    const manifest = join(dir, "flick.toml");
    writeFileSync(manifest, read(manifest).replace("[dependencies]", `[dependencies]\n${fixture.dependency}`));
  }
  const app = JSON.parse(read(join(dir, "package.json")));
  const overrides = {};
  for (const source of ["runtime", "packages/effect-ts", "tools/astro-flick"]) {
    const cwd = join(repo, source);
    const { name, version } = JSON.parse(read(join(cwd, "package.json")));
    assert.equal(app.dependencies[name] ?? app.devDependencies[name], version, name);
    const archive = name.split("/")[1] + ".tgz";
    execFileSync("pnpm", ["pack", "--ignore-scripts", "--out", join(root, archive)], { cwd });
    overrides[name] = "file:../" + archive;
  }
  writeFileSync(join(dir, "pnpm-workspace.yaml"), JSON.stringify({ overrides }));
  const run = (...args) => execFileSync(binary, args, { cwd: dir, env });
  execFileSync(binary, ["install"], { cwd: dir, env: fixture?.installEnv ?? env });
  const locks = () => ["flick.lock", "pnpm-lock.yaml"].map((file) => read(join(dir, file)));
  const before = locks();
  assert.ok(before.every((lock) => !lock.includes(repo)));
  if (fixture) {
    assert.ok(before[0].includes(fixture.source) && before[0].includes(fixture.rev));
    assert.ok(!before[0].includes(root));
    fixture.remove();
  }
  for (const path of [env.FLICK_SEED_DIR, join(dir, "node_modules"), join(dir, ".flick")]) {
    rmSync(path, { recursive: true, force: true });
  }
  run("install", "--locked", "--offline");
  run("build", "--offline");
  assert.deepEqual(locks(), before);
  assert.match(read(join(dir, "dist/App/Store.js")), /App\.Store\.Store/);
  const server = read(join(dir, "dist/App/Server.js"));
  assert.match(server, /session=/);
  assert.match(server, /Store/);
  for (const name of Object.keys(overrides)) {
    assert.ok(realpathSync(join(dir, "node_modules", name)).startsWith(dir + "/"), name);
  }
}

function start(dir, env) {
  const child = spawn(binary, ["dev", "--offline"], { cwd: dir, env, detached: true });
  const closed = once(child, "close");
  let log = "";
  for (const stream of [child.stdout, child.stderr]) {
    stream.on("data", (chunk) => { log += stripVTControlCharacters(chunk.toString()); });
  }
  return {
    log: () => log.slice(-3000),
    async address() {
      const deadline = Date.now() + 90_000;
      while (child.exitCode === null && Date.now() < deadline) {
        const url = log.match(/Local:\s+(http:\/\/\S+)/)?.[1];
        if (url && log.includes("listening on http://127.0.0.1:" + env.PORT)) return url;
        await delay(100);
      }
      assert.fail("flick dev did not start both entries:\n" + log);
    },
    async stop() {
      child.kill("SIGTERM");
      const kill = setTimeout(() => {
        try {
          process.kill(-child.pid, "SIGKILL");
        } catch (error) {
          if (error.code !== "ESRCH") throw error;
        }
      }, 20_000);
      try {
        const [code] = await closed;
        assert.equal(code, 143, log.slice(-3000));
      } finally {
        clearTimeout(kill);
      }
    },
  };
}

function checkClient(js) {
  assert.ok(js.includes("App.Api.add"), "browser loads the add RPC stub");
  const leaked = js.match(/App\.Store\.Store|cannot listen on port|session=|node:http|add\$(?:impl|server)/);
  assert.equal(leaked?.[0], undefined, "server implementation in browser JavaScript");
}

async function checkPage(url, dir) {
  const browser = await chromium.launch({ executablePath: process.env.CHROMIUM || undefined });
  try {
    const page = await browser.newPage();
    const errors = [];
    const scripts = [];
    await page.route("**/*", async (route) => {
      if (route.request().resourceType() !== "script") return route.continue();
      const response = await route.fetch();
      if (response.ok()) scripts.push(await response.text());
      await route.fulfill({ response });
    });
    page.on("pageerror", (error) => errors.push(error.message));
    await page.goto(url, { waitUntil: "domcontentloaded" });
    const title = page.getByLabel("New todo");
    await title.waitFor({ timeout: 60_000 });
    const add = page.getByRole("button", { name: "Add" });
    const submit = async () => {
      const [response] = await Promise.all([
        page.waitForResponse((res) =>
          res.url().startsWith(url + "_flick/fn") && res.request().postData()?.includes("App.Api.add")),
        add.click(),
      ]);
      assert.equal(response.status(), 200);
      const envelope = await response.json();
      assert.equal(envelope._tag, "Exit");
      return envelope.exit;
    };
    await title.fill("milk");
    assert.deepEqual(await submit(), {
      _tag: "Failure",
      cause: [{ _tag: "Fail", error: { _tag: "Unauthorized" } }],
    });
    await page.getByText("sign in to add a todo").waitFor();
    await page.context().addCookies([{ name: "session", value: "ada", url }]);
    await title.fill("milk");
    assert.deepEqual(await submit(), {
      _tag: "Success",
      value: { id: 1, title: "ada: milk" },
    });
    const row = page.getByText("ada: milk", { exact: true });
    await row.waitFor();
    checkClient(scripts.join("\n"));
    await page.reload({ waitUntil: "domcontentloaded" });
    await row.waitFor();
    assert.equal(await row.count(), 1);

    // A client edit must update the running page without a full reload.
    const file = join(dir, "src/App/Web.fl");
    await page.evaluate(() => { window.flickProbe = "active"; });
    writeFileSync(file, read(file).replace("New todo", "New item"));
    await page.getByLabel("New item").waitFor({ timeout: 60_000 });
    assert.equal(await page.evaluate(() => window.flickProbe), "active");
    checkClient(scripts.join("\n"));
    assert.deepEqual(errors, []);
  } finally {
    await browser.close();
  }
}

async function exercise(externalStore) {
  const root = realpathSync(mkdtempSync(join(tmpdir(), "flick-fullstack-")));
  const dir = join(root, "todos");
  const env = {
    ...process.env,
    FLICK_BIN: binary,
    FLICK_BACKENDS_PATH: process.env.FLICK_BACKENDS_PATH ?? join(repo, "backends"),
    FLICK_NO_CHECKOUT_STD: "1",
    FLICK_SEED_DIR: join(root, "seed"),
    FLICK_STORE: join(root, "store"),
    XDG_CACHE_HOME: join(root, "cache"),
    PORT: String(await allocateEphemeralPort()),
    NO_COLOR: "1",
  };
  delete env.FLICK_STD_PATH;
  delete env.NODE_PATH;
  try {
    install(root, dir, env, externalStore);
    const dev = start(dir, env);
    try {
      await checkPage(await dev.address(), dir);
    } catch (error) {
      throw new Error(dev.log(), { cause: error });
    } finally {
      await dev.stop();
    }
    execFileSync(process.execPath, ["node_modules/vite/bin/vite.js", "build", "--outDir", "web-dist"], {
      cwd: dir, env,
    });
    const js = globSync("web-dist/**/*.js", { cwd: dir }).map((file) => read(join(dir, file))).join("\n");
    checkClient(js);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

test("installed fullstack starter serves typed calls through Vite", () => exercise(false));
test("installed fullstack starter uses the same store from a tagged package", () => exercise(true));
