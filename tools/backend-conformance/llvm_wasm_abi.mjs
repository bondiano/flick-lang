#!/usr/bin/env node
// LLVM wasm32 WIT, WASI, Node loader, canonical ABI, and Perceus ownership
// conformance suite (#2537).
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { copyFileSync, cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { prepareConsumer } from "../../examples/typed-dsl/consumer.mjs";

const root = resolve(dirname(fileURLToPath(import.meta.url)), "../..");
const compiler = resolve(process.argv[2] ?? join(root, "target/debug/flick"));

function run(cmd, args, opts = {}) {
  const res = spawnSync(cmd, args, { encoding: "utf8", maxBuffer: 16 << 20, ...opts });
  if (res.error) throw res.error;
  return res;
}

function mustPass(cmd, args, label, opts = {}) {
  const res = run(cmd, args, opts);
  assert.equal(
    res.status,
    0,
    `${label} failed (status=${res.status}):\nSTDOUT:\n${res.stdout}\nSTDERR:\n${res.stderr}`,
  );
  return res;
}

function sha256(path) {
  return createHash("sha256").update(readFileSync(path)).digest("hex");
}

function writeUtf16(guest, text) {
  const ptr = guest.cabi_realloc(0, 0, 2, text.length * 2);
  assert.ok(ptr !== 0 || text.length === 0, "cabi_realloc returned null");
  const view = new DataView(guest.memory.buffer);
  for (let i = 0; i < text.length; i++) {
    view.setUint16(ptr + i * 2, text.charCodeAt(i), true);
  }
  return [ptr, text.length];
}

function readUtf16(guest, ptr, len) {
  const bytes = new Uint8Array(guest.memory.buffer, ptr, len * 2);
  return new TextDecoder("utf-16le", { fatal: true, ignoreBOM: true }).decode(bytes);
}

async function main() {
  const env = { ...process.env, FLICK_STD_PATH: join(root, "packages/std") };
  const tmpRoot = join(root, "target/tmp");
  mkdirSync(tmpRoot, { recursive: true });
  const work = mkdtempSync(join(tmpRoot, "llvm-wasm-abi-2537-"));

  try {
    // 1. Reproduce `tools/wasm-perceus` (`Bench.fl`) on BOTH direct `flick/wasm` and LLVM `flick/native`.
    const directOut = join(work, "perceus-direct");
    mustPass(
      compiler,
      ["--offline", "build", "--profile", "release", "--project", join(root, "tools/wasm-perceus"), "--out-dir", directOut],
      "build direct wasm Bench.fl",
      { env },
    );
    const directBench = JSON.parse(
      mustPass("node", [join(root, "tools/wasm-perceus/measure.mjs"), join(directOut, "program.wasm"), "200000"], "measure direct Bench.fl", { env }).stdout,
    );

    const llvmBenchProj = join(work, "perceus-llvm-proj");
    mkdirSync(join(llvmBenchProj, "src"), { recursive: true });
    writeFileSync(
      join(llvmBenchProj, "flick.toml"),
      `schema-version = 1

[project]
kind = "app"
entry = "Bench"
source-dir = "src"

[build]
target = "native"
environment = "native/wasm32-node"

[target.native]
wasm-cabi = true

[tools]
"flick/native" = ["opt", "llc", "clang", "wasm-ld", "node"]

[dependencies]
std = "0.5.0"
`,
    );
    writeFileSync(
      join(llvmBenchProj, "src/Bench.fl"),
      readFileSync(join(root, "tools/wasm-perceus/src/Bench.fl"), "utf8"),
    );
    const llvmOut = join(work, "perceus-llvm-dist");
    mustPass(
      compiler,
      ["--offline", "build", "--profile", "release", "--project", llvmBenchProj, "--out-dir", llvmOut],
      "build LLVM wasm32-node Bench.fl",
      { env },
    );
    assert.ok(existsSync(join(llvmOut, "program.mjs")), "explicit Node ES loader must be emitted");
    assert.ok(existsSync(join(llvmOut, "run-main.mjs")), "Node entry runner must be emitted");

    // Validate zero unexpected imports & no silent widening of async exports on sync profile.
    const llvmMod = new WebAssembly.Module(readFileSync(join(llvmOut, "module.wasm")));
    assert.equal(WebAssembly.Module.imports(llvmMod).length, 0, "sync Bench.fl must have 0 imports");
    const syncLoader = await import(pathToFileURL(join(llvmOut, "program.mjs")).href);
    const syncExports = await syncLoader.instantiate(readFileSync(join(llvmOut, "module.wasm")));
    assert.equal(typeof syncExports["Bench.churn"], "function");
    assert.equal(typeof syncExports.churn, "function");
    assert.equal(syncExports.flick_cabi_cb_start, undefined, "sync profile must not expose async callback exports");
    assert.equal(syncExports["Bench.churn"](2000), 6044);

    // Run the Node launcher emitted by `native/wasm32-node`.
    mustPass("node", [join(llvmOut, "run-main.mjs")], "run generated Node launcher", { env });

    const llvmBench = JSON.parse(
      mustPass("node", [join(root, "tools/wasm-perceus/measure.mjs"), join(llvmOut, "module.wasm"), "200000"], "measure LLVM Bench.fl", { env }).stdout,
    );
    assert.equal(llvmBench.checksum, directBench.checksum, "LLVM and direct Bench.fl checksums must match");
    assert.equal(llvmBench.heapAfter.liveObjects, 0);
    assert.equal(llvmBench.heapAfter.liveBytes, 0);
    assert.equal(llvmBench.boundaryMarkAfter, llvmBench.boundaryMarkBefore);
    console.log(
      `[2537 1/4] tools/wasm-perceus parity: PASS (direct=${directBench.elapsedMs.toFixed(2)}ms/${directBench.afterBytes / 65536}p/${directBench.moduleBytes}B, llvm=${llvmBench.elapsedMs.toFixed(2)}ms/${llvmBench.afterBytes / 65536}p/${llvmBench.moduleBytes}B, checksum=${llvmBench.checksum})`,
    );

    // 2. Stress UTF-16 strings, nested list<string>, failing lifts, handles, and opt-in async callbacks + cancel.
    const stressProj = join(work, "stress-llvm-proj");
    mkdirSync(join(stressProj, "src"), { recursive: true });
    writeFileSync(
      join(stressProj, "flick.toml"),
      `schema-version = 1

[project]
kind = "lib"
source-dir = "src"

[build]
target = "native"
environment = "native/wasm32-browser"

[target.native]
wasm-cabi = true
wasm-async-callbacks = true

[tools]
"flick/native" = ["opt", "llc", "clang", "wasm-ld"]

[dependencies]
std = "0.5.0"
`,
    );
    writeFileSync(
      join(stressProj, "src/Stress.fl"),
      `module Stress exposing (tag)

@export "tag"
tag : String -> String
let tag s = s ++ "!"
`,
    );
    const stressOut = join(work, "stress-llvm-dist");
    mustPass(
      compiler,
      ["--offline", "build", "--profile", "release", "--project", stressProj, "--out-dir", stressOut],
      "build LLVM wasm32-browser stress module",
      { env },
    );
    assert.ok(existsSync(join(stressOut, "program.mjs")), "browser ES loader must be emitted");
    const stressLoader = await import(pathToFileURL(join(stressOut, "program.mjs")).href);
    const g = await stressLoader.instantiate(readFileSync(join(stressOut, "module.wasm")));

    // 2a. cabi_realloc grow + in-place shrink + invalid alignment refusal.
    const mark0 = g.flick_arena_mark();
    const p1 = g.cabi_realloc(0, 0, 4, 64);
    assert.ok(p1 !== 0);
    const p2 = g.cabi_realloc(p1, 64, 4, 24);
    assert.equal(p2, p1, "tail shrink must stay in place");
    assert.equal(g.cabi_realloc(0, 0, 3, 16), 0, "non-power-of-two alignment must fail");
    g.flick_arena_reset(mark0);
    assert.equal(g.flick_arena_mark(), mark0);

    // 2b. Repeated UTF-16 string crossings (including 32,256-unit emoji string & BOM/NUL) + unpaired surrogate refusal.
    for (const sample of ["", "λ", "A𐐷😀Z", "\uFEFFx\0y", "🍐".repeat(16_128)]) {
      for (let rep = 0; rep < 20; rep++) {
        const m = g.flick_arena_mark();
        const [inPtr, inLen] = writeUtf16(g, sample);
        const lifted = g.flick_cabi_lift_utf16(inPtr, inLen);
        assert.ok(lifted !== 0);
        const tagged = g.tag(lifted);
        const outPair = g.cabi_realloc(0, 0, 4, 8);
        assert.equal(g.flick_cabi_lower_utf16(tagged, outPair), 1);
        const dv = new DataView(g.memory.buffer);
        const got = readUtf16(g, dv.getUint32(outPair, true), dv.getUint32(outPair + 4, true));
        assert.equal(got, `${sample}!`);
        g.flick_arena_reset(m);
        assert.equal(g.flick_heap_live_objects(), 0, "guest RC objects must return to 0 after lower");
      }
    }
    for (const bad of ["\uD800", "\uDC00", "ok\uD800tail"]) {
      const m = g.flick_arena_mark();
      const [inPtr, inLen] = writeUtf16(g, bad);
      assert.equal(g.flick_cabi_lift_utf16(inPtr, inLen), 0, "isolated surrogate must be rejected");
      g.flick_arena_reset(m);
      assert.equal(g.flick_heap_live_objects(), 0);
    }

    // 2c. Nested list<string> round trip + mid-list failing lift rollback.
    {
      const m = g.flick_arena_mark();
      const items = ["alpha", "λ🍐", "", "omega"];
      const pairsPtr = g.cabi_realloc(0, 0, 4, items.length * 8);
      for (let i = 0; i < items.length; i++) {
        const [p, l] = writeUtf16(g, items[i]);
        const dv = new DataView(g.memory.buffer);
        dv.setUint32(pairsPtr + i * 8, p, true);
        dv.setUint32(pairsPtr + i * 8 + 4, l, true);
      }
      const list = g.flick_cabi_lift_str_list(pairsPtr, items.length);
      assert.ok(list !== 0);
      const outPair = g.cabi_realloc(0, 0, 4, 8);
      assert.equal(g.flick_cabi_lower_str_list(list, outPair), 1);
      const dv = new DataView(g.memory.buffer);
      const resPtr = dv.getUint32(outPair, true);
      const resLen = dv.getUint32(outPair + 4, true);
      assert.equal(resLen, items.length);
      for (let i = 0; i < items.length; i++) {
        const p = dv.getUint32(resPtr + i * 8, true);
        const l = dv.getUint32(resPtr + i * 8 + 4, true);
        assert.equal(readUtf16(g, p, l), items[i]);
      }
      g.flick_arena_reset(m);
      assert.equal(g.flick_heap_live_objects(), 0);
    }
    {
      // Mid-list failing lift: elements 0 and 1 succeed, element 2 has isolated surrogate -> 0 leaked objects!
      const m = g.flick_arena_mark();
      const items = ["first-owned", "second-owned", "\uD800", "fourth"];
      const pairsPtr = g.cabi_realloc(0, 0, 4, items.length * 8);
      for (let i = 0; i < items.length; i++) {
        const [p, l] = writeUtf16(g, items[i]);
        const dv = new DataView(g.memory.buffer);
        dv.setUint32(pairsPtr + i * 8, p, true);
        dv.setUint32(pairsPtr + i * 8 + 4, l, true);
      }
      assert.equal(g.flick_cabi_lift_str_list(pairsPtr, items.length), 0);
      g.flick_arena_reset(m);
      assert.equal(g.flick_heap_live_objects(), 0, "mid-list lift rollback must leak 0 objects");
    }

    // 2d. Generation-checked resource handles + LIFO finalizer order + stale rejection.
    g.flick_cabi_finalizer_reset();
    const mkOwnedStr = (txt) => {
      const m = g.flick_arena_mark();
      const [p, l] = writeUtf16(g, txt);
      const s = g.flick_cabi_lift_utf16(p, l);
      g.flick_arena_reset(m);
      return s;
    };
    const h1 = g.flick_cabi_handle_new(mkOwnedStr("r1"), 10);
    const h2 = g.flick_cabi_handle_new(mkOwnedStr("r2"), 20);
    const h3 = g.flick_cabi_handle_new(mkOwnedStr("r3"), 30);
    assert.equal(g.flick_cabi_live_handles(), 3);
    assert.ok(g.flick_cabi_handle_borrow(h2) !== 0);
    assert.equal(g.flick_cabi_handle_drop(h3), 0);
    assert.equal(g.flick_cabi_handle_drop(h2), 0);
    assert.equal(g.flick_cabi_handle_drop(h1), 0);
    assert.equal(g.flick_cabi_handle_drop(h2), -1, "double drop must fail");
    assert.equal(g.flick_cabi_handle_borrow(h2), 0, "stale borrow must return null");
    assert.equal(g.flick_cabi_live_handles(), 0);
    assert.equal(g.flick_heap_live_objects(), 0);
    assert.equal(g.flick_cabi_finalizer_count(), 3);
    assert.deepEqual(
      [g.flick_cabi_finalizer_at(0), g.flick_cabi_finalizer_at(1), g.flick_cabi_finalizer_at(2)],
      [30, 20, 10],
    );

    // 2e. Opt-in async callback & cancellation carrying owned scope across suspension.
    g.flick_cabi_finalizer_reset();
    const outValPtr = g.cabi_realloc(0, 0, 4, 4);
    const t1 = g.flick_cabi_cb_start(37, mkOwnedStr("scope-1"), 101);
    assert.ok(t1 > 0);
    assert.equal(g.flick_cabi_cb_start(99, mkOwnedStr("rejected-competing"), 999), 0);
    assert.equal(g.flick_heap_live_objects(), 1, "rejected competing start must free its scope immediately");
    assert.equal(g.flick_cabi_cb_finish(t1 + 99, 0, 1, outValPtr), -1, "stale ticket rejected");
    const status1 = await new Promise((resolveDone) =>
      setImmediate(() => resolveDone(g.flick_cabi_cb_finish(t1, 0, 5, outValPtr))),
    );
    assert.equal(status1, 0);
    assert.equal(new DataView(g.memory.buffer).getInt32(outValPtr, true), 42);
    assert.equal(g.flick_cabi_cb_finish(t1, 0, 5, outValPtr), -1, "duplicate finish rejected");
    assert.equal(g.flick_heap_live_objects(), 0);

    const t2 = g.flick_cabi_cb_start(10, mkOwnedStr("scope-cancel"), 202);
    assert.ok(t2 > t1);
    assert.equal(g.flick_cabi_cb_cancel(t2), 0);
    assert.equal(g.flick_cabi_cb_finish(t2, 0, 1, outValPtr), -1, "finished after cancel rejected");
    assert.equal(g.flick_cabi_cb_closes(), 2);
    assert.equal(g.flick_heap_live_objects(), 0);
    assert.deepEqual([g.flick_cabi_finalizer_at(0), g.flick_cabi_finalizer_at(1)], [101, 202]);
    console.log(
      `[2537 2/4] UTF-16/list/rollback/handle/async-cancel stress: PASS (peakPages=${g.memory.buffer.byteLength / 65536}, liveObjects=0)`,
    );

    // 3. Explicit refusal of unsupported environments & misaligned flags before publication.
    const badEnv = run(
      compiler,
      ["--offline", "--project", stressProj, "build", "--target", "native", "--environment", "native/wasm32-async", "--out-dir", join(work, "bad-env")],
      { env },
    );
    assert.notEqual(badEnv.status, 0, "unsupported native/wasm32-async environment must fail");
    assert.match(`${badEnv.stdout}\n${badEnv.stderr}`, /P012|unsupported|environment/);
    assert.ok(!existsSync(join(work, "bad-env/module.wasm")));

    const badFlag = run(
      compiler,
      ["--offline", "--project", llvmBenchProj, "build", "--target", "native", "--triple", "x86_64-unknown-linux-gnu", "--out-dir", join(work, "bad-flag")],
      { env },
    );
    assert.notEqual(badFlag.status, 0, "mismatched triple on wasm32-node must fail");
    assert.match(`${badFlag.stdout}\n${badFlag.stderr}`, /P012|does not match platform/);
    console.log("[2537 3/4] explicit unsupported environment & flag refusal: PASS");

    // 4. Offline build & independent consumer checks for Flick-authored `pairs` and `typed-dsl` plugins.
    const pairsOut = join(work, "pairs-dist");
    mustPass(
      compiler,
      ["--offline", "build", "--profile", "release", "--project", join(root, "tests/plugins/pairs/flick"), "--out-dir", pairsOut],
      "offline build pairs plugin",
      { env },
    );
    assert.ok(existsSync(join(pairsOut, "component.wasm")));

    // Verify capability refusal: stripping `net` permission from `pairs` must refuse offline build.
    const pairsNoNet = join(work, "pairs-no-net");
    cpSync(join(root, "tests/plugins/pairs/flick"), pairsNoNet, { recursive: true });
    const pairsToml = join(pairsNoNet, "flick.toml");
    writeFileSync(
      pairsToml,
      readFileSync(pairsToml, "utf8")
        .replace(/plugin-sdk = \{ path = "[^"]+" \}/, `plugin-sdk = { path = ${JSON.stringify(join(root, "packages/plugin-sdk"))} }`)
        .replace(/^net = .*$/mu, ""),
    );
    const deniedNet = run(
      compiler,
      ["--offline", "build", "--profile", "release", "--project", pairsNoNet, "--out-dir", join(work, "pairs-denied-out")],
      { env },
    );
    assert.notEqual(deniedNet.status, 0, "pairs plugin without net grant must be refused");
    assert.match(`${deniedNet.stdout}\n${deniedNet.stderr}`, /requires a net permission/);
    assert.ok(!existsSync(join(work, "pairs-denied-out/component.wasm")));

    const typedDslOut = join(work, "typed-dsl-dist");
    mustPass(
      compiler,
      ["--offline", "build", "--profile", "release", "--project", join(root, "examples/typed-dsl/plugin/flick"), "--out-dir", typedDslOut],
      "offline build typed-dsl plugin",
      { env },
    );
    const typedDslComponent = join(typedDslOut, "component.wasm");
    assert.ok(existsSync(typedDslComponent));

    // Compile and run an independent consumer app against the offline-built Flick plugin component.
    const consumerApp = prepareConsumer(join(work, "typed-dsl-consumer"), typedDslComponent);
    const consumerEnv = {
      ...env,
      XDG_CACHE_HOME: join(work, "consumer-cache"),
      FLICK_STORE: join(work, "consumer-store"),
      FLICK_WASMTIME_CACHE_DIR: join(work, "consumer-wasmtime"),
    };
    const mainFl = join(consumerApp, "src/Main.fl");
    const originalMain = readFileSync(mainFl, "utf8");
    const okRun = mustPass(compiler, ["--offline", "run"], "independent typed-dsl consumer (Ok 42)", {
      cwd: consumerApp,
      env: consumerEnv,
    });
    assert.equal(okRun.stdout.trim(), "Ok 42");
    writeFileSync(mainFl, originalMain.replace("positive 42", "positive 0"));
    const errRun = mustPass(compiler, ["--offline", "run"], "independent typed-dsl consumer (Err NotPositive)", {
      cwd: consumerApp,
      env: consumerEnv,
    });
    assert.equal(errRun.stdout.trim(), "Err NotPositive");
    writeFileSync(mainFl, originalMain.replace("positive 42", "negative 42"));
    const diagCheck = run(compiler, ["--offline", "check", "--diagnostics", "json"], {
      cwd: consumerApp,
      env: consumerEnv,
    });
    assert.equal(diagCheck.status, 1, "invalid DSL input must produce plugin diagnostic");
    assert.match(diagCheck.stderr, /validation\/V001/);
    console.log(
      `[2537 4/4] offline Flick plugins + capability refusal + independent consumer: PASS (pairs=${sha256(join(pairsOut, "component.wasm")).slice(0, 12)}, typed-dsl=${sha256(typedDslComponent).slice(0, 12)})`,
    );
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
}

await main();
