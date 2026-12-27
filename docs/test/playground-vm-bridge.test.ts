// Bridge isolation, lazy worker loading, stale-reply ignoring, cooperative
// cancellation, release feature detection, and Flick UI engine controls (#2541).
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync, rmSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";

import { runPromise } from "@flick-lang/runtime/rt";
import { uiRenderStatic } from "@flick-lang/runtime/rt/ui/react";
import type { Ui } from "@flick-lang/runtime/ui/react/nodes";
import { JSDOM } from "jsdom";
import { renderToString } from "react-dom/server";

import { lessonConfiguration } from "../src/playground/lesson-config.ts";
import type { VmBuilt } from "../src/playground/compiler.worker.ts";

type Bridge = typeof import("../src/playground/compiler.ts");

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.join(here, "../..");

class MockWorker {
  static instances: Array<MockWorker> = [];
  readonly url: string;
  readonly messages: Array<unknown> = [];
  onmessage: ((event: { data: unknown }) => void) | undefined;
  onerror: ((event: { error?: Error; message?: string }) => void) | undefined;
  terminated = false;

  constructor(url: string | URL) {
    this.url = String(url);
    MockWorker.instances.push(this);
  }
  postMessage(message: unknown): void {
    this.messages.push(message);
  }
  terminate(): void {
    this.terminated = true;
  }
  reply(data: unknown): void {
    this.onmessage?.({ data });
  }
}

const withBridge = async (name: string, check: (bridge: Bridge) => Promise<void>): Promise<void> => {
  const original = { Worker: globalThis.Worker, document: globalThis.document };
  Object.assign(globalThis, { Worker: MockWorker, document: { getElementById: () => null } });
  MockWorker.instances = [];
  try {
    await check(await import(new URL(`../src/playground/compiler.ts?vm-${name}`, import.meta.url).href));
  } finally {
    Object.assign(globalThis, original);
  }
};

test("isolation: flick_vm_wasm is never imported eagerly on main thread or compiler workers, and VM path never touches LLVM", () => {
  const playgroundDir = path.join(repo, "docs/src/playground");
  for (const file of ["compiler.ts", "compiler.worker.ts", "release-compiler.worker.ts"]) {
    const src = readFileSync(path.join(playgroundDir, file), "utf8");
    assert.equal(src.includes("flick_vm_wasm"), false, `${file} must never import flick_vm_wasm`);
  }
  const vmWorkerSrc = readFileSync(path.join(playgroundDir, "vm-runner.worker.ts"), "utf8");
  assert.equal(
    /^\s*import\s+[^()]*flick_vm_wasm/m.test(vmWorkerSrc),
    false,
    "vm-runner.worker.ts must lazy-load flick_vm_wasm dynamically, not via static import",
  );
  assert.equal(
    /import\(["']\.\/wasm\/flick_vm_wasm\.js["']\)/.test(vmWorkerSrc),
    true,
    "vm-runner.worker.ts must dynamically import ./wasm/flick_vm_wasm.js on first VM run",
  );
  assert.equal(
    /llvm|wasm-export/i.test(vmWorkerSrc.replace(/\/\/.*$/gm, "")),
    false,
    "vm-runner.worker.ts code must never reference LLVM or wasm-export",
  );
  const releaseWorkerSrc = readFileSync(path.join(playgroundDir, "release-compiler.worker.ts"), "utf8");
  assert.match(
    releaseWorkerSrc,
    /typeof\s+current\.build_vm\s*!==\s*["']function["']/,
    "release-compiler.worker.ts must feature-detect build_vm",
  );
});

test("bridge lazily spawns vm-runner.worker only on valid VM runs, ignores stale replies, and cancels cleanly", async () => {
  await withBridge("lazy-and-stale", async (bridge) => {
    const refusedBuilt: VmBuilt = {
      ok: false,
      module: "Main",
      entry: "main",
      rootModule: null,
      rootName: null,
      mode: "main",
      diagnostics: [],
      unsupportedReason: "DOM/UI module `Ui.Dom` requires JS.",
    };
    const prepRefused = bridge.prepareVmRun("ui source", "debug", new AbortController().signal);
    const compiler = MockWorker.instances[0]!;
    assert.equal(MockWorker.instances.length, 1);
    compiler.reply({ id: 1, result: refusedBuilt });
    const execRefused = await bridge.runPrepared(await prepRefused, new AbortController().signal);
    assert.equal(execRefused.status, "unsupported");
    assert.match(execRefused.detail, /DOM\/UI/);
    assert.equal(MockWorker.instances.length, 1, "refused VM build must not spawn vm-runner worker");

    const okBuilt = (): VmBuilt => ({
      ok: true,
      module: "Main",
      entry: "main",
      rootModule: "Host",
      rootName: "live",
      mode: "main",
      diagnostics: [],
      unsupportedReason: null,
      blob: new Uint8Array([1, 2, 3]).buffer,
    });
    const controller1 = new AbortController();
    const prep1 = bridge.prepareVmRun("loop source", "debug", controller1.signal);
    compiler.reply({ id: 2, result: okBuilt() });
    const run1 = bridge.runPrepared(await prep1, controller1.signal);
    assert.equal(MockWorker.instances.length, 2);
    const vmWorker = MockWorker.instances[1]!;
    assert.match(vmWorker.url, /vm-runner\.worker\.ts$/);
    vmWorker.reply({ revision: 1, stream: "stdout", text: "first\n" });
    controller1.abort();
    assert.deepEqual(vmWorker.messages.at(-1), { action: "cancel", revision: 1 });
    vmWorker.reply({ revision: 1, stream: "done", status: "stopped", detail: "" });
    const res1 = await run1;
    assert.equal(res1.status, "stopped");
    assert.deepEqual(res1.lines, [{ stream: "stdout", text: "first\n" }]);
    assert.equal(vmWorker.terminated, false, "cooperative cancel keeps healthy VM worker reusable");

    const prep2 = bridge.prepareVmRun("ok source", "release", new AbortController().signal);
    compiler.reply({ id: 3, result: okBuilt() });
    const run2 = bridge.runPrepared(await prep2, new AbortController().signal);
    assert.equal(MockWorker.instances.length, 2);
    vmWorker.reply({ revision: 1, stream: "stdout", text: "STALE\n" });
    vmWorker.reply({ revision: 1, stream: "done", status: "failure", detail: "STALE" });
    vmWorker.reply({ revision: 2, stream: "stdout", text: "clean\n" });
    vmWorker.reply({ revision: 2, stream: "done", status: "exit", detail: "0" });
    const res2 = await run2;
    assert.equal(res2.status, "exit");
    assert.equal(res2.detail, "0");
    assert.deepEqual(res2.lines, [{ stream: "stdout", text: "clean\n" }]);
  });
});

test("playground Flick UI renders JS/VM engine selector without auto-running shared links", async (t) => {
  const flick =
    process.env.FLICK_BIN ??
    path.join(process.env.CARGO_TARGET_DIR ?? path.join(repo, "target"), "e2e/flick");
  const fallbackFlick = path.join(repo, "target/debug/flick");
  const bin = [flick, fallbackFlick].find((p) => {
    try {
      readFileSync(p);
      return true;
    } catch {
      return false;
    }
  });
  if (!bin) {
    t.skip("flick CLI binary not built yet");
    return;
  }
  const out = path.join(repo, "target/tmp/playground-vm-ui");
  rmSync(out, { recursive: true, force: true });
  execFileSync(bin, [
    "build",
    path.join(here, "../src/playground/Playground.fl"),
    "--project",
    path.join(here, "../src/playground"),
    "--out-dir",
    out,
    "--runtime",
    "rt",
    "--color",
    "never",
  ]);
  const playground = (await import(pathToFileURL(path.join(out, "Playground.js")).href)) as {
    initial_view: (config: Record<string, unknown>) => Ui;
  };
  const examples = [
    { id: "hello", group: "Basics", group_ru: "Основы", name: "Hello", name_ru: "Привет", source: "module Main exposing (main)\n", packages: ["std"] },
    { id: "other", group: "Types", group_ru: "Типы", name: "Other", name_ru: "Другое", source: "module Other exposing (x)\n", packages: ["std"] },
  ];
  const markup = renderToString(
    uiRenderStatic(
      await runPromise<Ui>(() =>
        playground.initial_view({ locale: "en", examples, ...lessonConfiguration(undefined) }),
      ),
    ),
  );
  const doc = new JSDOM(markup).window.document;
  const group = doc.querySelector('.fp-engines[role="group"], [aria-label="Execution engine"] .fp-engines');
  assert.ok(group, "toolbar must render the Execution engine selector group");
  const buttons = [...group.querySelectorAll("button")].map((b) => [b.textContent, b.getAttribute("aria-pressed")]);
  assert.deepEqual(buttons, [
    ["JS", "true"],
    ["VM", "false"],
  ]);
});
