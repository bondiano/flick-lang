import assert from "node:assert/strict";
import { test } from "node:test";

import { WorkerHarness } from "./helpers/compiler-worker.ts";

const checked: Array<never> = [];

test("hover keeps compiler Markdown intact for every tooltip", async () => {
  const original = globalThis.Worker;
  globalThis.Worker = WorkerHarness as unknown as typeof Worker;
  WorkerHarness.instances = [];
  try {
    const bridge = await import(new URL("../src/playground/compiler.ts?hover-markdown", import.meta.url).href);
    const shown = { from: 4, to: 8, text: "```flick\nmain : Unit ->{} Unit\n```\n\nfrom `Main`\n\n**Documentation**" };
    const pending = bridge.hover("let main = 1", 5);
    const worker = WorkerHarness.instances[0];
    assert.ok(worker);
    worker.reply(worker.messages[0]!.id, shown);
    assert.deepEqual(await pending, shown);
  } finally {
    globalThis.Worker = original;
  }
});

test("canceled work waiting behind a busy compiler is never executed", { timeout: 1000 }, async () => {
  const original = globalThis.Worker;
  globalThis.Worker = WorkerHarness as unknown as typeof Worker;
  WorkerHarness.instances = [];
  try {
    const bridge = await import(new URL("../src/playground/compiler.ts?backpressure", import.meta.url).href);
    const firstController = new AbortController();
    const first = bridge.check("first", firstController.signal);
    const firstCanceled = assert.rejects(first, { name: "AbortError" });
    firstController.abort();
    await firstCanceled;
    const worker = WorkerHarness.instances[0];
    assert.ok(worker);

    const staleController = new AbortController();
    const stale = bridge.check("superseded", staleController.signal);
    const staleCanceled = assert.rejects(stale, { name: "AbortError" });
    staleController.abort();
    await staleCanceled;
    const latest = bridge.check("current", new AbortController().signal);
    assert.deepEqual(worker.messages.map(message => message.source), ["first"]);

    worker.reply(worker.messages[0]!.id, checked);
    assert.deepEqual(worker.messages.map(message => message.source), ["first", "current"]);
    worker.reply(worker.messages[1]!.id, checked);
    await latest;
  } finally {
    globalThis.Worker = original;
  }
});

test("a crashed compiler rejects active and queued callers and permits explicit recovery", { timeout: 1000 }, async () => {
  const original = globalThis.Worker;
  globalThis.Worker = WorkerHarness as unknown as typeof Worker;
  WorkerHarness.instances = [];
  try {
    const bridge = await import(new URL("../src/playground/compiler.ts?recovery", import.meta.url).href);
    const loading = bridge.load();
    const checking = bridge.check("queued", new AbortController().signal);
    const failures = Promise.all([
      assert.rejects(loading, /compiler offline/),
      assert.rejects(checking, /compiler offline/),
    ]);
    const failed = WorkerHarness.instances[0];
    assert.ok(failed);
    failed.crash();
    await failures;
    assert.equal(failed.terminated, true);

    const recovered = bridge.load();
    assert.equal(WorkerHarness.instances.length, 2);
    const replacement = WorkerHarness.instances[1];
    assert.ok(replacement);
    assert.equal(replacement.messages.length, 1);
    assert.equal(replacement.messages[0]!.action, "load");
    replacement.reply(replacement.messages[0]!.id, "0.1.0");
    await recovered;
  } finally {
    globalThis.Worker = original;
  }
});

test("Markdown of the compiler reads as plain text: a paragraph's lines join, code keeps its own", async () => {
  const { plain } = await import(new URL("../src/playground/compiler.ts?plain", import.meta.url).href);
  assert.equal(
    plain("A type other\nthan expected.\n\n- one\n- two\n\n```flick\nlet a = 1\nlet b = 2\n```\n"),
    "A type other than expected.\n\n- one\n- two\n\nlet a = 1\nlet b = 2",
  );
});
test("explainCode fetches static markdown, maps named codes, caches hits, and retries failed fetches", async () => {
  const originalFetch = globalThis.fetch;
  const calls: Array<string> = [];
  const md = "The signature needs `Log`.\n\n```flick\nload : Unit ->{Log} Unit\n```\n";
  const awaitMd = "Needs `Awaitable`.\n";
  let failOnce = true;

  globalThis.fetch = (async (input: string | URL | Request) => {
    const url = typeof input === "string" ? input : input instanceof URL ? input.href : input.url;
    calls.push(url);
    if (url === "/explain/E002.md") {
      return new Response(md, { status: 200 });
    }
    if (url === "/explain/E021.md") {
      return new Response(awaitMd, { status: 200 });
    }
    if (url === "/explain/T001.md") {
      if (failOnce) {
        failOnce = false;
        return new Response("server error", { status: 500 });
      }
      return new Response("Unknown name.\n", { status: 200 });
    }
    return new Response("Not found", { status: 404 });
  }) as typeof fetch;

  try {
    const bridge = await import(new URL("../src/playground/compiler.ts?explain-md", import.meta.url).href);
    assert.equal(await bridge.explainCode("FLICK-E002"), md.trim());
    // Cached hit does not re-fetch.
    assert.equal(await bridge.explainCode("E002"), md.trim());
    assert.equal(await bridge.explainCode("E-AWAITABLE-MISSING"), awaitMd.trim());
    assert.equal(await bridge.explainCode("FLICK-E-AWAITABLE-MISSING"), awaitMd.trim());
    // Invalid / plugin codes return "" without fetching.
    assert.equal(await bridge.explainCode("std/L001"), "");
    assert.equal(await bridge.explainCode("not-a-code"), "");
    // 404 returns "".
    assert.equal(await bridge.explainCode("FLICK-T999"), "");
    // Transient 5xx error rejects and evicts the cache entry so retry succeeds.
    await assert.rejects(bridge.explainCode("FLICK-T001"), /500/);
    assert.equal(await bridge.explainCode("FLICK-T001"), "Unknown name.");

    assert.deepEqual(calls, [
      "/explain/E002.md",
      "/explain/E021.md",
      "/explain/T999.md",
      "/explain/T001.md",
      "/explain/T001.md",
    ]);
  } finally {
    globalThis.fetch = originalFetch;
  }
});

test("editor IDE queries route through the shared compiler worker queue with AbortSignal", async () => {
  const original = globalThis.Worker;
  globalThis.Worker = WorkerHarness as unknown as typeof Worker;
  WorkerHarness.instances = [];
  try {
    const bridge = await import(new URL("../src/playground/compiler.ts", import.meta.url).href);
    const ideClient = await import(new URL("../src/playground/ide-client.ts", import.meta.url).href);
    const tokens = { types: ["function"], tokens: [{ from: 4, to: 8, type: "function" }] };
    const sig = { label: "f : Int -> Int", params: [{ from: 4, to: 7 }], active: 0 };
    const actions = [{ title: "Add sig", kind: "quickfix", edits: [{ from: 0, to: 0, text: "f : Int\n" }] }];

    const pTokens = ideClient.request({ action: "tokens", source: "let main = 1" });
    const pSig = bridge.signatureHelp("f (1)", 3);
    const pActions = bridge.codeActions("let x = 1", 0, 5);

    assert.equal(WorkerHarness.instances.length, 1);
    const worker = WorkerHarness.instances[0]!;
    assert.equal(worker.messages.length, 1);
    assert.equal(worker.messages[0]!.action, "tokens");
    worker.reply(worker.messages[0]!.id, tokens);
    assert.deepEqual(await pTokens, tokens);

    assert.equal(worker.messages[1]!.action, "signature");
    worker.reply(worker.messages[1]!.id, sig);
    assert.deepEqual(await pSig, sig);

    assert.equal(worker.messages[2]!.action, "actions");
    worker.reply(worker.messages[2]!.id, actions);
    assert.deepEqual(await pActions, actions);
  } finally {
    globalThis.Worker = original;
  }
});

test("aborting an active hover terminates the stuck worker and dispatches queued work on a fresh worker", { timeout: 1000 }, async () => {
  const original = globalThis.Worker;
  globalThis.Worker = WorkerHarness as unknown as typeof Worker;
  WorkerHarness.instances = [];
  try {
    const bridge = await import(new URL("../src/playground/compiler.ts?abort-active-hover", import.meta.url).href);
    const hoverController = new AbortController();
    const stuckHover = bridge.hover("let main = 1", 4, hoverController.signal);
    const queuedDef = bridge.definition("let main = 1", 4);

    const firstWorker = WorkerHarness.instances[0];
    assert.ok(firstWorker);
    assert.equal(firstWorker.messages.length, 1);
    assert.equal(firstWorker.messages[0]!.action, "hover");

    const canceled = assert.rejects(stuckHover, { name: "AbortError" });
    hoverController.abort();
    await canceled;
    assert.equal(firstWorker.terminated, true);

    assert.equal(WorkerHarness.instances.length, 2);
    const freshWorker = WorkerHarness.instances[1];
    assert.ok(freshWorker);
    assert.equal(freshWorker.messages.length, 1);
    assert.equal(freshWorker.messages[0]!.action, "definition");
    const target = { kind: "local" as const, from: 4, to: 8 };
    freshWorker.reply(freshWorker.messages[0]!.id, target);
    assert.deepEqual(await queuedDef, target);
  } finally {
    globalThis.Worker = original;
  }
});

test("backend worker is spawned lazily on the main thread via MessageChannel and reports 404 stale assets", { timeout: 1000 }, async () => {
  const originalWorker = globalThis.Worker;
  const originalFetch = globalThis.fetch;
  globalThis.Worker = WorkerHarness as unknown as typeof Worker;
  WorkerHarness.instances = [];
  try {
    const bridge = await import(new URL("../src/playground/compiler.ts?backend-port", import.meta.url).href);
    const pending = bridge.check("let x = 1", new AbortController().signal);
    assert.equal(WorkerHarness.instances.length, 1);
    const compiler = WorkerHarness.instances[0]!;
    // Request a backend port as the compiler worker does on first emit.
    compiler.emit({ backendPortRequest: 1, pinUrl: "/pin.json", wasmUrl: "/comp.wasm" });
    assert.equal(WorkerHarness.instances.length, 2);
    const backend = WorkerHarness.instances[1]!;
    assert.match(String(backend.url), /backend\.worker\.ts$/);

    const attachMsg = backend.rawMessages[0]!;
    assert.deepEqual(attachMsg.data, { action: "attach_port", id: 0, pinUrl: "/pin.json", wasmUrl: "/comp.wasm" });
    assert.equal(attachMsg.transfer.length, 1);
    const readyMsg = compiler.rawMessages.at(-1)!;
    assert.deepEqual(readyMsg.data, { backendPortReady: 1 });
    assert.equal(readyMsg.transfer.length, 1);

    // An empty script-load error on the backend worker probes HTTP status and reports 404 cleanly.
    globalThis.fetch = (async () => new Response("Not found", { status: 404 })) as typeof fetch;
    backend.onerror?.({ filename: "https://flick-lang.dev/_astro/backend.worker-OLD.js" });
    await new Promise((resolve) => setTimeout(resolve, 20));
    assert.equal(backend.terminated, true);
    const errMsg = compiler.rawMessages.at(-1)!;
    assert.equal(typeof (errMsg.data as { backendPortError?: string }).backendPortError, "string");
    assert.match((errMsg.data as { backendPortError: string }).backendPortError, /HTTP 404.*reload/i);

    // A fresh port request respawns cleanly, and crashing the compiler tears down its backend worker too.
    compiler.emit({ backendPortRequest: 2 });
    assert.equal(WorkerHarness.instances.length, 3);
    const respawned = WorkerHarness.instances[2]!;
    assert.equal(respawned.terminated, false);
    const crashed = assert.rejects(pending, /compiler offline/);
    compiler.crash();
    await crashed;
    assert.equal(respawned.terminated, true);
  } finally {
    globalThis.Worker = originalWorker;
    globalThis.fetch = originalFetch;
  }
});
