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
test("explainCode preserves compiler Markdown fences and inline code spans", async () => {
  const original = globalThis.Worker;
  globalThis.Worker = WorkerHarness as unknown as typeof Worker;
  WorkerHarness.instances = [];
  try {
    const bridge = await import(new URL("../src/playground/compiler.ts?explain-md", import.meta.url).href);
    const md = "The signature needs `Log`.\n\n```flick\nload : Unit ->{Log} Unit\n```\n";
    const pending = bridge.explainCode("FLICK-E002");
    const worker = WorkerHarness.instances[0];
    assert.ok(worker);
    worker.reply(worker.messages[0]!.id, md);
    assert.equal(await pending, md.trim());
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
