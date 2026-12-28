import assert from "node:assert/strict";
import { test } from "node:test";

import { browserMount } from "../src/rt/browser.ts";

// Empty views require only a fragment and delegated listeners. Track the
// listener signal directly to check release without a browser dependency.
test("mount owns a single listener scope and releases it on close", (t) => {
  const view = Object.assign(new EventTarget(), { AbortController });
  const doc = {
    defaultView: view,
    createDocumentFragment: () => ({ childNodes: [], firstChild: null }),
  };
  const signals = new Set<AbortSignal>();
  let removed = 0;
  const container = {
    ownerDocument: doc,
    getAttribute: () => null,
    querySelectorAll: () => [],
    replaceChildren(...children: unknown[]) {
      if (!children.length) removed++;
    },
    addEventListener(_name: string, _fn: unknown, options: { signal: AbortSignal }) {
      signals.add(options.signal);
    },
  };
  const original = Object.getOwnPropertyDescriptor(globalThis, "document");
  Object.defineProperty(globalThis, "document", {
    configurable: true,
    value: { getElementById: (id: string) => id === "root" ? container : null },
  });
  t.after(() => {
    if (original) Object.defineProperty(globalThis, "document", original);
    else Reflect.deleteProperty(globalThis, "document");
  });
  const config = {
    id: "root",
    app: { view: () => [] },
    project: () => () => [],
    validate: () => assert.fail("empty views have no attributes"),
    execute: () => assert.fail("view construction cannot issue a command"),
  };
  assert.throws(() => browserMount({ ...config, id: "unknown" }), /Missing browser root/);
  const close = browserMount(config);
  assert.throws(() => browserMount(config), /already mounted/);
  assert.equal(signals.size, 1);
  const [signal] = signals;
  assert.equal(signal?.aborted, false);
  close();
  close();
  assert.equal(signal?.aborted, true);
  assert.equal(removed, 1);
  browserMount(config)();
  assert.equal(signals.size, 2);
  assert.equal(removed, 2);
});
