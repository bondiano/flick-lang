import assert from "node:assert/strict";
import { test } from "node:test";

import { controlled } from "../src/playground/control.ts";

/** A worker that answers only when the test tells it to. */
class Held {
  static readonly all: Held[] = [];
  onmessage: ((event: { readonly data: unknown }) => void) | null = null;
  onerror: unknown = null;
  ended = false;
  #asked = 0;

  constructor() {
    Held.all.push(this);
  }

  postMessage({ id }: { readonly id: number }): void {
    this.#asked = id;
  }

  terminate(): void {
    this.ended = true;
  }

  async answer(result: unknown): Promise<void> {
    this.onmessage?.({ data: { id: this.#asked, ok: true, result } });
    await new Promise((done) => { setTimeout(done, 0); });
  }
}

test("a program that another replaces leaves that one alone", async (t) => {
  const before = Object.getOwnPropertyDescriptor(globalThis, "Worker");
  Object.defineProperty(globalThis, "Worker", { value: Held, configurable: true });
  t.after(() => {
    if (before === undefined) Reflect.deleteProperty(globalThis, "Worker");
    else Object.defineProperty(globalThis, "Worker", before);
  });
  const start = (): Promise<string> => controlled.drive({ what: "start", module: "Main", source: "module Main", address: "", key: "" });
  const replaced = assert.rejects(start(), /terminated/);
  const second = start();
  await replaced;
  const [first, other] = Held.all;
  assert.ok(first !== undefined && other !== undefined);
  assert.deepEqual([first.ended, other.ended], [true, false]);

  await other.answer({});
  await other.answer({ packages: ["std", "machine"] });
  await other.answer({ ok: true, diagnostics: [] });
  await other.answer({ outcome: { kind: "value" } });
  await other.answer({ outcome: { kind: "debugger", text: "" } });
  await other.answer({ outcome: { kind: "debugger", text: "stopped" }, machineStep: null });
  assert.deepEqual(JSON.parse(await second), { at: "stopped", why: "stopped", output: "" });
  await controlled.drive({ what: "leave", module: "", source: "", address: "", key: "" });
  assert.equal(other.ended, true);
});
