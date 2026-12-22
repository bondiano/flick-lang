import assert from "node:assert/strict";
import { test } from "node:test";

import * as runtime from "@flick-lang/runtime/rt/atoms/atom";
import * as adapter from "../src/atoms.ts";

for (const [name, { atomAt, atomFamily }] of [["runtime", runtime], ["adapter", adapter]] as const) {
  test(`${name} cleans up an atom after its VM closes without re-entering the hash callback`, () => {
    // Deliver the first finalizer deterministically, without waiting for GC.
    const pending: Array<() => void> = [];
    const original = globalThis.FinalizationRegistry;
    globalThis.FinalizationRegistry = class<T> extends original<T> {
      readonly cleanup: (entry: T) => void;
      constructor(cleanup: (entry: T) => void) {
        super(cleanup);
        this.cleanup = cleanup;
      }
      override register(_target: object, entry: T): void {
        pending.push(() => this.cleanup(entry));
      }
    };
    try {
      let closed = false;
      const family = atomFamily({
        hash: (key: number) => {
          assert.ok(!closed, "execution closed");
          return key % 2;
        },
        $Eq: { eq: (a: number) => (b: number) => a === b },
      }, (key: number) => ({ key }));
      atomAt(family, 1);
      const kept = atomAt(family, 3);
      closed = true;
      const cleanup = pending.shift();
      assert.ok(cleanup);
      cleanup();
      const bucket = family.entries.get(1);
      assert.equal(bucket?.length, 1);
      assert.equal(bucket?.[0]?.ref.deref(), kept);
    } finally {
      globalThis.FinalizationRegistry = original;
    }
  });
}
