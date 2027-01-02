/* oxlint-disable unicorn/consistent-function-scoping, typescript/no-unsafe-type-assertion -- generators that return a call are what the compiler emits */
// The operations of `provide S impl` on the kernel of `effect = "rt"`.
import assert from "node:assert/strict";
import { test } from "node:test";

import { type Run, fail, handle, operation, raise, service, tryWith, yieldNow } from "../src/rt/kernel.ts";
import { root } from "./rt-support.ts";

const Ask = service("Test.Ask");
const ask = operation(Ask, "ask", 1) as (u: undefined) => unknown;

test("the typed failure of a record's operation is the caller's, at once and after a wait", async () => {
  const fails = (): unknown => raise(fail("from the record"));
  const waits = function* (): Run {
    yield yieldNow();
    return fails();
  };
  const exits = await Promise.all([fails, waits].map((arm) =>
    root(() =>
      handle(
        [[Ask, [["ask", arm, "record", 0, 1]]]],
        () => tryWith(() => ask(undefined), (e) => () => `inner: ${String(e)}`),
        undefined,
        undefined,
      ),
    ),
  ));
  assert.deepEqual(exits.map((exit) => exit.value), ["inner: from the record", "inner: from the record"]);
});
