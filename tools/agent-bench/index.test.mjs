import assert from "node:assert/strict";
import { resolve } from "node:path";
import test from "node:test";

import { measure, modes } from "./index.mjs";
import { scenarios } from "./scenarios.mjs";
import { Session } from "./session.mjs";

test("a request sends again all that was said before it", async () => {
  const session = new Session("12345", async () => "abc");
  const calls = [{ name: "x", arguments: {} }];
  const asked = JSON.stringify(calls).length;
  assert.deepEqual(await session.turn(calls), ["abc"]);
  await session.turn("bye");
  assert.deepEqual(session.counts, {
    turns: 2,
    calls: 1,
    input: 5 + asked + 3,
    cached: 5,
    output: asked + 3,
  });
});

test("an edit replaces lines that were read, each once in the file", async () => {
  const session = new Session("", async () => "a\nx\nb\nx\nc");
  assert.throws(() => session.edits("a\nx", "a\ny"), /has not seen: x/);
  await session.turn([{ name: "read", arguments: {} }]);
  assert.deepEqual(session.edits("a\nx\nb\nx\nc", "a\nx\nb\ny\nc\nd"), [
    { old: "b\nx", new: "b\ny" },
    { old: "c", new: "c\nd" },
  ]);
  assert.deepEqual(session.edits("a\nb", "a\nb"), []);
});

// What the README says of the modes. Bytes change with any text of a tool.
const EXPECTED = {
  mechanical: { first: [false, false, true, true], turns: [6, 6, 4, 4] },
  effect: { first: [false, false, false, false], turns: [10, 10, 8, 7] },
  twice: { first: [false, false, false, false], turns: [6, 6, 6, 6] },
};

for (const [task, expected] of Object.entries(EXPECTED))
  test(`${task}: every mode ends right`, { skip: !process.env.FLICK_BIN }, async () => {
    const found = [];
    for (const mode of Object.values(modes))
      found.push(await measure(resolve(process.env.FLICK_BIN), scenarios[task], mode));
    assert.deepEqual(found.map((m) => m.final), [true, true, true, true]);
    assert.deepEqual(
      { first: found.map((m) => m.first), turns: found.map((m) => m.turns) },
      expected,
    );
  });
