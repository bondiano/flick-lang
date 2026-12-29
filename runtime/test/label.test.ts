import assert from "node:assert/strict";
import { test } from "node:test";

import { label } from "../src/core/label.ts";

test("user-defined labels preserve a value's prototype and never replace a name", () => {
  class Gauge {
    readonly value = 4;
  }
  const input = new Gauge();
  const output = label("App.level", input);
  assert.ok(output instanceof Gauge);
  assert.equal(Reflect.get(output, "label"), "App.level");
  assert.equal(output.value, 4);
  assert.equal(Reflect.has(input, "label"), false);
  assert.ok(Object.isFrozen(output));
  assert.equal(label("Another.name", output), output);
});
