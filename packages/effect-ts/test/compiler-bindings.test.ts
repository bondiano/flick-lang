import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

const root = new URL("../../../", import.meta.url);
const read = (path: string) => readFileSync(new URL(path, root), "utf8");
import policy from "../compiler-bindings.json" with { type: "json" };
import adapter from "../package.json" with { type: "json" };

test("binding routes are unique and name the native module of a key", () => {
  const routes = new Map(policy.routes.map(([from, native]) => [from, native]));
  assert.equal(routes.size, policy.routes.length);
  assert.equal(routes.get("flick:Option"), "@flick-lang/runtime/rt/effect/Option");
  assert.equal(routes.get("flick:Stream"), "@flick-lang/runtime/rt/effect/Stream");
  assert.equal(routes.get("flick:SynchronizedRef"), "@flick-lang/runtime/rt/effect/SynchronizedRef");
  assert.equal(routes.has("flick:PubSub"), false);
  for (const key of routes.keys()) {
    assert.doesNotMatch(key ?? "", /^flick:(?:ui|reactivity)(?:\/|$)/);
  }
});

test("UI is independent of the adapter and the native kernel", () => {
  assert.doesNotMatch(JSON.stringify(adapter), /react(?:-dom)?["/]|dist\/ui\//);
  assert.doesNotMatch(read("runtime/rt_exports.txt"), /\/(?:ui|reactivity)\/|\/rt (?:atom|form)[A-Z]/);
});

test("the compiler interprets package metadata without module-specific tables", () => {
  const source = ["flick-core/src/effects.rs", "flick-backend-support/src/effects.rs"]
    .map((file) => read(file).split("#[cfg(test)]")[0] ?? "")
    .join("\n");
  assert.ok(!source.includes('"@flick-lang/'));
  for (const table of ["IN_RT", "IN_CORE", "UI_IN_RT", "RT_EXPORTS"]) {
    assert.ok(!source.includes(`const ${table}`));
  }
  assert.ok(!read("flick-core/Cargo.toml").includes("effect_surface"));
  assert.ok(!read("flick-backend-support/Cargo.toml").includes("effect_surface"));
  assert.ok(!read("backends/js/Cargo.toml").includes("effect_surface"));
});
