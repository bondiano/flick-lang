// Validates contextual TextMate scopes for `linear` and `affine` ownership
// modifiers on declarations and type binders.

import assert from "node:assert/strict";
import { test } from "node:test";
import { scopesFor } from "./grammar-helper.mjs";

test("contextual linear and affine ownership modifiers receive keyword scopes", () => {
  assert.ok(scopesFor("linear type Upload s p", "linear").includes("keyword.other.flick"));
  assert.ok(scopesFor("affine type Owned a", "affine").includes("keyword.other.flick"));
  assert.ok(scopesFor("opaque linear unboxed type Token = Token Int", "linear").includes("keyword.other.flick"));
  assert.ok(scopesFor("map : forall (linear a) (affine b). a -> b", "linear").includes("keyword.other.flick"));
  assert.ok(scopesFor("map : forall (linear a) (affine b). a -> b", "affine").includes("keyword.other.flick"));
  assert.ok(!scopesFor("let linear = 1", "linear").includes("keyword.other.flick"));
  assert.ok(!scopesFor("let affine = 2", "affine").includes("keyword.other.flick"));
});
