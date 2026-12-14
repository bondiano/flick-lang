// Validates contextual TextMate scopes for the `erased` witness parameter
// modifier in type signatures while keeping `erased` ordinary in bindings.

import assert from "node:assert/strict";
import { test } from "node:test";
import { scopesFor } from "./grammar-helper.mjs";

test("contextual erased witness modifier receives keyword scope in signatures", () => {
  assert.ok(
    scopesFor("minimum : Ord a => erased (NonEmptyEvidence s) -> Batch s a -> a", "erased").includes(
      "keyword.other.flick",
    ),
  );
  assert.ok(
    scopesFor("check : erased Witness -> Int", "erased").includes("keyword.other.flick"),
  );
  assert.ok(!scopesFor("let erased = 1", "erased").includes("keyword.other.flick"));
  assert.ok(!scopesFor("f : erased -> Int", "erased").includes("keyword.other.flick"));
});
