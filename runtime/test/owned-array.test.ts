import assert from "node:assert/strict";
import { test } from "node:test";

import {
  ownedArrayFromList,
  ownedArrayIntoList,
  ownedArrayJoin,
  ownedArrayShare,
  ownedArraySplitAt,
  ownedArrayStorageLength,
} from "../src/core/owned_array.ts";

test("a shared array gives its storage and not a copy, an empty one too", () => {
  for (const source of [[1, 2, 3], []]) {
    const arr = ownedArrayFromList(source);
    assert.notEqual(arr.backing.slots, source);
    assert.equal(ownedArrayShare(arr), arr.backing.slots);
    assert.notEqual(ownedArrayIntoList(arr), arr.backing.slots);
  }
});

test("a part knows the length of the whole storage", () => {
  const whole = ownedArrayFromList([1, 2, 3]);
  const [left, right] = ownedArraySplitAt(whole, 1);
  for (const part of [left, right]) assert.deepEqual(ownedArrayStorageLength(part), [3, part]);
  const [code, joined] = ownedArrayJoin(left, right);
  assert.equal(code, 0);
  assert.deepEqual(joined, whole);
  assert.equal(ownedArrayShare(joined), whole.backing.slots);
});
