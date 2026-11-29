// RFC 6901 JSON Pointer URI fragments and RFC 6902 JSON Patch path validation.
import assert from "node:assert/strict";
import { test } from "node:test";

import { ok } from "../src/core/data.ts";
import { flickPatch } from "../src/rt/effect/Differ.ts";
import { flickApply } from "../src/rt/effect/JsonPatch.ts";
import { escapeToken, formatUriFragment, parseUriFragment, unescapeToken } from "../src/rt/effect/JsonPointer.ts";
import { tag } from "../src/tags.ts";

const ADD = tag("JsonPatch.Operation.Add");
const REMOVE = tag("JsonPatch.Operation.Remove");
const REPLACE = tag("JsonPatch.Operation.Replace");

const addOp = (path: string, value: unknown) => ({ _tag: ADD, _0: path, _1: value });
const removeOp = (path: string) => ({ _tag: REMOVE, _0: path });
const replaceOp = (path: string, value: unknown) => ({ _tag: REPLACE, _0: path, _1: value });

test("parseUriFragment percent-decodes before splitting on slash and validates tilde escapes", () => {
  // RFC 6901 §6: percent-decoding happens before splitting on `/`
  assert.deepEqual(parseUriFragment("#/teams%2Fname"), ["teams", "name"]);
  assert.deepEqual(parseUriFragment("#%2Fteams/name"), ["teams", "name"]);
  // `~1` decodes to `/` inside a single token; `~01` decodes to `~1`
  assert.deepEqual(parseUriFragment("#/teams~1name"), ["teams/name"]);
  assert.deepEqual(parseUriFragment("#/a~01b"), ["a~1b"]);
  assert.deepEqual(parseUriFragment("#/caf%C3%A9"), ["café"]);
  assert.deepEqual(parseUriFragment("#"), []);
  assert.deepEqual(parseUriFragment(""), []);
  assert.deepEqual(parseUriFragment("#/"), [""]);

  // Malformed `~` escapes and unencoded URI characters return None (null/undefined)
  assert.equal(parseUriFragment("#/a~2b") ?? null, null);
  assert.equal(parseUriFragment("#/a~") ?? null, null);
  assert.equal(parseUriFragment("#/%7E2") ?? null, null);
  assert.equal(parseUriFragment("#/a b") ?? null, null);
  assert.equal(parseUriFragment("#/a#b") ?? null, null);
  assert.equal(parseUriFragment("#/%") ?? null, null);
  assert.equal(parseUriFragment("nope") ?? null, null);

  // formatUriFragment matches Effect/Go URI encoding and round-trips
  const tokens = ["users", "a/b", "c~d", "a:b", "a#b", "Rate%"];
  const formatted = formatUriFragment(tokens);
  assert.equal(formatted, "#/users/a~1b/c~0d/a:b/a%23b/Rate%25");
  assert.deepEqual(parseUriFragment(formatted), tokens);
  assert.equal(escapeToken("a/b~c"), "a~1b~0c");
  assert.equal(unescapeToken("a~1b~0c"), "a/b~c");
});

test("JsonPatch.apply enforces RFC 6901 array index grammar at terminal and intermediate steps", () => {
  const arr = ["A", "B"];

  // Leading zero and empty token must fail on arrays for all operations
  assert.equal(flickApply([removeOp("/01")], arr)._tag, "Failure");
  assert.equal(flickApply([addOp("/01", "X")], arr)._tag, "Failure");
  assert.equal(flickApply([replaceOp("/01", "X")], arr)._tag, "Failure");
  assert.equal(flickApply([removeOp("/")], arr)._tag, "Failure");
  assert.equal(flickApply([addOp("/", "X")], arr)._tag, "Failure");
  assert.equal(flickApply([replaceOp("/", "X")], arr)._tag, "Failure");

  // Other non-RFC-6901 numeric strings must fail on arrays
  for (const bad of ["/00", "/-0", "/+1", "/ 0", "/1e0", "/0x1"]) {
    assert.equal(flickApply([removeOp(bad)], arr)._tag, "Failure", `expected failure for ${bad}`);
  }

  // `-` is valid only for terminal `add`
  assert.equal(flickApply([removeOp("/-")], arr)._tag, "Failure");
  assert.equal(flickApply([replaceOp("/-", "X")], arr)._tag, "Failure");

  // Intermediate array steps enforce the exact same grammar
  const nested = [{ x: 1 }, { x: 2 }];
  assert.equal(flickApply([replaceOp("/01/x", 9)], nested)._tag, "Failure");
  assert.equal(flickApply([removeOp("/01/x")], nested)._tag, "Failure");
  assert.equal(flickApply([addOp("/01/y", 9)], nested)._tag, "Failure");
  assert.equal(flickApply([replaceOp("//x", 9)], nested)._tag, "Failure");
  assert.equal(flickApply([removeOp("//x")], nested)._tag, "Failure");
  assert.equal(flickApply([addOp("/-/x", 9)], nested)._tag, "Failure");

  // Malformed tilde escapes fail in patch paths
  assert.equal(flickApply([addOp("/a~2b", 1)], {})._tag, "Failure");
  assert.equal(flickApply([removeOp("/a~")], { "a~": 1 })._tag, "Failure");
});

test("JsonPatch.apply preserves valid array indices, append `-`, empty object keys, and escapes", () => {
  const arr = ["A", "B"];
  const rem1 = flickApply([removeOp("/1")], arr);
  assert.equal(rem1._tag, "Success");
  if (rem1._tag === "Success") assert.deepEqual(rem1.success, ["A"]);

  const rem0 = flickApply([removeOp("/0")], arr);
  assert.equal(rem0._tag, "Success");
  if (rem0._tag === "Success") assert.deepEqual(rem0.success, ["B"]);

  const append = flickApply([addOp("/-", "C")], arr);
  assert.equal(append._tag, "Success");
  if (append._tag === "Success") assert.deepEqual(append.success, ["A", "B", "C"]);

  const rep = flickApply([replaceOp("/1", "Z")], arr);
  assert.equal(rep._tag, "Success");
  if (rep._tag === "Success") assert.deepEqual(rep.success, ["A", "Z"]);

  const nested = flickApply([replaceOp("/0/x", 9)], [{ x: 1 }]);
  assert.equal(nested._tag, "Success");
  if (nested._tag === "Success") assert.deepEqual(nested.success, [{ x: 9 }]);

  // Empty-string object member `""` via `"/"`, and `"01"` / `"teams/name"` object members
  const objReplace = flickApply([replaceOp("/", "v2")], { "": "v1" });
  assert.equal(objReplace._tag, "Success");
  if (objReplace._tag === "Success") assert.deepEqual(objReplace.success, { "": "v2" });

  const objRemove = flickApply([removeOp("/")], { "": "v1", keep: 1 });
  assert.equal(objRemove._tag, "Success");
  if (objRemove._tag === "Success") assert.deepEqual(objRemove.success, { keep: 1 });

  const objZeroOne = flickApply([removeOp("/01")], { "01": "x", keep: 1 });
  assert.equal(objZeroOne._tag, "Success");
  if (objZeroOne._tag === "Success") assert.deepEqual(objZeroOne.success, { keep: 1 });

  const objEscaped = flickApply([replaceOp("/teams~1name", "new")], { "teams/name": "old" });
  assert.equal(objEscaped._tag, "Success");
  if (objEscaped._tag === "Success") assert.deepEqual(objEscaped.success, { "teams/name": "new" });
});

test("Differ.flickPatch enforces RFC 6901 array index grammar", () => {
  const codec = { kind: "json", encode: (v: unknown) => ok(v), decode: (v: unknown) => ok(v) };
  assert.throws(() => flickPatch(["A", "B"], [{ op: "remove", path: "/01" }], { codec }));
  assert.throws(() => flickPatch(["A", "B"], [{ op: "remove", path: "/" }], { codec }));
});
