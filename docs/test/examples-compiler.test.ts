import assert from "node:assert/strict";
import { test } from "node:test";

import {
  cleanGoOutput,
  cleanJsOutput,
  hasVisibleEmittableDecl,
  isSkippedFenceMeta,
  isTopLevelVisibleSnippet,
  snippetKey,
  toPlaygroundCandidate,
  unhideSource,
  visibleSource,
} from "../examples-compiler.mjs";
import { toPlaygroundSource } from "../src/widgets/browser.ts";

test("unhideSource and visibleSource separate hidden setup lines from reader code", () => {
  const raw = [
    "# module Demo exposing (..)",
    "#",
    "double : Int -> Int",
    "let double x = x * 2",
  ].join("\n");
  assert.equal(
    unhideSource(raw),
    "module Demo exposing (..)\n\ndouble : Int -> Int\nlet double x = x * 2",
  );
  assert.equal(visibleSource(raw), "double : Int -> Int\nlet double x = x * 2");
});

test("isSkippedFenceMeta skips fail and ignore blocks while keeping keep blocks", () => {
  assert.equal(isSkippedFenceMeta("fail"), true);
  assert.equal(isSkippedFenceMeta("fail T010"), true);
  assert.equal(isSkippedFenceMeta("ignore checked as one project"), true);
  assert.equal(isSkippedFenceMeta("keep"), false);
  assert.equal(isSkippedFenceMeta(null), false);
  assert.equal(isSkippedFenceMeta(""), false);
});

test("hasVisibleEmittableDecl filters bare signatures and mid-function fragments", () => {
  assert.equal(hasVisibleEmittableDecl("show_id : UserId -> String"), false);
  assert.equal(hasVisibleEmittableDecl("type alias UserId = String"), false);
  assert.equal(
    hasVisibleEmittableDecl("type alias User = { name : String }\n  deriving (Eq, Json)"),
    true,
  );
  assert.equal(hasVisibleEmittableDecl("type Color = Red | Blue"), true);
  assert.equal(hasVisibleEmittableDecl("  match user with\n  | None -> ()"), false);
  assert.equal(isTopLevelVisibleSnippet("  let x = 1"), false);
  assert.equal(hasVisibleEmittableDecl("let answer = 42"), true);
  assert.equal(hasVisibleEmittableDecl('test "adds" { assert (1 + 1 == 2) }'), true);
});

test("cleanJsOutput strips sourceMappingURL and rejects import-only boilerplate", () => {
  assert.equal(
    cleanJsOutput('import * as $rt from "@flick-lang/runtime/rt";\n//# sourceMappingURL=x'),
    null,
  );
  assert.equal(
    cleanJsOutput("export const answer = 42;\n//# sourceMappingURL=data:application/json;base64,xx"),
    "export const answer = 42;",
  );
});

test("cleanGoOutput strips //line directives and rejects empty module boilerplate", () => {
  const emptyGo = [
    "//line Main.fl:1",
    "package main",
    "",
    'import "flick.app/flickrt"',
    "",
    "var _ = flickrt.Unit",
    "",
    "func init_Main() {}",
  ].join("\n");
  assert.equal(cleanGoOutput(emptyGo), null);

  const realGo = [
    "//line Main.fl:1",
    "package main",
    "",
    'import "flick.app/flickrt"',
    "",
    "var _ = flickrt.Unit",
    "",
    "//line Main.fl:3",
    "func double(x int64) int64 { return x * 2 }",
    "",
    "func init_Main() {}",
  ].join("\n");
  assert.equal(
    cleanGoOutput(realGo),
    'package main\n\nimport "flick.app/flickrt"\n\nvar _ = flickrt.Unit\n\nfunc double(x int64) int64 { return x * 2 }',
  );
});

test("toPlaygroundCandidate and browser toPlaygroundSource normalize module headers identically", () => {
  const withModule = '// leading comment\n@when(target = "js")\nprivate module Demo exposing (x)\n\nlet x = 1';
  const withoutModule = "// comment\nimport Json\n\nlet x = 1";

  for (const input of [withModule, withoutModule]) {
    assert.equal(toPlaygroundSource(input), toPlaygroundCandidate(input));
  }
  assert.match(toPlaygroundCandidate(withModule), /^\/\/ leading comment\n@when\(target = "js"\)\nmodule Main exposing \(x\)/);
  assert.match(toPlaygroundCandidate(withoutModule), /^\/\/ comment\n\nmodule Main exposing \(\.\.\)\n\nimport Json/);
});

test("snippetKey distinguishes identical visible snippets with different hidden context", () => {
  const visible = "let run () = fetch ()";
  assert.notEqual(
    snippetKey(visible, "let fetch () = 1\nlet run () = fetch ()"),
    snippetKey(visible, 'let fetch () = "ok"\nlet run () = fetch ()'),
  );
});
