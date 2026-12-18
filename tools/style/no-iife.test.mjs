import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { findIife, rustFiles, stripComments } from "./no-iife.mjs";

test("the repository scan skips only the root docs/research tree", (t) => {
  const repo = mkdtempSync(path.join(tmpdir(), "flick-style-"));
  t.after(() => rmSync(repo, { recursive: true, force: true }));
  const kept = ["docs/tour", "examples/research", "examples/docs/research"];
  for (const dir of [...kept, "docs/research/notes"]) {
    mkdirSync(path.join(repo, dir), { recursive: true });
    writeFileSync(path.join(repo, dir, "sample.rs"), "");
  }
  assert.deepEqual(
    rustFiles(repo).sort(),
    kept.map((dir) => path.join(repo, dir, "sample.rs")).sort(),
  );
});

test("flags a block IIFE used as try/finally", () => {
  const src = `fn f() -> Result<i32, ()> {
    let result = (|| {
        if false { return Err(()); }
        Ok(1)
    })();
    result
}
`;
  assert.deepEqual(
    findIife(src).map((h) => h.line),
    [2],
  );
});

test("flags a one-line expression IIFE", () => {
  assert.deepEqual(
    findIife("let n = (|| 42)();\n").map((h) => h.line),
    [1],
  );
  assert.deepEqual(
    findIife("let n = (move || 42)();\n").map((h) => h.line),
    [1],
  );
});

test("ignores delayed closures and and_then", () => {
  const src = `
    let a = || 1;
    let b = x.and_then(|| Ok(1));
    let c = x.unwrap_or_else(|| 0);
    let d = LazyLock::new(|| expensive());
    x.map(|v| v + 1);
`;
  assert.deepEqual(findIife(src), []);
});

test("ignores IIFEs inside comments and strings", () => {
  const src = `
    // let bad = (|| 1)();
    let s = "(|| 1)()";
    /* (|| { return; })() */
    let ok = 1;
`;
  assert.deepEqual(findIife(src), []);
});

test("stripComments keeps line numbers stable", () => {
  const src = "a\n// (|| 1)()\nb\n";
  const stripped = stripComments(src);
  assert.equal(stripped.split("\n").length, src.split("\n").length);
  assert.match(stripped.split("\n")[1], /^\s*$/);
});
