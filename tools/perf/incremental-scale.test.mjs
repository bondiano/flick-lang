import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { edits, writeCopies } from "./incremental/copies.mjs";

const std = fileURLToPath(new URL("../../packages/std", import.meta.url));

test("every copy has names of its own and every edit applies", (t) => {
  const project = mkdtempSync(path.join(tmpdir(), "flick-copies-"));
  t.after(() => rmSync(project, { recursive: true, force: true }));
  const two = writeCopies(project, 2, { profile: "debug", std });
  const read = (file) => readFileSync(path.join(project, "src", file), "utf8");
  assert.match(read("App1/Plan.fl"), /^module App1\.Plan /m);
  assert.match(read("App1/Plan.fl"), /^import Mtl1\.Classes /m);
  assert.match(read("App/Main.fl"), /^import App1\.Plan as Plan1$/m);
  assert.equal(two.modules % 2, 1);
  for (const { std: ofStd, file, apply } of Object.values(edits)) {
    const text = ofStd ? readFileSync(path.join(std, "src", file), "utf8") : read(file);
    assert.notEqual(apply(text, 1), text);
    assert.notEqual(apply(text, 1), apply(text, 2));
  }
});
