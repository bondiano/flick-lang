// Admit only the optimizer edit and its resulting JS component in the control worktree.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import path from "node:path";

const changes = (diff) => diff.split("\n").filter((line) => /^[+-](?![+-]{2})/.test(line));
export function verifyOptimizerControl(backends, revision, baselineSha256, patch) {
  const checkout = path.dirname(backends);
  const git = (...args) => execFileSync("git", args, { cwd: checkout, encoding: "utf8" }).trimEnd();
  assert.equal(git("rev-parse", "HEAD"), revision, "optimizer belongs to a different source revision");
  assert.equal(git("ls-files", "--others", "--exclude-standard"), "", "untracked files in optimizer checkout");
  const source = "backends/js/src/component/optimize.rs";
  const allowed = [source, "backends/js/package/backend.json", "backends/js/package/component.wasm"].sort();
  assert.deepEqual(git("diff", "HEAD", "--name-only").split("\n").sort(), allowed, "unexpected optimizer control edits");
  assert.deepEqual(changes(git("diff", "HEAD", "--", source)), changes(readFileSync(patch, "utf8")), "optimizer edit differs from the control patch");
  const dir = path.join(backends, "js", "package");
  const pin = JSON.parse(readFileSync(path.join(dir, "backend.json"), "utf8"));
  const stock = JSON.parse(git("show", "HEAD:backends/js/package/backend.json"));
  assert.deepEqual({ ...pin, sha256: baselineSha256 }, stock, "optimizer control changed the backend contract");
  const sha256 = createHash("sha256").update(readFileSync(path.join(dir, "component.wasm"))).digest("hex");
  assert.equal(pin.sha256, sha256, "optimizer component digest differs from its pin");
  assert.notEqual(sha256, baselineSha256, "optimizer component is unchanged");
  return { revision, sha256, id: pin.identity.id, version: pin.identity.version };
}
