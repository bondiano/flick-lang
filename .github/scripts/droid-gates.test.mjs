// Exercise the actual workflow shell gate without GitHub credentials or Droid.
//   node --test .github/scripts/droid-gates.test.mjs
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

const review = readFileSync(new URL("../workflows/droid-review.yml", import.meta.url), "utf8");

// The workflow uses named steps with literal run blocks. Keep the tests on
// those blocks rather than a second implementation of the size policy.
function step(workflow, name) {
  const start = workflow.indexOf(`      - name: ${name}\n`);
  assert.notEqual(start, -1, `missing step: ${name}`);
  const rest = workflow.slice(start);
  const end = rest.slice(1).search(/^      - |^  \S/m);
  return end < 0 ? rest : rest.slice(0, end + 1);
}

function script(workflow, name) {
  const match = step(workflow, name).match(/        run: \|\n((?:          .*\n|\n)+)/);
  assert.ok(match, `missing shell script: ${name}`);
  return match[1].replace(/^          /gm, "");
}

function fixture(t) {
  const dir = mkdtempSync(path.join(tmpdir(), "flick-droid-gates-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const output = path.join(dir, "output");
  const summary = path.join(dir, "summary");
  writeFileSync(output, "");
  writeFileSync(summary, "");
  return {
    dir,
    output,
    summary,
    env: { ...process.env, GITHUB_OUTPUT: output, GITHUB_STEP_SUMMARY: summary },
  };
}

function run(f, source, env = {}) {
  const result = spawnSync("bash", ["-euo", "pipefail", "-c", source], {
    cwd: f.dir,
    env: { ...f.env, ...env },
    encoding: "utf8",
  });
  return {
    ...result,
    output: readFileSync(f.output, "utf8"),
    summary: readFileSync(f.summary, "utf8"),
  };
}

function reviewFixture(t, pr, status = 0) {
  const f = fixture(t);
  const payload = path.join(f.dir, "pr.json");
  writeFileSync(payload, JSON.stringify(pr));
  writeFileSync(path.join(f.dir, "gh"), `#!/bin/sh
printf '%s\\n' "$@" > "$DROID_GH_ARGS"
cat "$DROID_PR_FIXTURE"
exit "$DROID_GH_STATUS"
`, { mode: 0o755 });
  f.env = {
    ...f.env,
    PATH: `${f.dir}${path.delimiter}${process.env.PATH}`,
    GITHUB_REPOSITORY: "owner/repo",
    PR_NUMBER: "42",
    DROID_GH_ARGS: path.join(f.dir, "gh-args"),
    DROID_PR_FIXTURE: payload,
    DROID_GH_STATUS: String(status),
  };
  return f;
}

test("review counts additions plus deletions: 999 and 1000 pass, 1001 skips", (t) => {
  for (const [deletions, allowed] of [[499, true], [500, true], [501, false]]) {
    const f = reviewFixture(t, { additions: 500, deletions, draft: false });
    const result = run(f, script(review, "Check review size"));
    assert.equal(result.status, 0, result.stderr);
    assert.match(result.output, new RegExp(`should_review=${allowed}\\n$`));
    assert.match(result.summary, new RegExp(String(500 + deletions)));
    assert.equal(readFileSync(f.env.DROID_GH_ARGS, "utf8"), "api\nrepos/owner/repo/pulls/42\n");
  }
});

test("a PR that is now a draft is not reviewed", (t) => {
  const result = run(reviewFixture(t, { additions: 1, deletions: 0, draft: true }), script(review, "Check review size"));
  assert.equal(result.status, 0, result.stderr);
  assert.doesNotMatch(result.output, /should_review=true/);
  assert.match(result.summary, /draft/i);
});

test("very large sizes cannot overflow the shell comparison and allow a review", (t) => {
  const result = run(reviewFixture(t, { additions: 1e20, deletions: 0, draft: false }), script(review, "Check review size"));
  assert.equal(result.status, 0, result.stderr);
  assert.doesNotMatch(result.output, /should_review=true/);
  assert.match(result.summary, /exceeds the 1000-line limit/);
});

test("API failure and missing or invalid size fail closed", (t) => {
  for (const [pr, status] of [
    [{ additions: 1, deletions: 0, draft: false }, 1],
    [{ draft: false }, 0],
    [{ additions: null, deletions: 0, draft: false }, 0],
    [{ additions: "10", deletions: 0, draft: false }, 0],
    [{ additions: -1, deletions: 0, draft: false }, 0],
    [{ additions: 0.5, deletions: 0, draft: false }, 0],
    [{ additions: 1, deletions: 0 }, 0],
  ]) {
    const result = run(reviewFixture(t, pr, status), script(review, "Check review size"));
    assert.notEqual(result.status, 0);
    assert.doesNotMatch(result.output, /should_review=true/);
    assert.match(result.summary, /could not determine/i);
  }
});

test("workflow wiring gates all paid work", () => {
  assert.match(review, /if: github\.event\.pull_request\.draft == false/);
  for (const name of ["Checkout repository", "Run Droid Auto Review"]) {
    assert.match(step(review, name), /if: steps\.gate\.outputs\.should_review == 'true'/);
  }
  assert.ok(review.indexOf("name: Check review size") < review.indexOf("name: Checkout repository"));
});
