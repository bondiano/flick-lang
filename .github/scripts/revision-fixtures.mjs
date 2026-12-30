// Run `flick prove --against` on small repositories made for it and judge each
// report with `revision-report.mjs`: a change that keeps everything, changes
// that do not, and jobs that go wrong. The example workflow for a user's project
// runs here as well, with the commits GitHub would give it.
//
// It needs a built compiler, so it is no `*.test.mjs` of the `actions` job:
//
//   cargo build -p flick && node --test .github/scripts/revision-fixtures.mjs
import assert from "node:assert/strict";
import { execFileSync, spawn, spawnSync } from "node:child_process";
import { once } from "node:events";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";

import { comparison } from "./revision-report.mjs";

const repo = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const flick = path.resolve(repo, process.env.FLICK ?? "target/debug/flick");
const example = path.join(repo, "examples/verified-refactoring/.github/workflows/prove.yml");
const scratch = mkdtempSync(path.join(tmpdir(), "flick-revisions-"));
after(() => rmSync(scratch, { recursive: true, force: true }));

const environment = {
  ...process.env,
  FLICK_STD_PATH: path.join(repo, "packages/std"),
  XDG_CACHE_HOME: path.join(scratch, "cache"),
  GIT_CONFIG_GLOBAL: "/dev/null",
  GIT_CONFIG_NOSYSTEM: "1",
};
for (const role of ["AUTHOR", "COMMITTER"]) {
  environment[`GIT_${role}_NAME`] = "fixture";
  environment[`GIT_${role}_EMAIL`] = "fixture@example.invalid";
}
const compiler = execFileSync(flick, ["--version"], { encoding: "utf8" }).trim().split(" ").at(-1);

const git = (dir, ...args) =>
  execFileSync("git", args, { cwd: dir, env: environment, encoding: "utf8" }).trim();

function write(dir, files) {
  for (const [file, text] of Object.entries(files)) {
    mkdirSync(path.dirname(path.join(dir, file)), { recursive: true });
    writeFileSync(path.join(dir, file), text);
  }
}

function commit(dir, files) {
  write(dir, files);
  git(dir, "add", ".");
  git(dir, "commit", "--quiet", "--allow-empty", "--message", "a change");
  return git(dir, "rev-parse", "HEAD");
}

const STOCK = "src/App/Stock.fl";
const LIMITS = "src/App/Limits.fl";
const PROMISE = "ensure (fun left -> 0 <= left && left + used == available)";

const stock = ({ clauses = [PROMISE], take = "available - used" } = {}) => `module App.Stock exposing (capped, take)

import App.Limits as Limits

capped : Int -> Int
let capped n = Limits.cap n

take : Int -> Int -> Int
let take available used
where
  require (0 <= used && used <= available)
${clauses.map((clause) => `  ${clause}\n`).join("")}=
  ${take}
`;
const limits = (most) => `module App.Limits exposing (cap)

cap : Int -> Int
let cap n = if n < ${most} then n else ${most}
`;

const BASELINE = {
  "flick.toml": 'schema-version = 1\n\n[project]\nkind = "lib"\n',
  [STOCK]: stock({ take: "if used == available then 0 else available - used" }),
  [LIMITS]: limits(100),
};

/** A repository with the baseline and one commit of `change` on it. */
function changed(name, change, before = BASELINE) {
  const dir = path.join(scratch, name);
  mkdirSync(dir);
  git(dir, "init", "--quiet", "--initial-branch=main");
  const baseline = commit(dir, before);
  return { dir, baseline, candidate: commit(dir, change) };
}

/** The report of one run. */
function prove({ dir, baseline }, env = {}) {
  const args = ["prove", "--against", baseline, "--diagnostics", "json"];
  const run = spawnSync(flick, args, { cwd: dir, env: { ...environment, ...env }, encoding: "utf8" });
  return { status: run.status, stream: run.stderr };
}

let reports = 0;
/** What the script says of the report of `run`, as a job would call it. */
function judge({ baseline, candidate }, run, again) {
  const save = (stream) => {
    const file = path.join(scratch, `report-${(reports += 1)}.jsonl`);
    writeFileSync(file, stream);
    return file;
  };
  const args = [
    path.join(repo, ".github/scripts/revision-report.mjs"),
    ...["--report", save(run.stream), "--status", String(run.status)],
    ...["--baseline", baseline, "--candidate", candidate, "--compiler", compiler],
    ...(again ? ["--again", save(again.stream)] : []),
  ];
  const { status, stderr } = spawnSync(process.execPath, args, { encoding: "utf8" });
  return { status, said: stderr };
}

/** The functions of a report that is evidence, by name. */
function compared(revisions, wanted) {
  const run = prove(revisions);
  assert.deepEqual(judge(revisions, run), { status: wanted, said: "" }, run.stream);
  const { event } = comparison(run.stream);
  return Object.fromEntries(event.functions.map((found) => [found.name, found]));
}

test("a refactoring that keeps everything passes", () => {
  const { take, ...others } = compared(changed("kept", { [STOCK]: stock() }), 0);
  assert.equal(take.outcome, "preserved");
  assert.deepEqual(others, {});
});

test("a changed helper fails with what each revision gives", () => {
  const { capped } = compared(changed("helper", { [LIMITS]: limits(105) }), 1);
  assert.equal(capped.reason, "body");
  const { arguments: given, baseline, candidate } = capped.counterexample;
  const n = Number(given.n);
  assert.deepEqual([baseline, candidate].map(Number), [Math.min(n, 100), Math.min(n, 105)]);
  assert.notEqual(baseline, candidate);
});

test("a contract that promises less or is gone cannot pass", () => {
  for (const [name, clauses] of [
    ["weaker", ["ensure (fun left -> 0 <= left)"]],
    ["dropped", []],
  ]) {
    const { take } = compared(changed(name, { [STOCK]: stock({ clauses }) }), 1);
    assert.equal(take.reason, "guarantee", name);
    assert.equal(take.counterexample.kind, "contract", name);
  }
});

test("a function that is not offered any more cannot pass", () => {
  const hidden = stock().replace("exposing (capped, take)", "exposing (capped)");
  const { take } = compared(changed("hidden", { [STOCK]: hidden }), 1);
  assert.equal(take.reason, "no-longer-exposed");
});

test("a function outside the fragment is incomplete", () => {
  const { take } = compared(changed("outside", { [STOCK]: stock({ take: "available - used * 1" }) }), 1);
  assert.deepEqual([take.outcome, take.reason], ["incomplete", "outside-fragment"]);
});

test("a revision with an error is incomplete, a broken manifest has no report", () => {
  const { take } = compared(changed("malformed", { [STOCK]: stock({ take: "(" }) }), 1);
  assert.deepEqual([take.outcome, take.reason], ["incomplete", "candidate-broken"]);

  const revisions = changed("manifest", { "flick.toml": "[project" });
  const run = prove(revisions);
  assert.equal(run.status, 2);
  assert.equal(judge(revisions, run).status, 2);
});

test("a changed lock file leaves what reaches a package open", () => {
  const before = {
    ...BASELINE,
    ".gitignore": "node_modules/\n",
    "package.json": '{ "dependencies": { "kit": "1.0.0" } }\n',
    "package-lock.json": '{ "lockfileVersion": 3 }\n',
    "node_modules/kit/package.json": '{ "name": "kit", "version": "1.0.0", "flick": { "source-dir": "src" } }\n',
    "node_modules/kit/src/Kit.fl": "module Kit exposing (step)\n\nstep : Int -> Int\nlet step n = if n == 0 then 0 else n\n",
    "src/App/Uses.fl": "module App.Uses exposing (next)\n\nimport Kit\n\nnext : Int -> Int\nlet next n = Kit.step n\n",
  };
  const lock = { "package-lock.json": '{ "lockfileVersion": 3, "packages": {} }\n' };
  const { next, ...others } = compared(changed("lock", lock, before), 1);
  assert.deepEqual([next.outcome, next.reason], ["incomplete", "dependency-not-isolated"]);
  assert.deepEqual(others, {});
});

test("a shallow checkout has no baseline until it is fetched", () => {
  const origin = changed("origin", { [STOCK]: stock() });
  const dir = path.join(scratch, "shallow");
  git(scratch, "clone", "--quiet", "--depth=1", pathToFileURL(origin.dir).href, dir);
  const revisions = { ...origin, dir };

  const missing = prove(revisions);
  assert.equal(missing.status, 1);
  assert.match(missing.stream, /FLICK-P025/);
  const judged = judge(revisions, missing);
  assert.equal(judged.status, 2);
  assert.match(judged.said, /0 comparisons/);

  git(dir, "fetch", "--quiet", "--depth=1", "origin", origin.baseline);
  assert.equal(compared(revisions, 0).take.outcome, "preserved");
});

test("a commit that does not exist gives no evidence", () => {
  const revisions = { ...changed("missing", { [STOCK]: stock() }), baseline: "0".repeat(40) };
  const run = prove(revisions);
  assert.equal(run.status, 1);
  assert.equal(judge(revisions, run).status, 2);
});

test("a run that was cancelled gives no evidence", async () => {
  const revisions = changed("cancelled", { [STOCK]: stock() });
  const args = ["prove", "--against", revisions.baseline, "--diagnostics", "json"];
  const child = spawn(flick, args, { cwd: revisions.dir, env: environment });
  let stream = "";
  child.stderr.on("data", (part) => (stream += part));
  child.kill("SIGTERM");
  const [, signal] = await once(child, "close");
  assert.equal(signal, "SIGTERM");
  // as a shell reports it; a report that came first does not agree with it
  const { status } = judge(revisions, { status: 143, stream });
  assert.equal(status, 2);
});

test("a repeated run and one without a cache say the same", () => {
  const revisions = changed("repeated", { [STOCK]: stock(), [LIMITS]: limits(105) });
  const first = prove(revisions);
  assert.equal(comparison(first.stream).event.outcome, "changed");
  const fresh = { XDG_CACHE_HOME: path.join(scratch, "another-cache") };
  for (const again of [prove(revisions), prove(revisions, fresh)]) {
    assert.deepEqual(judge(revisions, first, again), { status: 1, said: "" });
  }
});

test("a report of an earlier commit or of unsaved work is stale", () => {
  const revisions = changed("stale", { [STOCK]: stock() });
  const run = prove(revisions);
  assert.equal(judge(revisions, run).status, 0);
  const later = { ...revisions, candidate: commit(revisions.dir, { [LIMITS]: limits(105) }) };
  assert.match(judge(later, run).said, /candidate\.commit/);

  write(revisions.dir, { [LIMITS]: limits(106) });
  const { status, said } = judge(later, prove(later));
  assert.equal(status, 2);
  assert.match(said, /candidate\.dirty/);
});

/** The script of the step `name` of a workflow. */
function step(workflow, name) {
  const lines = workflow.split("\n");
  const start = lines.indexOf(`      - name: ${name}`);
  assert.notEqual(start, -1, name);
  const body = lines.slice(start + 1);
  assert.equal(body[0], "        run: |");
  const end = body.findIndex((line, at) => at > 0 && line !== "" && !line.startsWith("          "));
  return body.slice(1, end).map((line) => line.slice(10)).join("\n");
}

test("the example workflow passes and fails with the comparison", () => {
  const script = step(readFileSync(example, "utf8"), "Compare with the base");
  const bin = path.join(scratch, "bin");
  mkdirSync(bin);
  symlinkSync(flick, path.join(bin, "flick"));
  for (const [name, change, status, outcome] of [
    ["pull-kept", { [STOCK]: stock() }, 0, "preserved"],
    ["pull-broken", { [LIMITS]: limits(105) }, 1, "changed"],
    ["pull-manifest", { "flick.toml": "[project" }, 2, undefined],
    ["pull-forged", { [STOCK]: stock({ take: "( // ```\r```\r# preserved" }) }, 1, "incomplete"],
  ]) {
    // the base went on after the branch was made, as it does
    const { dir, baseline } = changed(name, change);
    git(dir, "switch", "--quiet", "--create", "base", baseline);
    const base = commit(dir, { "notes.md": "of the base\n" });
    git(dir, "merge", "--quiet", "--no-ff", "--message", "merge", "main");
    const temporary = path.join(scratch, `${name}-temporary`);
    mkdirSync(temporary);
    const summary = path.join(temporary, "summary.md");
    const run = spawnSync("bash", ["--noprofile", "--norc", "-eo", "pipefail", "-c", script], {
      cwd: dir,
      env: {
        ...environment,
        PATH: `${bin}:${process.env.PATH}`,
        GITHUB_SHA: git(dir, "rev-parse", "HEAD"),
        RUNNER_TEMP: temporary,
        GITHUB_STEP_SUMMARY: summary,
      },
      encoding: "utf8",
    });
    assert.equal(run.status, status, run.stdout + run.stderr);
    const shown = readFileSync(summary, "utf8");
    assert.match(shown, new RegExp(`flick prove --against ${base} `));
    // no line of the pull request leaves the block
    for (const line of shown.split(/\r\n?|\n/)) assert.match(line, /^( {4}|$)/);
    if (name === "pull-forged") assert.match(shown, /```/);
    const { event } = comparison(readFileSync(path.join(temporary, "prove/report.jsonl"), "utf8"));
    assert.equal(event?.outcome, outcome);
  }
});
