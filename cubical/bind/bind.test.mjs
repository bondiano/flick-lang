// What `bind.mjs` must refuse, and how it says so. Each case changes one thing.
//
//   node --test cubical/bind/bind.test.mjs
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { check, write } from "./bind.mjs";
import { table } from "./statement.mjs";

const HERE = dirname(fileURLToPath(import.meta.url));
const ROOT = resolve(HERE, "../..");
const boxes = [];
after(() => boxes.forEach((box) => rmSync(box, { recursive: true, force: true })));

const replaced = (file, from, to) => {
  const text = readFileSync(file, "utf8");
  assert.ok(text.includes(from), `${from} in ${file}`);
  writeFileSync(file, text.replace(from, to));
};

/** Copies of the example, the sources and the record, to change. */
const copies = () => {
  const box = mkdtempSync(join(tmpdir(), "flick-bind-test-"));
  boxes.push(box);
  const skip = (path) => !/\/(\.flick|dist|node_modules|_build)$/.test(path);
  cpSync(join(ROOT, "examples/traced-upload"), join(box, "model"), { recursive: true, filter: skip });
  cpSync(join(HERE, "../src"), join(box, "src"), { recursive: true, filter: skip });
  cpSync(join(HERE, "record.json"), join(box, "record.json"));
  return { model: join(box, "model"), sources: join(box, "src"), record: join(box, "record.json") };
};

const machine = (at) => join(at.model, "src/Shop/Upload.fl");
const proof = (at) => join(at.sources, "Flick/PublishedProof.agda");

test("the theorem of the repository holds, twice alike", () => {
  const first = check();
  assert.equal(first.kind, "holds", first.why);
  assert.deepEqual(check(), first);
});

test("another place in the file is the same machine", () => {
  const at = copies();
  replaced(machine(at), "import Machine", "\n\n\nimport Machine");
  assert.equal(check(at).kind, "holds");
});

// The old record is stale, and a record made anew has no proof.
const changed = (name, from, to) =>
  test(name, () => {
    const at = copies();
    replaced(machine(at), from, to);
    assert.equal(check(at).kind, "stale");
    write(at);
    assert.equal(check(at).kind, "unproved");
  });

changed(
  "two exchanged completions",
  "on Publishing + Confirmed -> Published\n  on Publishing + Failed -> Sealed",
  "on Publishing + Confirmed -> Sealed\n  on Publishing + Failed -> Published",
);
changed("two commands in the other order", "emit Audit emit Commit data.bytes", "emit Commit data.bytes emit Audit");

test("a helper in another module: its body is a part of the machine", () => {
  const at = copies();
  const room = join(at.model, "src/Shop/Room.fl");
  writeFileSync(room, "module Shop.Room exposing (room)\n\nroom : Int -> Int\nlet room bytes = 4 - bytes\n");
  replaced(machine(at), "import Machine", "import Shop.Room exposing (room)\nimport Machine");
  replaced(machine(at), "count <= 4 - data.bytes", "count <= room data.bytes");
  // The same rows, and still another machine: the record must be made anew.
  const moved = check(at);
  assert.equal(moved.kind, "stale");
  assert.match(moved.why, /the machine/);
  write(at);
  assert.equal(check(at).kind, "holds");
  replaced(room, "4 - bytes", "3 - bytes");
  assert.equal(check(at).kind, "stale");
  write(at);
  assert.equal(check(at).kind, "unproved");
});

test("another name has no place in the statement", () => {
  const at = copies();
  const source = readFileSync(machine(at), "utf8");
  writeFileSync(machine(at), source.replaceAll("FoundAbsent", "FoundNothing"));
  assert.equal(check(at).kind, "unbound");
});

test("a broken law is refuted, and not only without a proof", () => {
  const at = copies();
  replaced(machine(at), "on Publishing + Failed -> Sealed", "on Publishing + Failed -> Sealed { bytes = 1 }");
  const { kind, why } = check(at);
  assert.equal(kind, "refuted", why);
});

test("another goal beside the proof", () => {
  const at = copies();
  const goal = join(at.sources, "Flick/Published.agda");
  replaced(goal, "Statement =\n  Follows coded\n", "Statement =\n  Unit\n");
  assert.equal(check(at).kind, "stale");
});

test("an axiom in the proof", () => {
  const at = copies();
  const source = readFileSync(proof(at), "utf8");
  writeFileSync(proof(at), `${source.slice(0, source.indexOf("proof : Statement"))}postulate proof : Statement\n`);
  assert.equal(check(at).kind, "stale");
  write(at);
  assert.equal(check(at).kind, "assumption");
});

const record = () => JSON.parse(readFileSync(join(HERE, "record.json"), "utf8"));

test("a verdict of another checker", () => {
  const other = record();
  other.checker.version = "2.7.0";
  assert.equal(check({ text: JSON.stringify(other) }).kind, "other-checker");
});

test("no checker, no time, half a record", () => {
  assert.equal(check({ agda: "/nowhere/agda" }).kind, "no-checker");
  assert.equal(check({ timeout: 1 }).kind, "timeout");
  assert.equal(check({ flick: "/nowhere/flick" }).kind, "no-compiler");
  const text = JSON.stringify(record());
  assert.equal(check({ text: text.slice(0, 200) }).kind, "malformed");
  assert.equal(check({ text: text.replace('"version":1', '"version":2') }).kind, "malformed");
});

test("rows that the graph of the compiler does not have", () => {
  const graph = {
    start: "On",
    events: [{ name: "Turn" }],
    completions: [],
    reasons: [],
    rules: [],
    states: [{ name: "On" }, { name: "Off", terminal: true }],
    transitions: [{ from: "On", input: "Turn", accepted: [{ to: "Off", commands: [] }] }],
  };
  const right = "On 0 | Turn | Off 0 | \nOff 0 | Turn | refused | Terminal\n";
  assert.equal(table({ text: right, graph }).length, 2);
  for (const wrong of [
    "On 0 | Turn | refused | Unhandled\nOff 0 | Turn | refused | Terminal\n",
    "On 0 | Turn | Off 0 | Bell\nOff 0 | Turn | refused | Terminal\n",
    "On 0 | Turn | Off 0 | \n",
  ])
    assert.throws(() => table({ text: wrong, graph }), { kind: "unbound" });
});

test("Flick takes the record for no evidence of its own", () => {
  const flick = process.env.FLICK_BIN ?? join(ROOT, "target/debug/flick");
  const env = { FLICK_STD_PATH: join(ROOT, "packages/std"), FLICK_BACKENDS_PATH: join(ROOT, "backends"), ...process.env };
  const done = spawnSync(flick, ["spec", "replay", join(HERE, "record.json")], { cwd: join(ROOT, "examples/traced-upload"), env, encoding: "utf8" });
  assert.notEqual(done.status, 0);
  assert.match(done.stderr + done.stdout, /format|evidence/);
});
