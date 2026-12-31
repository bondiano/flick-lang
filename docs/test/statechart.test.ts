// The statechart view: its own suites, and the reader of machines in the
// browser against `flick inspect`.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import test, { type TestContext } from "node:test";
import { fileURLToPath } from "node:url";

import { PluginComponent } from "../src/playground/plugin-component.ts";
import { program } from "../e2e/statechart-panel.ts";
import { flick, repo } from "./helpers/verify-example.ts";

const here = path.dirname(fileURLToPath(import.meta.url));
const wasm = path.join(here, "../src/playground/wasm");
const env = { ...process.env, NO_COLOR: "1", FLICK_STD_PATH: process.env.FLICK_STD_PATH ?? path.join(repo, "packages/std") };

interface Machine {
  readonly module: string;
  readonly name: string;
  readonly digest?: string;
  readonly graph?: { readonly states: ReadonlyArray<{ readonly name: string }> };
  readonly source?: { readonly digest: string; readonly rules: Record<string, unknown> };
}
interface Answer { readonly errors: boolean; readonly elsewhere: boolean; readonly machines: ReadonlyArray<Machine> }

test("the suites of the view pass", () => {
  execFileSync(flick, ["test", "--target", "js"], { cwd: path.join(here, "statechart"), env, stdio: "pipe" });
});

/** A session of the reader that sees `machine`, or none before `just docs-wasm`. */
const open = async (t: TestContext) => {
  if (!existsSync(path.join(wasm, "flick_machines_bg.wasm"))) {
    t.skip("docs-wasm artifacts not generated yet; run `just docs-wasm` first");
    return undefined;
  }
  const read = (name: string) => readFileSync(path.join(wasm, name));
  const reader = await import("../src/playground/wasm/flick_machines.js");
  reader.initSync({ module: read("flick_machines_bg.wasm") });
  // the compiler saved them, and the reader is built from the same sources
  const taken = reader.install_builtin_interfaces(read("builtin-interfaces.json"));
  const session = new reader.Session();
  const { sha256 } = JSON.parse(read("machine-manifest.json").toString()) as { sha256: string };
  session.register_package("machine", read("machine-sources.json").toString());
  session.register_plugin("machine", await PluginComponent.load("machine", read("machine-plugin.wasm"), sha256));
  session.select_packages(["std", "machine"]);
  const answer = (source: string): Answer => {
    session.update(source);
    return JSON.parse(session.machines()) as Answer;
  };
  return { session, answer, taken };
};

/** A project with these modules, which the command runs in. */
const project = (modules: Readonly<Record<string, string>>): string => {
  const dir = path.join(repo, "target/tmp/docs-statechart");
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(path.join(dir, "src"), { recursive: true });
  writeFileSync(
    path.join(dir, "flick.toml"),
    `schema-version = 1\n\n[project]\nkind = "lib"\n\n[dependencies]\nstd = "0.5.0"\nmachine = { path = ${JSON.stringify(path.join(repo, "packages/machine"))} }\n`,
  );
  for (const [name, source] of Object.entries(modules)) writeFileSync(path.join(dir, `src/${name}.fl`), source);
  return dir;
};

/** What the command writes about the one module `Main` of a project. */
const inspected = (source: string): Machine =>
  JSON.parse(execFileSync(flick, ["inspect", "Main", "--emit", "machine"], { cwd: project({ Main: source }), env, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] })) as Machine;

test("the browser reads the machine that `flick inspect` reads", async (t) => {
  const reader = await open(t);
  if (reader === undefined) return;
  assert.equal(reader.taken, true);
  for (const file of ["docs/src/playground/examples/state-machine.fl", "tests/run/machine/editor.fl"]) {
    const source = readFileSync(path.join(repo, file), "utf8");
    const { errors, machines } = reader.answer(source);
    assert.equal(errors, false, file);
    const native = inspected(source);
    assert.ok(native.digest);
    assert.equal(machines[0]?.digest, native.digest, file);
    assert.deepEqual(machines[0]?.graph, native.graph, file);
  }
});

const LAMP = `module Lamp exposing (..)

import Machine exposing (plugin machine)

machine Lamp {
  initial Dark
  state Dark | Light
  event Press
  on Dark + Press -> Light
  on Light + Press -> Dark
  otherwise reject
}
`;

test("a module that a project imports gives its machine without a place", async (t) => {
  const reader = await open(t);
  if (reader === undefined) return;
  const { session, answer } = reader;
  session.register_package("project", JSON.stringify({ "Lamp.fl": LAMP }));
  const { errors, machines } = answer("module Main exposing (start)\n\nimport Lamp\n\nstart : Lamp.State\nlet start = Lamp.initial\n");
  assert.equal(errors, false);
  assert.deepEqual(machines.map((one) => [one.module, one.graph?.states.map((state) => state.name), one.source]), [["Lamp", ["Dark", "Light"], undefined]]);

  // the file itself is asked about: now the places are of its text
  const own = answer(LAMP.replace("module Lamp", "module Main"));
  assert.deepEqual(Object.keys(own.machines[0]!.source!.rules), ["Dark+Press", "Light+Press"]);
  // an error leaves no machine, and is told apart from a file without one
  assert.deepEqual(answer(LAMP.replace("-> Light", "-> Nowhere")), { errors: true, elsewhere: false, machines: [] });
  assert.deepEqual(answer("module Main exposing (one)\n\none : Int\nlet one = 1\n"), { errors: false, elsewhere: false, machines: [] });
});

interface Claimed { readonly evidence: { readonly kind: string; readonly steps?: ReadonlyArray<unknown>; readonly seen?: unknown; readonly difference?: unknown } }
interface Reviewed {
  readonly review: {
    readonly standing: { readonly is: string };
    readonly facts: { readonly kind: string; readonly seen?: unknown; readonly difference?: unknown };
    readonly choices: ReadonlyArray<unknown>;
    readonly recorded: ReadonlyArray<{ readonly line?: number; readonly differs: boolean }>;
  };
}

test("a file is judged in the browser as the command judges it", async (t) => {
  const made = (name: string): string => readFileSync(path.join(repo, "docs/e2e/fixtures/machine-review", name), "utf8");
  const source = program("upload");
  const dir = project({ Main: source, Rules: made("Rules.fl") });
  const spec = (...args: ReadonlyArray<string>): string => {
    const ran = spawnSync(flick, ["spec", ...args, "--json"], { cwd: dir, env, encoding: "utf8" });
    // both files are about something that does not hold
    assert.equal(ran.status, 1, ran.stderr);
    return ran.stdout.replace(/"version": "[^"]*"/, '"version": "0"');
  };
  const found = spec("verify");
  assert.equal(made("found.json"), found, `write the new one with \`flick spec verify --json\` in ${dir}`);
  writeFileSync(path.join(dir, "upload.trace"), made("upload.trace"));
  const { records: [traced] } = JSON.parse(spec("trace", "upload.trace")) as { records: [Claimed] };

  const reader = await open(t);
  if (reader === undefined) return;
  reader.answer(source);
  const read = (text: string, at: number): Reviewed["review"] =>
    (JSON.parse(reader.session.simulate(JSON.stringify({ module: "", name: "", choices: [], file: { text, at } }))) as Reviewed).review;
  const trace = read(made("upload.trace"), 0);
  assert.equal(trace.standing.is, "again");
  assert.equal(trace.facts.kind, traced.evidence.kind);
  assert.deepEqual(trace.facts.seen, traced.evidence.seen);
  assert.deepEqual(trace.facts.difference, traced.evidence.difference);
  assert.equal(trace.recorded.find((one) => one.differs)?.line, (trace.facts.difference as { line: number }).line);
  const { records } = JSON.parse(found) as { records: ReadonlyArray<Claimed> };
  for (const [at, { evidence }] of records.entries()) {
    const { facts, choices } = read(found, at);
    assert.equal(facts.kind, evidence.kind);
    assert.equal(choices.length, evidence.steps?.length ?? 0);
  }
});
