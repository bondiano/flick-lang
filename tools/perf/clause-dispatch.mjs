// Compare the checked-in 100 × 24 dispatch with its explicit curried match.
// Each stdout line is a JSON record. Build timings exclude artifact verification.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { constants, cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { arch, cpus, loadavg, release, tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { measureBuild } from "./incremental/measure-build.mjs";
import { linkRuntime, writeSnapshot } from "./incremental/projects.mjs";

const repo = fileURLToPath(new URL("../../", import.meta.url));
const example = path.join(repo, "examples/clause-dispatch");
const binary = path.resolve(process.argv[2] ?? "target/release/flick");
const rounds = Number(process.argv[3] ?? 5);
assert.ok(Number.isInteger(rounds) && rounds > 0, "rounds must be a positive integer");
const main = "src/App/Main.fl";
const manifest = readFileSync(path.join(example, "flick.toml"), "utf8");
const source = readFileSync(path.join(example, main), "utf8");
const expected = readFileSync(path.join(example, "expected.stdout"), "utf8").trimEnd();
const targets = ["vm", "js", "go"];

function explicitMatch(input) {
  const definition = /^let dispatch =\s*fun\n((?: +\|[^\n]*\n)+)/m;
  const found = input.match(definition);
  assert.ok(found, "expected dispatch to be a clause function");
  const args = Array.from({ length: 24 }, (_, i) => "arg" + (i + 1));
  const arms = found[1].trimEnd().split("\n");
  assert.equal(arms.length, 100);
  const cases = arms.map((line) => {
    const row = line.match(/^ +\| (.+) -> (\d+)$/);
    assert.ok(row, "expected a row of patterns with a route ID: " + line);
    const [, patterns, result] = row;
    assert.equal(patterns.split(",").length, args.length);
    return "    | (" + patterns + ") -> " + result;
  });
  return input.replace(definition,
    "let dispatch = fun " + args.join(" ") + " ->\n  match (" + args.join(", ") + ") with\n" + cases.join("\n") + "\n");
}

const forms = { clauses: source, match: explicitMatch(source) };
const scratch = mkdtempSync(path.join(tmpdir(), "flick-clause-dispatch-"));
const seed = path.join(scratch, "tool-seed");

function options(root, tools, target, program, output) {
  const project = path.join(root, "project");
  writeSnapshot(project, { "flick.toml": manifest, [main]: program });
  return {
    binary, target, project, expected: output,
    env: { ...process.env, FLICK_STD_PATH: path.join(repo, "packages/std"),
      FLICK_BACKENDS_PATH: path.join(repo, "backends"), XDG_CACHE_HOME: path.join(root, "cache"),
      FLICK_STORE: path.join(root, "store"), GOCACHE: path.join(tools, "go"),
      FLICK_WASMTIME_CACHE_DIR: path.join(tools, "wasmtime") },
  };
}

try {
  linkRuntime(scratch, path.join(repo, "runtime"));
  mkdirSync(seed);
  const seedSource = 'module App.Main exposing (main)\n\nimport Host\nimport Platform\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line "ready"\n';
  for (const target of ["js", "go"]) {
    measureBuild(options(path.join(scratch, "seed-" + target), seed, target, seedSource, "ready"));
  }
  const revision = execFileSync("git", ["rev-parse", "HEAD"], { cwd: repo, encoding: "utf8" }).trim();
  console.log(JSON.stringify({ revision, binary, host: cpus()[0]?.model, cpus: cpus().length,
    arch: arch(), os: release(), node: process.version,
    go: execFileSync("go", ["version"], { encoding: "utf8" }).trim(), rounds }));

  for (let round = 1; round <= rounds; round++) {
    for (const [index, target] of targets.entries()) {
      const order = (round + index) % 2 ? ["clauses", "match"] : ["match", "clauses"];
      for (const form of order) {
        const root = mkdtempSync(path.join(scratch, "sample-"));
        const tools = path.join(root, "tools");
        cpSync(seed, tools, { recursive: true, mode: constants.COPYFILE_FICLONE });
        const build = options(root, tools, target, forms[form], expected);
        for (const step of ["cold", "repeat"]) {
          const systemLoad = loadavg()[0];
          const { wallMs, counts, stagesUs } = measureBuild(build);
          assert.equal(counts.buildCacheHits, step === "repeat" ? 1 : 0, target + " " + step);
          console.log(JSON.stringify({ round, target, form, step, wallMs, systemLoad, counts, stagesUs }));
        }
        rmSync(root, { recursive: true, force: true });
      }
    }
  }
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
