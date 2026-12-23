// Compile one Flick module with the checkout's actual CLI and pinned backends.
// Each host compares results with vectors.mjs, never with another backend.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { parseVmStats } from "../../vm/bench/perf/vm-benches.mjs";
import { owners, reads, vectors, wire, writes } from "./vectors.mjs";

const mode = process.argv[2] ?? "full";
assert(["smoke", "full"].includes(mode), "usage: just memory-contract [smoke|full]");
const smoke = mode === "smoke";
const root = resolve(import.meta.dirname, "../..");
const bin = join(root, "target/e2e");
const work = join(root, "target/memory-contract");
mkdirSync(work, { recursive: true });
const dir = mkdtempSync(join(work, "run-"));
const env = { ...process.env, FLICK_STD_PATH: join(root, "packages/std"), FLICK_BACKENDS_PATH: join(root, "backends") };
delete env.FLICK_BACKENDS_INDEX;
const run = (cmd, args, options) => execFileSync(cmd, args, { cwd: dir, env, encoding: "utf8", ...options }).trim();
const compiler = join(bin, "flick");
const digest = file => createHash("sha256").update(readFileSync(file)).digest("hex");
// A JS launcher imports the emitted modules. Hash the entire program, in path order.
function artifactHash(file) {
  if (!file.endsWith(".js")) return digest(file);
  const base = dirname(file);
  const hash = createHash("sha256");
  for (const path of readdirSync(base, { recursive: true }).filter(p => p.endsWith(".js")).sort()) {
    hash.update(path).update("\0").update(digest(join(base, path)));
  }
  return hash.digest("hex");
}
const workloads = { scan: vectors, read: reads, write: writes, wire };
const operations = Object.keys(workloads);
const cases = Object.entries(workloads).flatMap(([name, rows]) =>
  (smoke ? rows.slice(0, 6) : rows).map(row => [name, ...row]));
const output = cases.map(([, , , expected]) => expected).join("\n");
const report = {
  mode, cases, rejections: [], compiler: run(compiler, ["--version"]), node: process.version, go: run("go", ["version"]),
  vm: run(join(bin, "flick-vm"), ["--version"]),
  runtime: JSON.parse(readFileSync(join(root, "runtime/package.json"))).version,
  effect: JSON.parse(readFileSync(join(root, "packages/effect-ts/package.json"))).version,
  fixture: digest(join(import.meta.dirname, "Memory.fl")), owners: digest(join(import.meta.dirname, "Owners.fl")),
  components: {}, results: [],
};
for (const name of ["js", "go", "wasm"]) {
  const pkg = join(root, "backends", name, "package");
  const { identity, sha256, ir } = JSON.parse(readFileSync(join(pkg, "backend.json")));
  assert.equal(digest(join(pkg, "component.wasm")), sha256, name);
  report.components[name] = { ...identity, sha256, ir };
}

function project(name, config, entry) {
  const cwd = join(dir, name);
  mkdirSync(join(cwd, "src"), { recursive: true });
  copyFileSync(join(import.meta.dirname, "Memory.fl"), join(cwd, "src/Memory.fl"));
  writeFileSync(join(cwd, "src/Entry.fl"), entry);
  writeFileSync(join(cwd, "flick.toml"), `schema-version = 1\n[project]\n${config}\n[dependencies]\nstd = "0.4.0"\n`);
  return cwd;
}

const consoleApp = project("console", `kind = "app"
entry = "Entry"
[tools]
"flick/go" = ["go"]`, `module Entry exposing (main)
import Host
import Memory
import Platform
main : Unit ->{Host.Console; AppError} Unit
let main () =
${cases.map(([name, a, b]) => `  Platform.stdout_line (show (Memory.${name} (${a}) (${b})))`).join("\n")}
`);
const bindings = operations.map(name => `@export "${name}"
${name} : Int -> Int -> Int
let ${name} a b = Memory.${name} a b
`).join("\n");
const core = project("core", `kind = "app"
entry = "Entry"
[build]
environment = "wasm/node"`, `module Entry exposing (main, ${operations.join(", ")})
import Memory
${bindings}
main : Unit -> Unit
let main () = ()
`);
const wit = project("wit", `kind = "lib"
[build]
environment = "wasm/component"
[target.wasm]
wit = "world.wit"`, `module Entry exposing (${operations.join(", ")})
import Memory
${bindings}`);
const functions = operations.map(name => `  export ${name}: func(a: s32, b: s32) -> s32;`);
writeFileSync(join(wit, "world.wit"), `package flick:memory; world probe {
${functions.join("\n")}
}
`);

// A checked-in module that is the whole program.
function standalone(name) {
  const cwd = join(dir, name);
  mkdirSync(join(cwd, "src"), { recursive: true });
  copyFileSync(join(import.meta.dirname, `${name}.fl`), join(cwd, `src/${name}.fl`));
  writeFileSync(join(cwd, "flick.toml"), `schema-version = 1
[project]
kind = "app"
entry = "${name}"
[tools]
"flick/go" = ["go"]
[dependencies]
std = "0.4.0"
`);
  return cwd;
}
const ownersApp = standalone("Owners");

function build(cwd, profile, name, args, file) {
  const dest = join(cwd, `${name}-${profile}`);
  run(compiler, ["build", "--offline", "--quiet", "--profile", profile, "--out-dir", dest, ...args], { cwd });
  return join(dest, file);
}

function record(profile, target, artifact, actual, counters = {}, suite = "memory", expected = output) {
  assert.equal(actual, expected, `${target} ${profile}: ${suite} results`);
  const metrics = {
    allocationRequests: null, backingGrowthBytes: null, copiedBytes: null,
    retainedBytes: null, peakLiveBytes: null, ...counters,
  };
  report.results.push({ suite, profile, target, artifact: artifactHash(artifact), metrics });
  console.log(`${target} ${profile}: ${expected.split("\n").length} ${suite} results passed`);
}

// Include process launch and host startup. These are observations, never a CI threshold.
function hostRun(cmd, args, options) {
  const start = performance.now();
  const actual = run(cmd, args, options);
  return [actual, { processWallMs: performance.now() - start }];
}

async function wasm(profile) {
  const file = build(core, profile, "core", [], "program.wasm");
  const { instance: { exports: guest } } = await WebAssembly.instantiate(readFileSync(file));
  const before = guest.memory.buffer.byteLength;
  const live = guest.flick_heap_live_bytes();
  const objects = guest.flick_heap_live_objects();
  const allocations = guest.flick_heap_allocations();
  const start = performance.now();
  const results = cases.map(([name, a, b]) => {
    const value = guest[`Entry.${name}`](a, b);
    assert.equal(guest.flick_heap_live_objects(), objects, "guest leaked an object");
    assert.equal(guest.flick_heap_live_bytes(), live, "guest retained a payload");
    return value;
  });
  record(profile, "wasm-core", file, results.join("\n"), {
    guestCallsWallMs: performance.now() - start,
    allocationRequests: guest.flick_heap_allocations() - allocations,
    backingGrowthBytes: guest.memory.buffer.byteLength - before,
    retainedBytes: guest.flick_heap_live_bytes() - live,
    peakLiveBytes: guest.flick_heap_peak_live_bytes(),
  });
  const component = build(wit, profile, "wit", [], "component.wasm");
  const input = cases.map(([name, a, b]) => `${name} ${a} ${b}\n`).join("");
  record(profile, "wasm-wit", component, ...hostRun(join(bin, "examples/memory_contract"), [component], { input }));
}

function vm(profile, app, ...expected) {
  const image = build(app, profile, "vm", ["--target", "vm"], "main.fvm");
  const modes = [["reference"], ["engine", "off"]];
  if (!smoke) modes.push(["engine", "on"]);
  for (const [tier, native] of modes) {
    const name = `vm-${tier}${native ? "-" + native : ""}`;
    const path = join(dir, `${name}-${profile}.json`);
    const args = ["run", "--vm-tier", tier, "--stats-json", path];
    if (native) args.push("--native", native);
    const [actual, timing] = hostRun(join(bin, "flick-vm"), [...args, image]);
    const stats = parseVmStats(name, readFileSync(path, "utf8"));
    assert.equal(stats.tier, tier);
    assert.equal(stats.native, native === "on");
    record(profile, name, image, actual, {
      ...timing, allocationRequests: stats.allocations, frees: stats.frees,
      nativeCalls: stats.native_calls, regionCalls: stats.region_calls,
    }, ...expected);
  }
}

// The rest of the console hosts: both JS runtimes and Go.
function hosts(profile, app, ...expected) {
  for (const runtime of ["rt", "effect"]) {
    const name = `js-${runtime}`;
    const file = build(app, profile, name, ["--target", "js", "--runtime", runtime], "flick-main.js");
    record(profile, name, file, ...hostRun(process.execPath, [file]), ...expected);
  }
  const go = build(app, profile, "go", ["--target", "go"], process.platform === "win32" ? "flick-main.exe" : "flick-main");
  record(profile, "go", go, ...hostRun(go, []), ...expected);
}

// Each program must be refused with one error, at `at`, before anything is
// written: a caller-owned file in the output directory shows partial output.
const refusals = [
  // A managed buffer must never silently satisfy a mandatory location.
  {
    name: "RequiresExternal", targets: ["js", "go", "vm", "wasm"], code: "FLICK-T003",
    message: /Buffer ExternalRam 1 Int.*Buffer Managed 1 Int/, at: /^frame$/,
  },
  // A slot that is lent cannot be lent again.
  {
    name: "OverlappingLoan", targets: ["js", "go", "vm", "wasm"], code: "FLICK-T135",
    message: /`lease` is lent to a callback/, at: /^lease$/,
  },
  // Direct Wasm has no arena allocator, so it cannot lend a pool's slot.
  {
    name: "Owners", targets: ["wasm"], code: "FLICK-P013",
    message: /lacks required capability `storage\.borrow`/, at: /^BufferPool\.borrow lease/,
  },
].map(refusal => ({ ...refusal, cwd: refusal.name === "Owners" ? ownersApp : standalone(refusal.name) }));

function refuse(profile, target, { name, cwd, code, message, at }) {
  const dest = join(cwd, `refused-${target}-${profile}`);
  mkdirSync(dest);
  writeFileSync(join(dest, "keep"), "original");
  const result = spawnSync(compiler, ["build", "--offline", "--quiet", "--diagnostics", "json",
    "--profile", profile, "--target", target, "--out-dir", dest], { cwd, env, encoding: "utf8" });
  if (result.error) throw result.error;
  assert.ok(result.status > 0, `${target} accepted ${name}`);
  const errors = result.stderr.trim().split("\n").map(line => JSON.parse(line)).filter(d => d.severity === "error");
  assert.deepEqual(errors.map(d => d.code), [code], `${name} on ${target}`);
  const [diagnostic] = errors;
  assert.match(diagnostic.message, message);
  const source = readFileSync(join(cwd, `src/${name}.fl`), "utf8");
  assert.match(source.slice(diagnostic.range.start, diagnostic.range.end), at);
  assert.deepEqual(readdirSync(dest), ["keep"]);
  assert.equal(readFileSync(join(dest, "keep"), "utf8"), "original");
  report.rejections.push({ fixture: name, profile, target, code, range: diagnostic.range });
}

for (const profile of smoke ? ["debug"] : ["debug", "release"]) {
  for (const refusal of refusals) {
    for (const target of refusal.targets) refuse(profile, target, refusal);
  }
  await wasm(profile);
  for (const [app, ...expected] of [[consoleApp], [ownersApp, "ownership", owners.join("\n")]]) {
    vm(profile, app, ...expected);
    hosts(profile, app, ...expected);
  }
}
const path = join(dir, "report.json");
writeFileSync(path, JSON.stringify(report, null, 2) + "\n");
console.log(`Memory contract report: ${path}`);
