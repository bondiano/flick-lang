// Compile one Flick module with the checkout's actual CLI and pinned backends.
// Each host compares results with vectors.mjs, never with another backend.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { parseVmStats } from "../../vm/bench/perf/vm-benches.mjs";
import { goHeap } from "./go.mjs";
import { instances, jsHeap } from "./js.mjs";
import { marks, owners, reads, vectors, wire, writes } from "./vectors.mjs";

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
const cases = Object.entries(workloads).flatMap(([name, rows]) =>
  (smoke ? rows.slice(0, 6) : rows).map(row => [name, ...row]));
// The marked functions count the same prefixes as `scan`.
const steady = [
  ...vectors.filter(([from, , count]) => from === 0 && count >= 0).map(([, length, count]) => ["high", length, count]),
  ...marks.map(row => ["marks", ...row]),
];
// Every prefix `scan` counts, from the formula of the sample.
const high = end => Array.from({ length: end }, (_, i) => (73 * i + 19) % 256).filter(byte => byte >= 128).length;
const prefixes = Array.from({ length: 65 }, (_, end) => ["scan", 0, end, high(end)]);
const answers = rows => rows.map(row => row.at(-1)).join("\n");
const report = {
  mode, cases, rejections: [], compiler: run(compiler, ["--version"]), node: process.version, go: run("go", ["version"]),
  vm: run(join(bin, "flick-vm"), ["--version"]),
  runtime: JSON.parse(readFileSync(join(root, "runtime/package.json"))).version,
  effect: JSON.parse(readFileSync(join(root, "packages/effect-ts/package.json"))).version,
  fixture: digest(join(import.meta.dirname, "Memory.fl")), owners: digest(join(import.meta.dirname, "Owners.fl")),
  noAlloc: digest(join(import.meta.dirname, "NoAlloc.fl")),
  components: {}, results: [], goHeap: [], jsHeap: [],
};
for (const name of ["js", "go", "wasm", "native"]) {
  const pkg = join(root, "backends", name, "package");
  const { identity, sha256, ir } = JSON.parse(readFileSync(join(pkg, "backend.json")));
  assert.equal(digest(join(pkg, "component.wasm")), sha256, name);
  report.components[name] = { ...identity, sha256, ir };
}

function project(name, module, config, entry) {
  const cwd = join(dir, name);
  mkdirSync(join(cwd, "src"), { recursive: true });
  copyFileSync(join(import.meta.dirname, `${module}.fl`), join(cwd, `src/${module}.fl`));
  writeFileSync(join(cwd, "src/Entry.fl"), entry);
  writeFileSync(join(cwd, "flick.toml"), `schema-version = 1\n[project]\n${config}\n[dependencies]\nstd = "0.5.0"\n`);
  return cwd;
}

// A program that prints the answer to each row: a function, its arguments and
// the expected result.
const consoleProject = (name, module, rows) => project(name, module, `kind = "app"
entry = "Entry"
[tools]
"flick/go" = ["go"]`, `module Entry exposing (main)
import Host
import ${module}
import Platform
main : Unit ->{Host.Console; AppError} Unit
let main () =
${rows.map(([name, ...row]) => `  Platform.stdout_line (show (${module}.${name} ${row.slice(0, -1).map(x => `(${x})`).join(" ")}))`).join("\n")}
`);

const parameters = ["a", "b"];
function bindings(module, rows) {
  const arity = new Map(rows.map(([name, ...row]) => [name, row.length - 1]));
  const names = [...arity.keys()].join(", ");
  const code = [...arity].map(([name, count]) => {
    const args = parameters.slice(0, count).join(" ");
    return `@export "${name}"
${name} : ${"Int -> ".repeat(count)}Int
let ${name} ${args} = ${module}.${name} ${args}
`;
  }).join("\n");
  return { names, code };
}

const llvm = `
[tools]
"flick/native" = ["opt", "llc", "clang", "wasm-ld"]`;

// The same functions as exports of a core module.
function coreProject(name, module, rows, environment = "wasm/node") {
  const { names, code } = bindings(module, rows);
  return project(name, module, `kind = "app"
entry = "Entry"
[build]
environment = "${environment}"${llvm}`, `module Entry exposing (main, ${names})
import ${module}
${code}
main : Unit -> Unit
let main () = ()
`);
}

const consoleApp = consoleProject("console", "Memory", cases);
const core = coreProject("core", "Memory", cases);
const steadyApp = consoleProject("steady-console", "NoAlloc", steady);
const steadyCore = coreProject("steady-core", "NoAlloc", steady);
const nativeCore = coreProject("native-core", "Memory", cases, "native/wasm32-node");
const nativeSteady = coreProject("native-steady", "NoAlloc", steady, "native/wasm32-node");
const world = bindings("Memory", cases);
const [wit, nativeWit] = ["wasm/component", "native/wasm32-component"].map(environment => project(
  environment.replace("/", "-"), "Memory", `kind = "lib"
[build]
environment = "${environment}"
[target.${environment.split("/")[0]}]
wit = "world.wit"${llvm}`, `module Entry exposing (${world.names})
import Memory
${world.code}`));
const functions = Object.keys(workloads).map(name => `  export ${name}: func(a: s32, b: s32) -> s32;`);
for (const app of [wit, nativeWit]) writeFileSync(join(app, "world.wit"), `package flick:memory; world probe {
${functions.join("\n")}
}
`);

// A checked-in module that is the whole program.
function standalone(name, folder = name, change = source => source) {
  const cwd = join(dir, folder);
  mkdirSync(join(cwd, "src"), { recursive: true });
  writeFileSync(join(cwd, `src/${name}.fl`), change(readFileSync(join(import.meta.dirname, `${name}.fl`), "utf8")));
  writeFileSync(join(cwd, "flick.toml"), `schema-version = 1
[project]
kind = "app"
entry = "${name}"
[tools]
"flick/go" = ["go"]
[dependencies]
std = "0.5.0"
`);
  return cwd;
}
const ownersApp = standalone("Owners");
const allocationsApp = standalone("Allocations");
// The same cases without Go: its function is one of Flick here.
const jsAllocationsApp = standalone("Allocations", "js-allocations", source => {
  const foreign = 'foreign pure hypot from "math" "Hypot"';
  assert(source.includes(foreign));
  return source.replace(foreign, "let hypot x y = Float.sqrt (x * x + y * y)");
});
const instancesApp = standalone("Instances");

// What the compiler says about the memory of each file it has built.
const memoryReports = new Map();
function build(cwd, profile, name, args, file) {
  const dest = join(cwd, `${name}-${profile}`);
  const printed = run(compiler, ["build", "--offline", "--quiet", "--memory-report=json",
    "--profile", profile, "--out-dir", dest, ...args], { cwd });
  const { schema, programs: [{ artifact, figures, allocations }] } = JSON.parse(printed);
  assert.equal(schema, 1);
  const built = join(dest, file);
  memoryReports.set(built, { artifact, figures, allocations });
  return built;
}

function record(profile, target, artifact, actual, counters = {}, suite = "memory", expected = answers(cases)) {
  assert.equal(actual, expected, `${target} ${profile}: ${suite} results`);
  const metrics = {
    allocationRequests: null, backingGrowthBytes: null, copiedBytes: null,
    retainedBytes: null, peakLiveBytes: null, ...counters,
  };
  const memoryReport = memoryReports.get(artifact);
  // the JavaScript modules are reported together
  if (!artifact.endsWith(".js")) {
    assert.equal(memoryReport.artifact.sha256, digest(artifact), "the report is about another file");
  }
  report.results.push({ suite, profile, target, artifact: artifactHash(artifact), metrics, memoryReport });
  console.log(`${target} ${profile}: ${expected.split("\n").length} ${suite} results passed`);
}

// Include process launch and host startup. These are observations, never a CI threshold.
function hostRun(cmd, args, options) {
  const start = performance.now();
  const actual = run(cmd, args, options);
  return [actual, { processWallMs: performance.now() - start }];
}

// Calls each row on a fresh instance. `answer` sees what one call allocated.
async function coreRun(profile, app, rows, suite, answer = () => {}) {
  const native = app === nativeCore || app === nativeSteady;
  const file = native ? build(app, profile, "core", ["--wasm-cabi"], "module.wasm") : build(app, profile, "core", [], "program.wasm");
  const { instance: { exports: guest } } = await WebAssembly.instantiate(readFileSync(file));
  const before = guest.memory.buffer.byteLength;
  const live = guest.flick_heap_live_bytes();
  const objects = guest.flick_heap_live_objects();
  const allocations = guest.flick_heap_allocations();
  const start = performance.now();
  const results = rows.map(([name, ...row]) => {
    const taken = guest.flick_heap_allocations();
    const value = guest[`Entry.${name}`](...row.slice(0, -1));
    answer(name, guest.flick_heap_allocations() - taken);
    assert.equal(guest.flick_heap_live_objects(), objects, "guest leaked an object");
    assert.equal(guest.flick_heap_live_bytes(), live, "guest retained a payload");
    return value;
  });
  record(profile, native ? "native-wasm32-core" : "wasm-core", file, results.join("\n"), {
    guestCallsWallMs: performance.now() - start,
    allocationRequests: guest.flick_heap_allocations() - allocations,
    backingGrowthBytes: guest.memory.buffer.byteLength - before,
    retainedBytes: guest.flick_heap_live_bytes() - live,
    peakLiveBytes: guest.flick_heap_peak_live_bytes(),
  }, suite, answers(rows));
}

async function wasm(profile, target, [memory, marked, component]) {
  await coreRun(profile, memory, cases);
  // only the setup allocates, and it is the same for every length
  const taken = {};
  const note = (name, count) => (taken[name] ??= []).push(count);
  await coreRun(profile, memory, prefixes, "byte-scan", note);
  await coreRun(profile, marked, steady, "no-alloc", note);
  for (const [name, counts] of Object.entries(taken)) {
    assert.equal(new Set(counts).size, 1, `${name} allocates by its argument: ${counts}`);
  }
  const file = build(component, profile, "wit", [], "component.wasm");
  const input = cases.map(([name, a, b]) => `${name} ${a} ${b}\n`).join("");
  record(profile, `${target}-wit`, file, ...hostRun(join(bin, "examples/memory_contract"), [file], { input }));
}

function vm(profile, app, ...expected) {
  const image = build(app, profile, "vm", ["--target", "vm"], "main.fvm");
  const modes = [["reference"], ["engine", "off"]];
  if (!smoke) modes.push(["engine", "on"]);
  for (const [tier, native] of modes) {
    if (tier === "reference" && app === steadyApp) {
      refuseTier(profile, image);
      continue;
    }
    const name = `vm-${tier}${native ? "-" + native : ""}`;
    const path = join(dir, `${name}-${profile}.json`);
    const args = ["run", "--vm-tier", tier, "--stats-json", path];
    if (native) args.push("--native", native);
    const log = join(dir, `${name}-${profile}-memory.json`);
    const [actual, timing] = hostRun(join(bin, "flick-vm"), [...args, image], { env: { ...env, FLICK_MEMORY: log } });
    const stats = parseVmStats(name, readFileSync(path, "utf8"));
    const memory = JSON.parse(readFileSync(log, "utf8"));
    assert.equal(memory.artifact, digest(image), "the log is about another file");
    assert.equal(memory.allocations, stats.allocations);
    assert.equal("registers" in memory.unmeasured, tier === "reference");
    assert.equal("native code" in memory.unmeasured, native === "on");
    assert.equal(stats.tier, tier);
    assert.equal(stats.native, native === "on");
    record(profile, name, image, actual, {
      ...timing, allocationRequests: stats.allocations, frees: stats.frees,
      nativeCalls: stats.native_calls, regionCalls: stats.region_calls,
      storage: memory.peaks, allocatorPeakBytes: memory.allocator,
    }, ...expected);
  }
}

// The Reference tier allocates freely, so it refuses the call of a marked function.
function refuseTier(profile, image) {
  const result = spawnSync(join(bin, "flick-vm"), ["run", "--vm-tier", "reference", image], { env, encoding: "utf8" });
  if (result.error) throw result.error;
  assert.ok(result.status > 0, "the Reference tier ran a marked function");
  assert.equal(result.stdout, "");
  assert.match(result.stderr, /`@no_alloc`/);
  report.rejections.push({ fixture: "NoAlloc", profile, target: "vm-reference", code: null, range: null });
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

// Every run finds the area as the program reserved it.
async function runsApart(profile) {
  for (const runtime of ["rt", "effect"]) {
    const file = build(instancesApp, profile, `js-${runtime}`, ["--target", "js", "--runtime", runtime], "flick-main.js");
    record(profile, `js-${runtime}`, file, (await instances(file)).join("\n"), {}, "instances", "found [0]\n".repeat(3).trim());
  }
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
  // A function that takes no memory may not call one that does.
  {
    name: "HiddenAllocation", targets: ["vm", "wasm"], code: "FLICK-T145",
    message: /`height` is marked `@no_alloc`, but `height` calls `pile`, which allocates memory/, at: /^pile n xs$/,
  },
  // Only a native program for Linux knows that a buffer is on its stack.
  {
    name: "HostStack", targets: ["js", "go", "vm", "wasm"], code: "FLICK-T150",
    message: /cannot certify physical host stack placement/, at: /^Stack\.with_buffer/,
  },
  // The engine and the Go compiler choose where values live.
  {
    name: "HiddenAllocation", targets: ["js", "go"], code: "FLICK-T145",
    message: /backend cannot confirm `@no_alloc`/, at: /^@no_alloc$/,
  },
].map(refusal => ({ ...refusal, cwd: refusal.name === "Owners" ? ownersApp : standalone(refusal.name) }));

// JavaScript is refused with each runtime, and for a browser as for Node.
const variants = {
  js: ["--target", "js", "--runtime", "rt"],
  "js-effect": ["--target", "js", "--runtime", "effect"],
  "js-browser": [],
};
function refuse(profile, target, { name, cwd, code, message, at }) {
  const config = join(cwd, "flick.toml");
  const plain = readFileSync(config, "utf8");
  if (target === "js-browser") writeFileSync(config, `${plain}[build]\nenvironment = "js/browser"\n`);
  const dest = join(cwd, `refused-${target}-${profile}`);
  mkdirSync(dest);
  writeFileSync(join(dest, "keep"), "original");
  const result = spawnSync(compiler, ["build", "--offline", "--quiet", "--diagnostics", "json",
    "--profile", profile, ...(variants[target] ?? ["--target", target]), "--out-dir", dest], { cwd, env, encoding: "utf8" });
  writeFileSync(config, plain);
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
    const targets = refusal.targets.flatMap(it => it === "js" ? Object.keys(variants) : it);
    for (const target of targets) refuse(profile, target, refusal);
  }
  await wasm(profile, "wasm", [core, steadyCore, wit]);
  // needs the tools of LLVM, which the smoke run does not ask for
  if (!smoke) await wasm(profile, "native-wasm32", [nativeCore, nativeSteady, nativeWit]);
  for (const [app, ...expected] of [[consoleApp], [ownersApp, "ownership", owners.join("\n")]]) {
    vm(profile, app, ...expected);
    hosts(profile, app, ...expected);
  }
  await runsApart(profile);
  vm(profile, steadyApp, "no-alloc", answers(steady));
  report.goHeap.push(goHeap(profile, { app: allocationsApp, env, build, run, reports: memoryReports }));
  console.log(`go ${profile}: allocations of ${report.goHeap.at(-1).cases.length} cases passed`);
  for (const runtime of ["rt", "effect"]) {
    report.jsHeap.push(jsHeap(profile, runtime, { app: jsAllocationsApp, env, build, run, reports: memoryReports }));
    console.log(`js-${runtime} ${profile}: use of ${report.jsHeap.at(-1).cases.length} cases passed`);
  }
}
const path = join(dir, "report.json");
writeFileSync(path, JSON.stringify(report, null, 2) + "\n");
console.log(`Memory contract report: ${path}`);
