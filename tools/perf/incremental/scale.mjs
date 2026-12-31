// How the time after an edit grows with the size of the project: the same
// edits in 5 and in 30 copies of one set of modules, each command in a new
// process, and the editor's diagnostics in one language server.
//
//   node tools/perf/incremental/scale.mjs [--flick BIN] [--only check,js-debug,editor]
//        [--sizes 5,30] [--rounds 3] [--json FILE]
//
// Everything takes three minutes; `--only check,js-release` takes half of one.
import { spawnSync } from "node:child_process";
import { cpSync, existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { parseArgs } from "node:util";
import { connect } from "../../lsp-bench/client.mjs";
import { edits, writeCopies } from "./copies.mjs";

const checkout = fileURLToPath(new URL("../../../", import.meta.url));
const { values } = parseArgs({
  options: {
    flick: { type: "string", default: path.join(checkout, "target/release/flick") },
    only: { type: "string", default: "check,js-debug,js-release,go-debug,go-release,vm-debug,vm-release,editor" },
    sizes: { type: "string", default: "5,30" },
    rounds: { type: "string", default: "3" },
    json: { type: "string" },
  },
});
const flick = path.resolve(values.flick);
if (!existsSync(flick)) throw new Error(`no compiler at ${flick}: build one with \`cargo build --release -p flick\``);
const rounds = Number(values.rounds);
const sizes = values.sizes.split(",").map(Number);

const scratch = mkdtempSync(path.join(tmpdir(), "flick-scale-"));
// one compiled copy of each backend for all projects, everything else of a project its own
const shared = {
  ...process.env,
  FLICK_BACKENDS_PATH: process.env.FLICK_BACKENDS_PATH ?? path.join(checkout, "backends"),
  FLICK_WASMTIME_CACHE_DIR: path.join(scratch, "wasmtime"),
  NO_COLOR: "1",
};
shared.GOCACHE ??= spawnSync("go", ["env", "GOCACHE"], { encoding: "utf8" }).stdout?.trim();

/** A project of `count` copies with a `std` and a cache of its own. */
function project(name, count, profile) {
  const at = path.join(scratch, name);
  const std = path.join(at, "std");
  cpSync(path.join(checkout, "packages/std"), std, { recursive: true });
  const root = path.join(at, "project");
  const shape = writeCopies(root, count, { profile, std });
  return { root, std, shape, env: { ...shared, FLICK_STD_PATH: std, XDG_CACHE_HOME: path.join(at, "cache") } };
}

const median = (times) => times.toSorted((a, b) => a - b)[times.length >> 1];

/** One command in a project: its time and how many modules `--timings` says it checked. */
function run({ root, env }, args) {
  const started = performance.now();
  const out = spawnSync(flick, ["--timings", "--diagnostics", "json", ...args], { cwd: root, env, encoding: "utf8", maxBuffer: 1 << 28 });
  const ms = performance.now() - started;
  if (out.status !== 0) throw new Error(`flick ${args.join(" ")} failed in ${root}:\n${out.stderr.slice(0, 4000)}`);
  const events = `${out.stdout}\n${out.stderr}`.split("\n").filter((line) => line.startsWith("{"));
  const timings = events.map((line) => JSON.parse(line)).find((event) => event.type === "timings");
  return { ms, checked: timings?.modules.length };
}

/** The median of `measure` over the rounds of each edit; the texts are put back after it. */
async function edited({ root, std }, names, measure) {
  const results = {};
  for (const name of names) {
    const edit = edits[name];
    const at = path.join(edit.std ? std : root, "src", edit.file);
    const text = readFileSync(at, "utf8");
    const samples = [];
    for (let n = 1; n <= rounds; n++) samples.push(await measure(at, edit.apply(text, n)));
    writeFileSync(at, text);
    const times = samples.map((sample) => sample.ms);
    results[name] = { ms: median(times), times: times.map(Math.round), checked: samples.at(-1).checked };
  }
  return results;
}

async function commands(project, args) {
  const cold = run(project, args);
  const again = run(project, args);
  const results = await edited(project, Object.keys(edits), (at, text) => {
    writeFileSync(at, text);
    return run(project, args);
  });
  return { cold: { ms: cold.ms, checked: cold.checked }, unchanged: { ms: again.ms, checked: again.checked }, ...results };
}

async function editor(project) {
  const client = connect(flick, { env: project.env });
  await client.request("initialize", { capabilities: {}, rootUri: pathToFileURL(project.root).href });
  client.send({ method: "initialized", params: {} });
  let version = 1;
  const opened = new Set();
  const results = await edited(project, ["body", "export"], async (at, text) => {
    const uri = pathToFileURL(at).href;
    const published = () => client.diagnostics(uri);
    if (!opened.has(uri)) {
      const first = published();
      const document = { uri, languageId: "flick", version: ++version, text: readFileSync(at, "utf8") };
      client.send({ method: "textDocument/didOpen", params: { textDocument: document } });
      await first;
      opened.add(uri);
    }
    const done = published();
    const started = performance.now();
    client.send({ method: "textDocument/didChange", params: { textDocument: { uri, version: ++version }, contentChanges: [{ text }] } });
    await done;
    return { ms: performance.now() - started };
  });
  client.server.kill();
  return results;
}

const measured = {};
try {
  for (const what of values.only.split(",")) {
    const [target, profile = "debug"] = what.split("-");
    const args = target === "check" ? ["check"] : ["build", "--target", target];
    if (target !== "editor") run(project(`${what}-warm`, 1, profile), args);
    measured[what] = [];
    for (const size of sizes) {
      const of = project(`${what}-${size}`, size, profile);
      const results = target === "editor" ? await editor(of) : await commands(of, args);
      measured[what].push({ size, ...of.shape, results });
    }
    const [small, large] = [measured[what][0], measured[what].at(-1)];
    console.log(`${what}: ${small.lines} lines, ${large.lines} lines`);
    for (const name of Object.keys(small.results)) {
      const [a, b] = [small.results[name], large.results[name]];
      const checked = b.checked === undefined ? "" : `  modules checked ${a.checked} ${b.checked}`;
      console.log(`  ${name.padEnd(9)} ${a.ms.toFixed(0).padStart(6)} ms ${b.ms.toFixed(0).padStart(6)} ms  x${(b.ms / a.ms).toFixed(2)}${checked}`);
    }
  }
  if (values.json) writeFileSync(values.json, `${JSON.stringify({ flick, rounds, measured }, null, 2)}\n`);
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
process.exit(0);
