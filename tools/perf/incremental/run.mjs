// Matched RFC §25.2 samples. The compiler source trees supply std and their release backends.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { closeSync, constants, cpSync, mkdirSync, mkdtempSync, openSync, readFileSync, readdirSync, rmSync, statSync, writeSync } from "node:fs";
import { cpus, loadavg, release, tmpdir, totalmem } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { cliCaseNames, runCliCase } from "./cli.mjs";
import { verifyCompiler } from "./compiler.mjs";
import { verifyOptimizerControl } from "./control.mjs";
import { runContentionCase } from "./contention.mjs";
import { runEditorCase } from "./editor.mjs";

const source = path.dirname(fileURLToPath(import.meta.url));
const scenarios = [...cliCaseNames, "ide-edits", "contention"];
const { values } = parseArgs({ options: {
  baseline: { type: "string" }, candidate: { type: "string" },
  "baseline-root": { type: "string" }, "candidate-root": { type: "string" },
  "baseline-optimizer-backends": { type: "string" }, "candidate-optimizer-backends": { type: "string" },
  out: { type: "string" }, rounds: { type: "string", default: "3" }, cases: { type: "string" },
} });
for (const option of ["baseline", "candidate", "baseline-root", "candidate-root", "out"]) {
  assert.ok(values[option], `missing --${option}`);
}
const rounds = Number(values.rounds);
assert.ok(Number.isSafeInteger(rounds) && rounds > 0, "rounds must be a positive integer");
const selected = values.cases?.split(",") ?? scenarios;
assert.ok(selected.length && new Set(selected).size === selected.length && selected.every((n) => scenarios.includes(n)), "unknown or duplicate workload");

const command = (cwd, name, args) => execFileSync(name, args, { cwd, encoding: "utf8" }).trim();
const sha256 = (file) => createHash("sha256").update(readFileSync(file)).digest("hex");
const controlPatch = path.join(source, "optimizer-control.patch");
function compiler(variant) {
  const checkout = path.resolve(values[`${variant}-root`]);
  const binary = path.resolve(values[variant]);
  const info = verifyCompiler(checkout, binary);
  const opt = values[`${variant}-optimizer-backends`];
  const optimizer = opt && path.resolve(opt);
  info.executableModifiedNs = String(statSync(binary, { bigint: true }).mtimeNs);
  info.optimizerControl = optimizer ? verifyOptimizerControl(optimizer, info.revision, info.backends.js, controlPatch) : null;
  return { binary, checkout, optimizer, info };
}

const variants = { baseline: compiler("baseline"), candidate: compiler("candidate") };
if (variants.baseline.info.revision !== variants.candidate.info.revision) {
  assert.notEqual(variants.baseline.info.binarySha256, variants.candidate.info.binarySha256, "two revisions reference the same executable");
}
const output = path.resolve(values.out);
mkdirSync(path.dirname(output), { recursive: true });
const fd = openSync(output, "wx");
const record = (data) => writeSync(fd, JSON.stringify(data) + "\n");
const scratch = mkdtempSync(path.join(tmpdir(), "flick-caci-workloads-"));
function seedContents(directory) {
  mkdirSync(directory, { recursive: true });
  const files = readdirSync(directory, { recursive: true, withFileTypes: true })
    .filter((entry) => entry.isFile());
  const bytes = files.reduce((total, entry) => total + statSync(path.join(entry.parentPath, entry.name)).size, 0);
  return { files: files.length, bytes };
}

let failed = 0, unavailable = 0;
const seed = path.join(scratch, "tool-seed");
const goWorkloads = ["generic", "target-switch", "separate-copies"];
async function run(name, variant, warmup = false) {
  const sample = mkdtempSync(path.join(scratch, "sample-"));
  const root = path.join(sample, "work");
  mkdirSync(root);
  const tools = warmup ? seed : path.join(sample, "tools");
  const { binary, checkout, optimizer } = variants[variant];
  // The JS component owns release optimization. Its control uses this same CLI and std.
  process.env.FLICK_STD_PATH = path.join(checkout, "packages", "std");
  process.env.FLICK_BACKENDS_PATH = path.join(checkout, "backends");
  process.env.FLICK_RUNTIME_PATH = path.join(checkout, "runtime");
  try {
    if (name !== "ide-edits") {
      const caches = goWorkloads.includes(name) ? ["wasmtime", "go"] : ["wasmtime"];
      for (const cache of caches) {
        const original = path.join(seed, cache);
        mkdirSync(original, { recursive: true });
        if (!warmup) cpSync(original, path.join(tools, cache), { recursive: true, mode: constants.COPYFILE_FICLONE });
      }
      process.env.FLICK_WASMTIME_CACHE_DIR = path.join(tools, "wasmtime");
      process.env.GOCACHE = path.join(tools, "go");
    }
    if (name === "contention") return await runContentionCase({ binary, root });
    if (name === "ide-edits") return await runEditorCase({ binary, root });
    return await runCliCase({ name, binary, alternateBackendsPath: optimizer, root });
  } finally {
    rmSync(sample, { force: true, recursive: true });
  }
}

try {
  const started = new Date().toISOString();
  const warmup = selected.some((n) => goWorkloads.includes(n)) ? "target-switch" : "noop";
  if (selected.some((n) => n !== "ide-edits")) {
    for (const variant of ["baseline", "candidate"]) {
      await run(warmup, variant, true);
      if (selected.includes("optimizer-switch") && variants[variant].optimizer) await run("optimizer-switch", variant, true);
    }
  }

  const sourceHashes = Object.fromEntries(readdirSync(source).filter((f) => f.endsWith(".mjs")).sort()
    .map((f) => [f, sha256(path.join(source, f))]));
  record({
    type: "environment", schema: 1, started, rounds, scenarios: selected,
    platform: process.platform, osRelease: release(), arch: process.arch, cpu: cpus()[0]?.model,
    logicalCpus: cpus().length, memoryBytes: totalmem(), node: process.version,
    go: command(source, "go", ["version"]), git: command(source, "git", ["--version"]),
    sources: sourceHashes, optimizerControlSha256: sha256(path.join(source, "optimizer-control.patch")),
    toolSeed: Object.fromEntries(["wasmtime", "go"].map((kind) => [kind, seedContents(path.join(seed, kind))])),
    compilers: { baseline: variants.baseline.info, candidate: variants.candidate.info },
  });

  for (let round = 1; round <= rounds; round++) {
    for (const [index, name] of selected.entries()) {
      const order = (round + index) % 2 ? ["baseline", "candidate"] : ["candidate", "baseline"];
      for (const variant of order) {
        const sample = { type: "sample", round, name, variant, loadAverage: loadavg() };
        try {
          const result = await run(name, variant);
          if (result.unavailable) unavailable++;
          record({ ...sample, ...result });
        } catch (error) {
          failed++;
          record({ ...sample, failure: error.message.replaceAll(scratch, "<workdir>") });
          console.error(error);
        }
        console.error(`round ${round}/${rounds}  ${variant}  ${name}`);
      }
    }
  }
  record({ type: "end", failures: failed, unavailable });
  if (failed || unavailable) process.exitCode = 1;
} finally {
  closeSync(fd);
  rmSync(scratch, { force: true, recursive: true });
}
