// Matched RFC §25.2 samples. The compiler source trees supply std and their release backends.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { closeSync, mkdirSync, mkdtempSync, openSync, readFileSync, readdirSync, rmSync, statSync, writeSync } from "node:fs";
import { cpus, loadavg, release, tmpdir, totalmem } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { cliCaseNames, runCliCase } from "./cli.mjs";
import { runContentionCase } from "./contention.mjs";
import { runEditorCase } from "./editor.mjs";

const source = path.dirname(fileURLToPath(import.meta.url));
const scenarios = [...cliCaseNames, "ide-edits", "contention"];
const { values } = parseArgs({ options: {
  baseline: { type: "string" }, candidate: { type: "string" },
  "baseline-root": { type: "string" }, "candidate-root": { type: "string" },
  "baseline-optimizer": { type: "string" }, "candidate-optimizer": { type: "string" },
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
function compiler(variant) {
  const checkout = path.resolve(values[`${variant}-root`]);
  const binary = path.resolve(values[variant]);
  const optimizer = values[`${variant}-optimizer`] && path.resolve(values[`${variant}-optimizer`]);
  const gitObject = (revision) => command(checkout, "git", ["rev-parse", "--verify", revision]);
  function executable(file) {
    const stat = statSync(file, { bigint: true });
    return { sha256: sha256(file), bytes: Number(stat.size), modifiedNs: String(stat.mtimeNs) };
  }
  const info = {
    revision: gitObject("HEAD"), executable: executable(binary), version: command(checkout, binary, ["--version"]),
    optimizerTree: gitObject("HEAD:flick-backend-support/src/opt"), optimizerExecutable: optimizer ? executable(optimizer) : null,
    standardLibraryTree: gitObject("HEAD:packages/std"),
    backends: Object.fromEntries(["js", "go"].map((id) =>
      [id, sha256(path.join(checkout, "backends", id, "package", "component.wasm"))])),
    rustc: command(checkout, "rustc", ["-Vv"]),
  };
  return { binary, checkout, optimizer, info };
}

const variants = { baseline: compiler("baseline"), candidate: compiler("candidate") };
const output = path.resolve(values.out);
mkdirSync(path.dirname(output), { recursive: true });
const fd = openSync(output, "wx");
const record = (data) => writeSync(fd, JSON.stringify(data) + "\n");
const scratch = mkdtempSync(path.join(tmpdir(), "flick-caci-workloads-"));
let failed = 0, unavailable = 0;
async function run(name, variant) {
  const root = mkdtempSync(path.join(scratch, "case-"));
  const { binary, checkout, optimizer } = variants[variant];
  // The optimizer-switch case changes the executable with this variant's input files and tools held fixed.
  process.env.FLICK_STD_PATH = path.join(checkout, "packages", "std");
  process.env.FLICK_BACKENDS_PATH = path.join(checkout, "backends");
  process.env.FLICK_RUNTIME_PATH = path.join(checkout, "runtime");
  try {
    if (name === "contention") return await runContentionCase({ binary, root });
    if (name === "ide-edits") return await runEditorCase({ binary, root });
    return await runCliCase({ name, binary, alternateBinary: optimizer, root });
  } finally {
    rmSync(root, { force: true, recursive: true });
  }
}

try {
  // Retain external tool caches only. Each runCliCase owns an empty project and Flick stores.
  process.env.FLICK_WASMTIME_CACHE_DIR = path.join(scratch, "wasmtime");
  process.env.GOCACHE = path.join(scratch, "go-build");
  const sourceHashes = Object.fromEntries(readdirSync(source).filter((f) => f.endsWith(".mjs")).sort()
    .map((f) => [f, sha256(path.join(source, f))]));
  record({
    type: "environment", schema: 1, started: new Date().toISOString(), rounds, scenarios: selected,
    platform: process.platform, osRelease: release(), arch: process.arch, cpu: cpus()[0]?.model,
    logicalCpus: cpus().length, memoryBytes: totalmem(), node: process.version,
    go: command(source, "go", ["version"]), git: command(source, "git", ["--version"]),
    sources: sourceHashes, optimizerControlSha256: sha256(path.join(source, "optimizer-control.patch")),
    compilers: { baseline: variants.baseline.info, candidate: variants.candidate.info },
  });
  const warmup = selected.some((n) => ["generic", "target-switch", "separate-copies"].includes(n)) ? "target-switch" : "noop";
  if (selected.some((n) => n !== "ide-edits")) {
    for (const variant of ["baseline", "candidate"]) await run(warmup, variant);
  }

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
