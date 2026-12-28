// Run the language's independent assertions through the real JS component.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { cpSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { combineReports, validateReport } from "./report.mjs";

const root = resolve(dirname(fileURLToPath(import.meta.url)), "../..");
const compiler = resolve(process.argv[2] ?? join(root, "target/e2e/flick"));
const component = resolve(process.argv[3] ?? join(root, "target/backends/js.wasm"));
const temporary = join(root, "target/tmp");
mkdirSync(temporary, { recursive: true });
const artifacts = mkdtempSync(join(temporary, "backend-js-conformance-"));
const language = join(root, "tests/language");
const bytes = readFileSync(component);
const digest = createHash("sha256").update(bytes).digest("hex");
const { identity } = JSON.parse(readFileSync(join(root, "backends/js/package/backend.json"), "utf8"));
const configuration = readFileSync(join(root, "tests/language/flick.toml"), "utf8");

// The release optimizer processes every module in a project. Split the input
// at module boundaries so each launch stays within the normal fuel limit.
// Run debug as one project to check the complete release report against it.
function prepare(name, files) {
  const project = join(artifacts, name);
  cpSync(join(language, "src"), join(project, "src"), { recursive: true });
  for (const file of files) {
    cpSync(join(language, "test", file), join(project, "test", file));
  }
  writeFileSync(join(project, "backend.wasm"), bytes);
  writeFileSync(join(project, "flick.toml"), `${configuration}\n[build.backend]\nid = "${identity.id}"\nversion = "${identity.version}"\nsha256 = "${digest}"\ncomponent = "backend.wasm"\n`);
  return project;
}

function run(project, runtime, profile, label) {
  const args = ["test", "--target", "js", "--runtime", runtime, "--profile", profile, "--seed", "42", "--reporter", "json", "--offline"];
  const result = spawnSync(compiler, args, {
    cwd: project,
    env: { ...process.env, FLICK_STD_PATH: join(root, "packages/std") },
    encoding: "utf8", maxBuffer: 16 << 20,
  });
  writeFileSync(join(project, `${label}.json`), result.stdout ?? "");
  writeFileSync(join(project, `${label}.log`), result.stderr ?? "");
  assert.equal(result.error, undefined, `${label}: ${result.error}`);
  assert.equal(result.status, 0, `${label}: ${result.stderr}\nartifacts: ${project}`);
  // The shared component driver publishes this manifest for its chosen launch.
  assert.ok(readFileSync(join(project, ".flick/test/.flick-backend.cbor")).length > 0);
  return JSON.parse(result.stdout);
}

const files = readdirSync(join(language, "test"), { recursive: true }).filter(file => file.endsWith(".fl")).sort();
const part = Math.ceil(files.length / 3);
const debug = prepare("debug", files);
const release = ["first", "second", "third"].map((name, at) => prepare(name, files.slice(at * part, (at + 1) * part)));
let baseline;
for (const runtime of ["effect", "rt"]) {
  for (const profile of ["debug", "release"]) {
    const label = `${runtime}-${profile}`;
    const report = profile === "debug"
      ? run(debug, runtime, profile, label)
      : combineReports(release.map(project => run(project, runtime, profile, label)));
    validateReport(report, label);
    if (baseline) assert.deepEqual(report, baseline, label);
    else baseline = report;
    console.log(`${label}: ${report.tests.length} assertions passed through ${identity.id}@${identity.version}#${digest}`);
  }
}
console.log(`Artifacts: ${artifacts}`);
