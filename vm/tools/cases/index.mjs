// Run the checked-in `tests/run/model.txt` corpus through `flick run --target vm`
// in both `debug` and `release` profiles with an empty PATH (proving no external
// `node` or `go` process is spawned), asserting exact `.stdout` and `.exit`.
// Then the same for the prepared image of each case, which `flick-vm` runs.
//
//   node vm/tools/cases/index.mjs <flick> <flick-vm>
import { spawn } from "node:child_process";
import { existsSync, mkdtempSync, readdirSync, readFileSync, rmSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join, resolve } from "node:path";

const [flickArg, vmArg] = process.argv.slice(2);
if (!flickArg || !vmArg) {
  console.error("usage: index.mjs <flick> <flick-vm>");
  process.exit(2);
}

const flick = resolve(flickArg);
const vm = resolve(vmArg);
const runRoot = resolve("tests/run");
const cases = readFileSync(join(runRoot, "model.txt"), "utf8")
  .split("\n")
  .map((line) => line.split("#")[0].trim())
  .filter((line) => line !== "");

const env = { ...process.env, PATH: "" };
const jobs = Math.max(1, Math.min(availableParallelism(), 8));

const project = ["--project", join(runRoot, "flick.toml"), "--target", "vm"];

function run(command, args) {
  return new Promise((done) => {
    const child = spawn(command, args, { env });
    let stdout = "";
    let stderr = "";
    child.stdout.on("data", (chunk) => {
      stdout += chunk;
    });
    child.stderr.on("data", (chunk) => {
      stderr += chunk;
    });
    child.on("close", (exit) => done({ exit, stdout, stderr }));
  });
}

const runProgram = (profile) => (fl) => run(flick, ["run", ...project, "--profile", profile, fl]);

async function runPrepared(fl) {
  const dir = mkdtempSync(join(tmpdir(), "flick-prepared-"));
  try {
    const options = ["--profile", "release", "--prepared", "--out-dir", dir];
    const built = await run(flick, ["build", ...project, ...options, fl]);
    const image = readdirSync(dir).find((name) => name.endsWith(".fvb"));
    return built.exit === 0 && image ? await run(vm, ["run", join(dir, image)]) : built;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

async function check(rel, runCase) {
  const expectedStdout = readFileSync(join(runRoot, `${rel}.stdout`), "utf8");
  const exitFile = join(runRoot, `${rel}.exit`);
  const expectedExit = existsSync(exitFile)
    ? Number.parseInt(readFileSync(exitFile, "utf8").trim(), 10)
    : 0;
  const { exit, stdout, stderr } = await runCase(join(runRoot, `${rel}.fl`));
  const stdoutMatch = stdout === expectedStdout;
  return exit === expectedExit && stdoutMatch
    ? null
    : { rel, expectedExit, actualExit: exit, stdoutMatch, stderr: stderr.slice(0, 400) };
}

async function checkAll(runCase) {
  let next = 0;
  const failures = [];
  async function worker() {
    while (next < cases.length) {
      const problem = await check(cases[next++], runCase);
      if (problem) failures.push(problem);
    }
  }
  await Promise.all(Array.from({ length: jobs }, worker));
  return failures;
}

let failed = false;
for (const [how, runCase] of [
  ["debug", runProgram("debug")],
  ["release", runProgram("release")],
  ["prepared", runPrepared],
]) {
  const failures = await checkAll(runCase);
  console.log(`vm (${how}): ${cases.length - failures.length}/${cases.length} passed`);
  for (const f of failures) {
    failed = true;
    console.error(
      `FAIL ${f.rel} (${how}): exit ${f.actualExit} (expected ${f.expectedExit}), stdoutMatch=${f.stdoutMatch}\n${f.stderr}`,
    );
  }
}
if (failed) process.exit(1);
