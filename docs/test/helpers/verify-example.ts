// One module of the site does what its page says, with the real compiler: the gallery's examples and the tour's lessons.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { cpSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
export const repo = path.join(here, "../../..");
export const flick = process.env.FLICK_BIN ?? path.join(repo, "target/debug/flick");

/** The errors and warnings in `flick check --diagnostics json` output. */
export const problems = (stderr: string): ReadonlyArray<{ readonly code: string; readonly severity: string; readonly message: string; readonly path: string }> =>
  stderr
    .split("\n")
    .filter((line) => line.startsWith("{"))
    // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the compiler writes one JSON event a line
    .map((line) => JSON.parse(line) as { code: string; severity: string; message: string; path: string });

/** The distinct codes of the errors in `flick check --diagnostics json` output. */
export const errorCodes = (stderr: string): ReadonlyArray<string> => [
  ...new Set(problems(stderr).filter((problem) => problem.severity === "error").map((problem) => problem.code)),
];

/**
 * Checks `file` as `Main.fl` in `target/tmp/<name>`: `fail CODE` reports
 * exactly that code; `run` and `ui` check clean and build in both profiles,
 * and a `run` prints `stdout`. Network examples can supply fetch fixtures.
 */
export const verifyExample = (
  name: string,
  file: string,
  expect: string,
  stdout?: string,
  fetchFixture?: string,
  packages?: ReadonlyArray<string>,
): void => {
  const dir = path.join(repo, "target/tmp", name);
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  cpSync(file, path.join(dir, "Main.fl"));
  const projectArgs: Array<string> = [];
  if (packages !== undefined && packages.length > 0) {
    const projectDir = path.join(dir, ".project");
    mkdirSync(projectDir, { recursive: true });
    const deps = packages
      .map((pkg) => `${pkg} = { path = ${JSON.stringify(path.join(repo, "packages", pkg))} }`)
      .join("\n");
    writeFileSync(
      path.join(projectDir, "flick.toml"),
      `schema-version = 1\n\n[project]\nkind = "lib"\nsource-dir = "src"\n\n[dependencies]\n${deps}\n`,
    );
    projectArgs.push("--project", projectDir);
  }
  if (expect.startsWith("fail ")) {
    const checked = spawnSync(flick, ["check", "Main.fl", ...projectArgs, "--diagnostics", "json"], { cwd: dir, encoding: "utf8" });
    assert.notEqual(checked.status, 0, name);
    assert.deepEqual(errorCodes(checked.stderr), [expect.slice("fail ".length)], checked.stderr);
    return;
  }
  execFileSync(flick, ["check", "Main.fl", ...projectArgs, "--warnings-as-errors"], { cwd: dir });
  for (const profile of ["debug", "release"]) {
    // as the playground builds it: for Flick's own runtime
    execFileSync(flick, ["build", "Main.fl", ...projectArgs, "--runtime", "rt", "--profile", profile, "--out-dir", profile], { cwd: dir });
    if (expect !== "run") continue;
    const args = [path.join(here, "../run-linked.ts"), path.join(dir, profile), "flick-main.js"];
    if (fetchFixture !== undefined) args.push(fetchFixture);
    const out = execFileSync("node", args, {
      cwd: path.join(here, ".."),
      encoding: "utf8",
    });
    assert.equal(out, readFileSync(stdout ?? "", "utf8"), `${name}, ${profile}`);
  }
};
