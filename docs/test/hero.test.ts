import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.join(here, "../..");
const flick = process.env.FLICK_BIN ?? path.join(process.env.CARGO_TARGET_DIR ?? path.join(repo, "target"), "debug/flick");

const check = (file: string) => spawnSync(flick, ["check", file, "--color", "never"], { encoding: "utf8" });

test("the signature on the landing page holds, and taking Log out of it is FLICK-E002", async () => {
  const out = path.join(repo, "target/tmp/hero");
  rmSync(out, { recursive: true, force: true });
  execFileSync(flick, [
    "build",
    path.join(here, "../src/widgets/Hero.fl"),
    "--project",
    path.join(here, "../src/widgets"),
    "--out-dir",
    out,
    "--color",
    "never",
  ]);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the compiled module exports what `Hero.fl` exposes
  const hero = (await import(pathToFileURL(path.join(out, "Hero.js")).href)) as { honest_source: string; lying_source: string };

  const programs = path.join(out, "programs");
  mkdirSync(programs);
  const honest = path.join(programs, "honest.fl");
  const lying = path.join(programs, "lying.fl");
  writeFileSync(honest, hero.honest_source);
  writeFileSync(lying, hero.lying_source);

  const truth = check(honest);
  assert.equal(truth.status, 0, truth.stderr);
  const lie = check(lying);
  assert.equal(lie.status, 1);
  assert.match(lie.stderr, /FLICK-E002/);
  assert.match(lie.stderr, /service `Log`/);
});

test("the landing page's hovers select the official packages its samples import", () => {
  const samples = path.join(here, "../src/widgets/samples");
  const selected = JSON.parse(readFileSync(path.join(samples, "packages.json"), "utf8")) as Array<string>;
  const packages = path.join(repo, "packages");
  const owner = new Map<string, string>();
  for (const name of readdirSync(packages)) {
    const list = path.join(packages, name, "src/modules.txt");
    if (!existsSync(list)) continue;
    for (const line of readFileSync(list, "utf8").split("\n")) {
      if (line.trim() !== "" && !line.startsWith("#")) owner.set(line.trim(), name);
    }
  }
  for (const name of readdirSync(samples).filter((file) => file.endsWith(".fl"))) {
    for (const [, module] of readFileSync(path.join(samples, name), "utf8").matchAll(/^import ([A-Z][\w.]*)/gm)) {
      const needed = owner.get(module ?? "");
      if (needed !== undefined) assert.ok(selected.includes(needed), `${name} imports ${module} of ${needed}`);
    }
  }
});

test("the code samples on the landing page compile", () => {
  const samples = path.join(here, "../src/widgets/samples");
  const selected = JSON.parse(readFileSync(path.join(samples, "packages.json"), "utf8")) as Array<string>;
  const project = path.join(repo, "target/tmp/hero-samples");
  rmSync(project, { recursive: true, force: true });
  mkdirSync(project, { recursive: true });
  const deps = selected
    .map((pkg) => `${pkg} = { path = ${JSON.stringify(path.join(repo, "packages", pkg))} }`)
    .join("\n");
  writeFileSync(
    path.join(project, "flick.toml"),
    `schema-version = 1\n\n[project]\nkind = "lib"\nsource-dir = "."\n\n[dependencies]\n${deps}\n`,
  );
  for (const name of readdirSync(samples).filter((file) => file.endsWith(".fl"))) {
    const result = spawnSync(
      flick,
      ["check", path.join(samples, name), "--project", project, "--color", "never"],
      { encoding: "utf8" },
    );
    assert.equal(result.status, 0, `${name}: ${result.stderr}`);
  }
});
