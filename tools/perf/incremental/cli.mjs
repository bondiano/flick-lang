import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync, readdirSync, rmSync, statSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { fixtureNames, makeFixture } from "./fixtures.mjs";
import { diskUsage, measureBuild } from "./measure-build.mjs";
import { jsComponentDigest, linkRuntime, lockedCopies, prepareBranches, projectionWitness, withCleanState, writeSnapshot } from "./projects.mjs";

export const cliCaseNames = [...fixtureNames, "target-switch", "optimizer-switch", "separate-copies", "branch-switch", "object-deletion"];

const checkout = fileURLToPath(new URL("../../../", import.meta.url));

/** One ordered edit history in new CLI processes, with the caller supplying an empty scratch root. */
export async function runCliCase({ name, binary, alternateBackendsPath, root }) {
  assert.ok(cliCaseNames.includes(name), "unknown CLI workload " + name);
  if (name === "optimizer-switch" && !alternateBackendsPath) {
    return { name, steps: [], unavailable: "Provide the backend directory containing the rebuilt JS optimizer control." };
  }
  assert.deepEqual(readdirSync(root), [], "workload needs its own empty directory");
  const project = path.join(root, "project");
  const cacheHome = path.join(root, "cache");
  const env = {
    ...process.env,
    XDG_CACHE_HOME: cacheHome,
    FLICK_STORE: path.join(root, "packages"),
    FLICK_STD_PATH: process.env.FLICK_STD_PATH || path.join(checkout, "packages", "std"),
    FLICK_WASMTIME_CACHE_DIR: process.env.FLICK_WASMTIME_CACHE_DIR || path.join(root, "wasmtime"),
  };
  delete env.FLICK_PACKAGE_CACHE_POLICY;
  let stockDigest, controlDigest;
  if (name === "optimizer-switch") {
    delete env.FLICK_BACKENDS_INDEX;
    env.FLICK_BACKENDS_PATH ||= path.join(checkout, "backends");
    stockDigest = jsComponentDigest(env.FLICK_BACKENDS_PATH);
    controlDigest = jsComponentDigest(alternateBackendsPath);
    assert.notEqual(stockDigest, controlDigest, "the optimizer control must change the bytes of the JS component");
  }
  const usesGo = ["generic", "target-switch", "separate-copies"].includes(name);
  if (usesGo && !env.GOCACHE) env.GOCACHE = execFileSync("go", ["env", "GOCACHE"], { encoding: "utf8" }).trim();
  linkRuntime(root, process.env.FLICK_RUNTIME_PATH || path.join(checkout, "runtime"));

  const fixtureName = name === "optimizer-switch" ? "inline-body" : fixtureNames.includes(name) ? name : "body";
  let fixture = makeFixture(fixtureName);
  if (name === "separate-copies") fixture = lockedCopies(root, fixture.before["flick.toml"]);
  writeSnapshot(project, fixture.before);
  const selectBranch = name === "branch-switch" ? prepareBranches(project, fixture) : null;
  const defaultTarget = name === "generic" || name === "separate-copies" ? "go" : "js";
  const steps = [];
  const references = new Map();
  function run(label, snapshot, target = defaultTarget, at = project) {
    const isAfter = snapshot === fixture.after;
    const switched = label === "switch-optimizer";
    const sourceEnv = switched ? { ...env, FLICK_BACKENDS_PATH: alternateBackendsPath } : env;
    const selectedDigest = switched ? controlDigest : stockDigest;
    const args = { binary, project: at, target, env: sourceEnv,
      expected: isAfter ? fixture.expectedAfter : fixture.expectedBefore, errorCode: isAfter && fixture.errorAfter };
    const measured = measureBuild(args);
    const disk = diskUsage(at, cacheHome, env.FLICK_STORE, fixture.sourcePackage);
    if (selectedDigest) {
      const caller = readFileSync(path.join(at, "dist", "App", "Main.js"), "utf8");
      measured.optimizer = { componentSha256: selectedDigest, callerLine: projectionWitness(caller, !switched) };
    }
    const key = JSON.stringify([at, target, binary, selectedDigest, snapshot]);
    if (!references.has(key)) {
      const clean = withCleanState(at, cacheHome, path.join(root, "oracle"), () => measureBuild(args),
        env.FLICK_STORE, fixture.sourcePackage);
      references.set(key, clean.observation);
    }
    assert.deepEqual(measured.observation, references.get(key), name + " " + label + " differs from the clean build");
    // Paths in arbitrary diagnostic text remain intact during comparison. The
    // published record uses a stable anchor for this temporary directory.
    const normalized = JSON.parse(JSON.stringify(measured).replaceAll(JSON.stringify(root).slice(1, -1), "<workload>"));
    steps.push({ label, target, ...normalized, disk, cleanMatch: true });
    return measured;
  }

  const cold = run("cold", fixture.before);
  const warm = run("warm", fixture.before);
  switch (name) {
    case "noop":
      assert.equal(warm.counts.buildCacheHits, 1, "an unchanged application restores its artifacts");
      break;
    case "target-switch":
      run("switch-target", fixture.before, "go");
      break;
    case "optimizer-switch": {
      const changed = run("switch-optimizer", fixture.before);
      assert.equal(changed.counts.buildCacheHits, 0, "a changed JS optimizer cannot restore the original build");
      assert.equal(changed.counts.backendEmits, 1);
      break;
    }
    case "separate-copies": {
      const copy = path.join(root, "other-copy");
      writeSnapshot(copy, fixture.before);
      const other = run("other-copy", fixture.before, "go", copy);
      if (other.specializations?.length) {
        const original = cold.specializations.find((row) => row.definition === "Geo.repeat");
        const restored = other.specializations.find((row) => row.definition === "Geo.repeat");
        assert.ok(original && restored, "both projects requested the locked generic");
        assert.match(original.request, /^[0-9a-f]{64}$/);
        assert.equal(restored.request, original.request, "both projects requested a compatible template");
        assert.deepEqual([original.built, original.reused, restored.built, restored.reused], [1, 0, 0, 1]);
      }
      writeSnapshot(copy, fixture.after, fixture.before);
      run("other-copy-edit", fixture.after, "go", copy);
      break;
    }
    case "branch-switch":
      selectBranch("b");
      run("branch-b", fixture.after);
      selectBranch("a");
      run("return-a", fixture.before);
      break;
    case "object-deletion": {
      const cache = path.join(project, ".flick", "cache");
      const entries = readdirSync(cache).filter((file) => /\.(cbor|entry)$/.test(file));
      assert.equal(entries.length, 1, "the only application build entry is the measured one");
      const object = path.join(cache, entries[0]);
      const deletedBytes = statSync(object).size;
      assert.ok(deletedBytes > 0);
      rmSync(object);
      const recovered = run("deleted-object", fixture.before);
      assert.equal(recovered.counts.buildCacheHits, 0);
      assert.equal(recovered.counts.backendEmits, 1);
      assert.ok(existsSync(object), "a successful rebuild republished the missing entry");
      steps.at(-1).deletedBuildEntryBytes = deletedBytes;
      break;
    }
    default:
      writeSnapshot(project, fixture.after, fixture.before);
      run("edit", fixture.after);
  }
  return { name, steps };
}
