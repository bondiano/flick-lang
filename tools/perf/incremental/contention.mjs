import assert from "node:assert/strict";
import { readdirSync, rmSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { makeFixture } from "./fixtures.mjs";
import { measureBuild, startBuild } from "./measure-build.mjs";
import { linkRuntime, withCleanState, writeSnapshot } from "./projects.mjs";

const checkout = fileURLToPath(new URL("../../../", import.meta.url));

/** Compare two fresh processes sharing Flick's cold caches on the same pair of source trees. */
export async function runContentionCase({ binary, root }) {
  assert.deepEqual(readdirSync(root), [], "contention needs its own empty directory");
  const env = { ...process.env, XDG_CACHE_HOME: path.join(root, "cache"), FLICK_STORE: path.join(root, "packages"),
    FLICK_STD_PATH: process.env.FLICK_STD_PATH || path.join(checkout, "packages", "std"),
    FLICK_WASMTIME_CACHE_DIR: process.env.FLICK_WASMTIME_CACHE_DIR || path.join(root, "wasmtime") };
  delete env.FLICK_PACKAGE_CACHE_POLICY;
  linkRuntime(root, process.env.FLICK_RUNTIME_PATH || path.join(checkout, "runtime"));
  const fixture = makeFixture("body");
  const projects = ["a", "b"].map((copy) => {
    const project = path.join(root, copy);
    writeSnapshot(project, fixture.before);
    return { project, binary, target: "js", env, expected: fixture.expectedBefore };
  });
  // Independent builds also warm the external Wasmtime code cache equally for
  // both schedules. All mutable Flick state disappears at the end of each oracle.
  const clean = projects.map((options) => withCleanState(options.project, env.XDG_CACHE_HOME,
    path.join(root, "oracle"), () => measureBuild(options).observation, env.FLICK_STORE));

  const steps = [];
  for (const label of ["serial", "concurrent"]) {
    if (label === "concurrent") {
      const mutable = projects.flatMap(({ project }) => [path.join(project, ".flick"), path.join(project, "dist")]);
      for (const dir of [...mutable, env.FLICK_STORE, env.XDG_CACHE_HOME]) rmSync(dir, { recursive: true, force: true });
    }
    const start = performance.now();
    const results = [];
    if (label === "serial") {
      for (const options of projects) results.push(await startBuild(options));
    } else {
      const builds = await Promise.allSettled(projects.map(startBuild));
      for (const build of builds) {
        if (build.status === "rejected") throw build.reason;
        results.push(build.value);
      }
    }
    const wallMs = performance.now() - start;
    const processes = projects.map((options, i) => {
      const { observation, counts, peakRssBytes, wallMs: processMs } = measureBuild(options, results[i]);
      assert.deepEqual(observation, clean[i], label + " process " + (i + 1) + " differs from clean");
      return { project: path.basename(options.project), wallMs: processMs, peakRssBytes, counts, observation };
    });
    steps.push({ label, target: "js", wallMs, processes, cleanMatch: true });
  }
  return { name: "contention", steps };
}
