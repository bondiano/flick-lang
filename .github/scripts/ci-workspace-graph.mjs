// Cargo workspace dependency graph parser for changed-scope CI.
// Distinguishes required non-dev dependencies from optional dependencies and
// tracks `default-features = false` so optional features (such as Go codegen
// on `flick-core`) do not fan out into VM or WASM consumers.
import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

export const DEFAULT_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");

export const normalizePath = (p) => p.replaceAll("\\", "/").replace(/^\.\//, "");

/**
 * Parse Cargo workspace members and their intra-workspace dependency edges.
 */
export function loadWorkspaceGraph(repoRoot = DEFAULT_ROOT) {
  const rootManifest = readFileSync(path.join(repoRoot, "Cargo.toml"), "utf8");
  const start = rootManifest.indexOf("members = [");
  if (start < 0) throw new Error("Cargo.toml missing workspace members");
  const end = rootManifest.indexOf("]", start);
  const memberDirs = [...rootManifest.slice(start, end).matchAll(/"([^"]+)"/g)].map((m) =>
    normalizePath(m[1]),
  );

  const dirToCrate = new Map();
  const crateToDir = new Map();
  const rawDeps = new Map();

  for (const dir of memberDirs) {
    const manifestPath = path.join(repoRoot, dir, "Cargo.toml");
    const text = readFileSync(manifestPath, "utf8");
    let section = "";
    let crateName = null;
    const deps = [];

    for (const rawLine of text.split(/\r?\n/)) {
      const line = rawLine.split("#")[0].trim();
      if (!line) continue;
      if (line.startsWith("[")) {
        section = line;
        continue;
      }
      if (section === "[package]" && crateName === null) {
        const m = line.match(/^name\s*=\s*"([^"]+)"/);
        if (m) crateName = m[1];
        continue;
      }
      const isDep =
        section === "[dependencies]" ||
        section === "[build-dependencies]" ||
        /^\[target\.[^\]]+\.(?:dependencies|build-dependencies)\]$/.test(section);
      const isDev =
        section === "[dev-dependencies]" ||
        /^\[target\.[^\]]+\.dev-dependencies\]$/.test(section);
      if (!isDep && !isDev) continue;

      const pathMatch = line.match(/\bpath\s*=\s*"([^"]+)"/);
      if (!pathMatch) continue;
      const targetDir = normalizePath(path.relative(repoRoot, path.resolve(repoRoot, dir, pathMatch[1])));
      deps.push({
        targetDir,
        dev: isDev,
        optional: /\boptional\s*=\s*true\b/.test(line),
        defaultFeaturesFalse: /\bdefault-features\s*=\s*false\b/.test(line),
      });
    }

    if (!crateName) throw new Error(`missing [package] name in ${dir}/Cargo.toml`);
    dirToCrate.set(dir, crateName);
    crateToDir.set(crateName, dir);
    rawDeps.set(crateName, deps);
  }

  const revDeps = new Map([...crateToDir.keys()].map((name) => [name, []]));
  for (const [consumer, deps] of rawDeps) {
    for (const dep of deps) {
      const provider = dirToCrate.get(dep.targetDir);
      if (!provider) continue;
      revDeps.get(provider).push({
        consumer,
        dev: dep.dev,
        optional: dep.optional,
        defaultFeaturesFalse: dep.defaultFeaturesFalse,
      });
    }
  }

  // Longest prefix first so nested crates (e.g. flick-plugin/macros) match before parents.
  const sortedMemberDirs = [...memberDirs].sort((a, b) => b.length - a.length);

  return { memberDirs: sortedMemberDirs, dirToCrate, crateToDir, revDeps };
}

/** Match a repo-relative path to its owning workspace crate name, or null. */
export function crateForFile(file, graph) {
  const norm = normalizePath(file);
  for (const dir of graph.memberDirs) {
    if (norm === dir || norm.startsWith(`${dir}/`)) {
      return graph.dirToCrate.get(dir);
    }
  }
  return null;
}

/**
 * Compute transitive affected crates from changed crates.
 * Seeds with `defaultFeatureOnly: true` only cross into consumers that keep
 * the provider's default features enabled.
 */
export function affectedCrates(seeds, graph) {
  const state = new Map();
  const queue = [];

  const enqueue = (crate, mode) => {
    if (!graph.crateToDir.has(crate)) return;
    const prev = state.get(crate);
    if (prev === "all") return;
    if (prev === "defaultOnly" && mode === "defaultOnly") return;
    state.set(crate, mode);
    queue.push({ crate, mode });
  };

  for (const seed of seeds) {
    if (typeof seed === "string") enqueue(seed, "all");
    else enqueue(seed.crate, seed.defaultFeatureOnly ? "defaultOnly" : "all");
  }

  while (queue.length > 0) {
    const { crate, mode } = queue.shift();
    for (const edge of graph.revDeps.get(crate) ?? []) {
      if (edge.dev) continue;
      if (mode === "defaultOnly" && edge.defaultFeaturesFalse) continue;
      const nextMode = edge.optional || mode === "defaultOnly" ? "defaultOnly" : "all";
      enqueue(edge.consumer, nextMode);
    }
  }

  return new Set(state.keys());
}
