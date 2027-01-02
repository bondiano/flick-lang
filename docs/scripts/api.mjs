// Generates the site's structured API catalog (`docs/.generated/api.json`) and
// compact symbol/type-signature search index (`docs/.generated/api-search.json`)
// directly from `flick doc --std --format json`.
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { buildSearchIndex, MANIFEST_PACKAGES } from "./api-meta.mjs";
import { resolveFlickBinary } from "../examples-compiler.mjs";

const repo = fileURLToPath(new URL("../../", import.meta.url));

/** Stable routes for handwritten Starlight pages and any generated Markdown. */
export const contentId = ({ entry, data }) =>
  String(
    data.slug ??
      entry
        .replace(/^(?:src\/content\/docs|\.generated)\//, "")
        .replace(/\.(?:md|mdx|markdown|mdown|mkdn|mkd|mdwn)$/, "")
        .toLowerCase()
        .replace(/\/index$/, ""),
  );

export function generateApi(binary = resolveFlickBinary()) {
  const docs = path.join(repo, "docs");
  const stage = mkdtempSync(path.join(docs, ".api-stage-"));
  try {
    const raw = path.join(stage, "raw");
    const projectManifest = path.join(stage, "flick.toml");
    const deps = MANIFEST_PACKAGES.map(
      (name) => `${name} = { path = ${JSON.stringify(path.join(repo, "packages", name))} }`,
    ).join("\n");
    writeFileSync(
      path.join(stage, "package.json"),
      JSON.stringify(
        {
          name: "flick-std-doc-stage",
          private: true,
          type: "module",
          dependencies: {
            "@flick-lang/runtime": "workspace:*",
            "@flick-lang/effect-ts": "workspace:*",
          },
        },
        null,
        2,
      ),
    );
    writeFileSync(
      projectManifest,
      `schema-version = 1\n\n[project]\nkind = "lib"\nsource-dir = ".empty"\n\n[dependencies]\n${deps}\n`,
    );
    const revision = execFileSync("git", ["rev-parse", "HEAD"], { cwd: repo, encoding: "utf8" }).trim();
    const args = [
      "doc",
      "--std",
      "--format",
      "json",
      "--project",
      projectManifest,
      "--out-dir",
      raw,
      "--source-base-url",
      `https://github.com/bondiano/flick-lang/blob/${revision}`,
    ];
    if (process.env.FLICK_SKIP_API_EXAMPLES !== "1") {
      const cacheFile = path.join(docs, "node_modules/.cache/flick-doc-examples-check.json");
      args.push("--check-examples", "--examples-cache", cacheFile);
    }
    args.push("--check-coverage", "--coverage-package", "core", "--coverage-package", "std");
    execFileSync(binary, args, {
      cwd: repo,
      stdio: "inherit",
      env: { ...process.env, FLICK_STD_PATH: path.join(repo, "packages/std") },
    });

    const apiJsonPath = path.join(raw, "api.json");
    const rawJson = readFileSync(apiJsonPath, "utf8");
    const catalog = JSON.parse(rawJson);
    if (!Array.isArray(catalog.modules) || catalog.modules.length === 0) {
      throw new Error("flick doc produced no standard library modules");
    }

    const searchIndex = buildSearchIndex(catalog);
    const ready = path.join(stage, "ready");
    mkdirSync(ready, { recursive: true });
    writeFileSync(path.join(ready, "api.json"), rawJson);
    writeFileSync(path.join(ready, "api-search.json"), JSON.stringify(searchIndex));

    const destination = path.join(docs, ".generated");
    rmSync(destination, { recursive: true, force: true });
    renameSync(ready, destination);
  } finally {
    rmSync(stage, { recursive: true, force: true });
  }
}

if (import.meta.main) generateApi();
