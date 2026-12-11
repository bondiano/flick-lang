#!/usr/bin/env node
// Re-hashes every immutable server binary, browser client asset, and OpenAPI
// document against `manifest.json`, failing immediately on any missing, extra,
// or modified file before any compatibility test pair executes.
//
// Usage:
//   node examples/conduit/compat/verify-manifest.mjs \
//     [--artifacts-dir examples/conduit/.compat-artifacts] \
//     [--releases v1,v2-breaking]
import { existsSync, readFileSync, statSync } from "node:fs";
import { join, relative, resolve } from "node:path";
import process from "node:process";
import { fileURLToPath } from "node:url";

import { collectRelativeFiles, DEFAULT_ARTIFACTS_DIR, hashFile } from "./common.mjs";

function verifyFileEntry(baseDir, entry, label, failures) {
  if (!entry || typeof entry.path !== "string" || typeof entry.sha256 !== "string") {
    failures.push(`${label}: malformed manifest entry`);
    return;
  }
  const abs = join(baseDir, entry.path);
  if (!existsSync(abs)) {
    failures.push(`${label}: missing file ${entry.path}`);
    return;
  }
  if (!statSync(abs).isFile()) {
    failures.push(`${label}: not a regular file ${entry.path}`);
    return;
  }
  const actual = hashFile(abs);
  if (typeof entry.bytes === "number" && actual.bytes !== entry.bytes) {
    failures.push(`${label} (${entry.path}): size mismatch expected=${entry.bytes} actual=${actual.bytes}`);
  }
  if (actual.sha256 !== entry.sha256) {
    failures.push(`${label} (${entry.path}): sha256 mismatch expected=${entry.sha256} actual=${actual.sha256}`);
  }
}

/**
 * Verify immutable artifacts in `artifactsDir` against `manifest.json`.
 * Throws an Error listing every mismatch if verification fails.
 */
export function verifyManifest({
  artifactsDir = DEFAULT_ARTIFACTS_DIR,
  releaseIds = null,
} = {}) {
  const resolvedDir = resolve(artifactsDir);
  const manifestPath = join(resolvedDir, "manifest.json");
  if (!existsSync(manifestPath)) {
    throw new Error(`Manifest not found: ${manifestPath}`);
  }

  let manifest;
  try {
    manifest = JSON.parse(readFileSync(manifestPath, "utf8"));
  } catch (error) {
    throw new Error(`Failed to parse manifest ${manifestPath}: ${error instanceof Error ? error.message : String(error)}`);
  }

  if (manifest.schemaVersion !== 1 || !manifest.releases || typeof manifest.releases !== "object") {
    throw new Error(`Invalid manifest schema in ${manifestPath}`);
  }

  const targetIds = releaseIds ?? Object.keys(manifest.releases);
  if (targetIds.length === 0) {
    throw new Error(`Manifest ${manifestPath} lists no releases to verify`);
  }

  const failures = [];
  let checkedFiles = 0;

  for (const id of targetIds) {
    const release = manifest.releases[id];
    if (!release) {
      failures.push(`release "${id}": missing from manifest.json`);
      continue;
    }

    // 1. Server Go binary
    verifyFileEntry(resolvedDir, release.serverBinary, `${id}.serverBinary`, failures);
    checkedFiles += 1;

    // 2. OpenAPI 3.1 contract
    verifyFileEntry(resolvedDir, release.openapi, `${id}.openapi`, failures);
    checkedFiles += 1;
    if (release.openapi?.path) {
      const openApiAbs = join(resolvedDir, release.openapi.path);
      if (existsSync(openApiAbs)) {
        try {
          JSON.parse(readFileSync(openApiAbs, "utf8"));
        } catch (error) {
          failures.push(
            `${id}.openapi (${release.openapi.path}): invalid JSON (${error instanceof Error ? error.message : String(error)})`,
          );
        }
      }
    }

    // 3. Browser client assets (exact set: no missing, modified, or untracked files)
    if (typeof release.clientDir !== "string" || !Array.isArray(release.clientAssets)) {
      failures.push(`${id}.clientAssets: malformed manifest entry`);
      continue;
    }
    const clientDirAbs = join(resolvedDir, release.clientDir);
    if (!existsSync(clientDirAbs) || !statSync(clientDirAbs).isDirectory()) {
      failures.push(`${id}.clientDir: missing directory ${release.clientDir}`);
      continue;
    }

    const expectedPaths = new Set();
    for (const asset of release.clientAssets) {
      verifyFileEntry(resolvedDir, asset, `${id}.clientAsset`, failures);
      if (typeof asset?.path === "string") expectedPaths.add(asset.path);
      checkedFiles += 1;
    }

    const actualClientRels = collectRelativeFiles(clientDirAbs).map((rel) =>
      relative(resolvedDir, join(clientDirAbs, rel)).replaceAll("\\", "/"),
    );
    for (const actualPath of actualClientRels) {
      if (!expectedPaths.has(actualPath)) {
        failures.push(`${id}.clientDir: unexpected untracked asset ${actualPath}`);
      }
    }
  }

  if (failures.length > 0) {
    throw new Error(`Manifest integrity check FAILED (${failures.length} mismatch(es)):\n- ${failures.join("\n- ")}`);
  }

  return {
    ok: true,
    manifestPath,
    manifest,
    verifiedReleases: targetIds,
    checkedFiles,
  };
}

function parseArgs(argv) {
  const opts = {
    artifactsDir: DEFAULT_ARTIFACTS_DIR,
    releaseIds: null,
  };
  for (let i = 0; i < argv.length; i++) {
    const flag = argv[i];
    const next = () => {
      if (i + 1 >= argv.length) throw new Error(`Missing value for ${flag}`);
      return argv[++i];
    };
    switch (flag) {
      case "--artifacts-dir":
        opts.artifactsDir = next();
        break;
      case "--releases":
        opts.releaseIds = next()
          .split(",")
          .map((s) => s.trim())
          .filter(Boolean);
        break;
      default:
        throw new Error(`Unknown option: ${flag}`);
    }
  }
  return opts;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const opts = parseArgs(process.argv.slice(2));
    const result = verifyManifest(opts);
    console.log(
      `[verify-manifest] OK: verified ${result.verifiedReleases.join(", ")} (${result.checkedFiles} artifact file(s))`,
    );
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exit(1);
  }
}
