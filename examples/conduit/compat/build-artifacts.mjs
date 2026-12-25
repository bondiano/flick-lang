#!/usr/bin/env node
// Builds completely isolated, immutable Conduit release artifacts (Go server
// binary, Vite-built browser client, OpenAPI 3.1 contract, and SHA-256
// manifest) in a temporary staging directory, then deletes staging sources so
// no mixed pair can ever rebuild either side against another revision.
//
// Usage:
//   node examples/conduit/compat/build-artifacts.mjs \
//     [--out-dir examples/conduit/.compat-artifacts] \
//     [--flick target/e2e/flick] \
//     [--releases v1,v2-breaking,v2-bridge,v2-client,v2.1-bridge]
import { spawnSync } from "node:child_process";
import {
  chmodSync,
  cpSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  realpathSync,
  rmSync,
  statSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join, relative, resolve } from "node:path";
import process from "node:process";
import { fileURLToPath } from "node:url";

import {
  CLIENT_NODE_MODULES,
  collectRelativeFiles,
  CONDUIT_DIR,
  DEFAULT_ARTIFACTS_DIR,
  hashFile,
  MATRIX_PAIRS,
  REPO_ROOT,
  resolveFlickBin,
  resolveStdPath,
  SCENARIO_INPUTS,
  sha256,
} from "./common.mjs";
import { DEFAULT_RELEASE_IDS, RELEASE_SPECS } from "./transforms.mjs";

export { DEFAULT_RELEASE_IDS, RELEASE_SPECS };

const SKIP_COPY_NAMES = new Set([
  "dist",
  ".flick",
  "node_modules",
  "test-results",
  "playwright-report",
  ".compat-artifacts",
  "vendor",
]);

function runChecked(cmd, args, { cwd, env, label }) {
  const res = spawnSync(cmd, args, {
    cwd,
    env,
    encoding: "utf8",
    maxBuffer: 32 << 20,
  });
  if (res.error) {
    throw new Error(`${label} failed to spawn (${cmd}): ${res.error.message}`);
  }
  if (res.status !== 0) {
    throw new Error(`${label} failed (exit ${res.status}):\n${res.stderr || ""}\n${res.stdout || ""}`);
  }
  return res.stdout.trim();
}

function readVersion(cmd, args, env = process.env) {
  const res = spawnSync(cmd, args, { encoding: "utf8", env });
  if (res.error || res.status !== 0) {
    return null;
  }
  return (res.stdout || res.stderr || "").trim().split(/\r?\n/)[0] ?? null;
}

function readGitMetadata() {
  const rev = spawnSync("git", ["rev-parse", "HEAD"], { cwd: REPO_ROOT, encoding: "utf8" });
  const status = spawnSync("git", ["status", "--porcelain"], { cwd: REPO_ROOT, encoding: "utf8" });
  return {
    gitRevision: rev.status === 0 ? rev.stdout.trim() : null,
    gitDirty: status.status === 0 ? status.stdout.trim().length > 0 : null,
  };
}

/** Copy Conduit workspace sources cleanly into `stageDir`, excluding build artifacts and node_modules. */
function copyConduitSources(stageDir) {
  mkdirSync(stageDir, { recursive: true });
  cpSync(join(CONDUIT_DIR, "flick.toml"), join(stageDir, "flick.toml"));
  for (const pkg of ["contract", "server", "client"]) {
    const srcPkg = join(CONDUIT_DIR, pkg);
    const dstPkg = join(stageDir, pkg);
    cpSync(srcPkg, dstPkg, {
      recursive: true,
      filter: (srcPath) => {
        const name = srcPath.slice(srcPath.lastIndexOf("/") + 1);
        if (SKIP_COPY_NAMES.has(name)) return false;
        if (name.endsWith(".d.fl.ts")) return false;
        return true;
      },
    });
  }
}

/**
 * Populate an isolated `node_modules/` directory inside the staged client using
 * resolved symlinks to `examples/conduit/client/node_modules`, keeping Vite and
 * `flickVite` cache directories strictly inside staging (zero writes to repo).
 */
function linkClientNodeModules(stagedClientDir) {
  if (!existsSync(CLIENT_NODE_MODULES)) {
    throw new Error(`Missing Conduit client dependencies at ${CLIENT_NODE_MODULES}; run \`pnpm install\``);
  }
  const dstNodeModules = join(stagedClientDir, "node_modules");
  mkdirSync(dstNodeModules, { recursive: true });
  for (const entry of readdirSync(CLIENT_NODE_MODULES, { withFileTypes: true })) {
    if (entry.name === ".vite" || entry.name === ".cache") continue;
    const srcEntry = join(CLIENT_NODE_MODULES, entry.name);
    const dstEntry = join(dstNodeModules, entry.name);
    if (entry.name.startsWith("@") && entry.isDirectory()) {
      mkdirSync(dstEntry, { recursive: true });
      for (const scoped of readdirSync(srcEntry, { withFileTypes: true })) {
        const scopedSrc = join(srcEntry, scoped.name);
        const scopedDst = join(dstEntry, scoped.name);
        symlinkSync(realpathSync(scopedSrc), scopedDst);
      }
    } else if (entry.name === ".bin") {
      symlinkSync(srcEntry, dstEntry);
    } else {
      symlinkSync(realpathSync(srcEntry), dstEntry);
    }
  }
}

/** Compute deterministic SHA-256 digest over all source files in a Conduit workspace copy. */
function computeWorkspaceSourceDigest(workspaceDir) {
  const files = collectRelativeFiles(workspaceDir, { skipDirs: SKIP_COPY_NAMES }).filter(
    (rel) => !rel.endsWith(".d.fl.ts"),
  );
  const lines = files.map((rel) => `${rel}\0${hashFile(join(workspaceDir, rel)).sha256}\n`);
  return sha256(lines.join(""));
}

/** Build one isolated release inside `stagingRoot/<id>` and copy immutable artifacts to `outDir/releases/<id>`. */
function buildSingleRelease(spec, { stagingRoot, outDir, flickBin, stdPath }) {
  // Preserve the server's relative source dependency and hash the exact
  // framework sources compiled into each isolated release.
  const releaseRoot = join(stagingRoot, spec.id);
  const stageDir = join(releaseRoot, "examples/conduit");
  copyConduitSources(stageDir);
  for (const file of ["flick.toml", "src"]) {
    cpSync(join(REPO_ROOT, "packages/void-app", file), join(releaseRoot, "packages/void-app", file), { recursive: true });
  }
  spec.transform(stageDir);
  const sourceDigest = computeWorkspaceSourceDigest(releaseRoot);

  const buildEnv = {
    ...process.env,
    FLICK_BIN: flickBin,
    FLICK_STD_PATH: stdPath,
    NO_COLOR: "1",
  };
  delete buildEnv.FORCE_COLOR;

  // 1. Compile Go server binary against this release's isolated contract.
  runChecked(flickBin, ["build", "--package", "server"], {
    cwd: stageDir,
    env: buildEnv,
    label: `[${spec.id}] flick build --package server`,
  });

  // 2. Export strict OpenAPI 3.1 contract from this release's isolated server.
  const stagedServerDir = join(stageDir, "server");
  const relOpenApiOut = ".flick/compat-openapi.json";
  mkdirSync(join(stagedServerDir, ".flick"), { recursive: true });
  runChecked(
    flickBin,
    ["schema", "export", "Conduit.Server.Routes.api", "--target", "openapi-3.1", "--out", relOpenApiOut],
    {
      cwd: stagedServerDir,
      env: buildEnv,
      label: `[${spec.id}] flick schema export`,
    },
  );

  // 3. Vite-build the browser client against this release's isolated contract.
  const stagedClientDir = join(stageDir, "client");
  linkClientNodeModules(stagedClientDir);
  const viteBin = join(CLIENT_NODE_MODULES, ".bin/vite");
  runChecked(viteBin, ["build"], {
    cwd: stagedClientDir,
    env: buildEnv,
    label: `[${spec.id}] vite build`,
  });

  // 4. Copy immutable build artifacts into outDir/releases/<id>/.
  const releaseOutDir = join(outDir, "releases", spec.id);
  const serverDistDir = join(releaseOutDir, "server/dist");
  const clientDistDir = join(releaseOutDir, "client/dist");
  mkdirSync(serverDistDir, { recursive: true });

  const serverBinDest = join(serverDistDir, "flick-main");
  cpSync(join(stagedServerDir, "dist/flick-main"), serverBinDest);
  chmodSync(serverBinDest, 0o755);

  const openApiDest = join(releaseOutDir, "openapi.json");
  cpSync(join(stagedServerDir, relOpenApiOut), openApiDest);

  cpSync(join(stagedClientDir, "dist"), clientDistDir, { recursive: true });

  // 5. Digest every emitted artifact for the manifest.
  const serverHash = hashFile(serverBinDest);
  const openApiHash = hashFile(openApiDest);
  const clientAssetRels = collectRelativeFiles(clientDistDir);
  if (clientAssetRels.length === 0) {
    throw new Error(`[${spec.id}] Vite build produced no assets in ${clientDistDir}`);
  }
  const clientAssets = clientAssetRels.map((rel) => {
    const abs = join(clientDistDir, rel);
    const { sha256: digest, bytes } = hashFile(abs);
    return {
      path: relative(outDir, abs).replaceAll("\\", "/"),
      sha256: digest,
      bytes,
    };
  });

  return {
    id: spec.id,
    description: spec.description,
    apiVersion: spec.apiVersion,
    contractKind: spec.contractKind,
    tagsRoute: spec.tagsRoute,
    tagsField: spec.tagsField,
    sourceDigest,
    serverBinary: {
      path: relative(outDir, serverBinDest).replaceAll("\\", "/"),
      sha256: serverHash.sha256,
      bytes: serverHash.bytes,
    },
    openapi: {
      path: relative(outDir, openApiDest).replaceAll("\\", "/"),
      sha256: openApiHash.sha256,
      bytes: openApiHash.bytes,
    },
    clientDir: relative(outDir, clientDistDir).replaceAll("\\", "/"),
    clientAssets,
  };
}

/** Build all requested immutable Conduit releases and write `manifest.json`. */
export function buildArtifacts({
  outDir = DEFAULT_ARTIFACTS_DIR,
  flickBin = resolveFlickBin(),
  stdPath = resolveStdPath(),
  releaseIds = DEFAULT_RELEASE_IDS,
  oasdiffBin = process.env.OASDIFF_BIN ?? "oasdiff",
  quiet = false,
} = {}) {
  const resolvedOutDir = resolve(outDir);
  const resolvedFlick = resolveFlickBin(flickBin);
  const resolvedStd = resolve(stdPath);

  for (const id of releaseIds) {
    if (!Object.prototype.hasOwnProperty.call(RELEASE_SPECS, id)) {
      throw new Error(`Unknown release id "${id}". Expected one of: ${DEFAULT_RELEASE_IDS.join(", ")}`);
    }
  }

  mkdirSync(resolvedOutDir, { recursive: true });
  rmSync(join(resolvedOutDir, "releases"), { recursive: true, force: true });
  rmSync(join(resolvedOutDir, "manifest.json"), { force: true });

  const stagingRoot = mkdtempSync(join(tmpdir(), "conduit-compat-staging-"));
  const baseSourceDigest = computeWorkspaceSourceDigest(CONDUIT_DIR);
  const releases = {};

  try {
    for (const id of releaseIds) {
      const spec = RELEASE_SPECS[id];
      if (!quiet) console.log(`[build-artifacts] building ${id} (${spec.description})...`);
      releases[id] = buildSingleRelease(spec, {
        stagingRoot,
        outDir: resolvedOutDir,
        flickBin: resolvedFlick,
        stdPath: resolvedStd,
      });
    }
  } finally {
    // Delete all staged sources before returning so no mixed pair can ever
    // rebuild either side against another revision.
    rmSync(stagingRoot, { recursive: true, force: true });
  }

  // Sanity-check that intentionally incompatible releases actually differ on disk.
  if (releases.v1 && releases["v2-breaking"]) {
    if (releases.v1.openapi.sha256 === releases["v2-breaking"].openapi.sha256) {
      throw new Error("Expected v1 and v2-breaking OpenAPI digests to differ");
    }
    if (releases.v1.serverBinary.sha256 === releases["v2-breaking"].serverBinary.sha256) {
      throw new Error("Expected v1 and v2-breaking server binaries to differ");
    }
    const v1ClientKey = releases.v1.clientAssets.map((a) => a.sha256).join(",");
    const v2ClientKey = releases["v2-breaking"].clientAssets.map((a) => a.sha256).join(",");
    if (v1ClientKey === v2ClientKey) {
      throw new Error("Expected v1 and v2-breaking browser client bundles to differ");
    }
  }

  const { gitRevision, gitDirty } = readGitMetadata();
  const flickBinarySha = existsSync(resolvedFlick) && statSync(resolvedFlick).isFile()
    ? hashFile(resolvedFlick).sha256
    : null;

  const manifest = {
    schemaVersion: 1,
    generatedAt: new Date().toISOString(),
    gitRevision,
    gitDirty,
    baseSourceDigest,
    stagingDeleted: true,
    tools: {
      flick: {
        version: readVersion(resolvedFlick, ["--version"]),
        binarySha256: flickBinarySha,
      },
      go: readVersion("go", ["version"]),
      node: process.version,
      oasdiff: readVersion(oasdiffBin, ["--version"]),
    },
    scenarioInputs: {
      ...SCENARIO_INPUTS,
      pairs: MATRIX_PAIRS,
    },
    releases,
  };

  const manifestPath = join(resolvedOutDir, "manifest.json");
  writeFileSync(manifestPath, `${JSON.stringify(manifest, null, 2)}\n`);
  if (!quiet) {
    console.log(`[build-artifacts] wrote ${manifestPath} (${Object.keys(releases).length} immutable releases; staging deleted)`);
  }
  return { outDir: resolvedOutDir, manifestPath, manifest };
}

function parseArgs(argv) {
  const opts = {
    outDir: DEFAULT_ARTIFACTS_DIR,
    flickBin: null,
    releaseIds: DEFAULT_RELEASE_IDS,
  };
  for (let i = 0; i < argv.length; i++) {
    const flag = argv[i];
    const next = () => {
      if (i + 1 >= argv.length) throw new Error(`Missing value for ${flag}`);
      return argv[++i];
    };
    switch (flag) {
      case "--out-dir":
        opts.outDir = next();
        break;
      case "--flick":
        opts.flickBin = next();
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
    buildArtifacts(opts);
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exit(1);
  }
}
