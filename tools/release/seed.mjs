// Builds the release `seed/` directory containing official standard library
// packages and `seed.json` with canonical tree hashes matching Rust's
// `flick::fetch::seed::strict_tree_hash` / `download::tree_hash`. With the
// released binary it also holds what that binary saves of the built-in
// modules, so its first run does not check them.
//
// Usage:
//   node tools/release/seed.mjs --out <dir> [--packages-dir <packages>] [--flick <binary>]

import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

export const OFFICIAL_REPOSITORY = "https://github.com/bondiano/flick-lang";
export const OFFICIAL_PACKAGES = [
  "std",
  "stream",
  "process",
  "ui",
  "machine",
  "http",
  "rpc",
  "observability",
  "cli",
  "js",
  "vm-host",
];

/** Parses `[package] version = "..."` from a `flick.toml` string. */
export function parsePackageVersion(tomlText, sourceLabel = "flick.toml") {
  let inPackage = false;
  for (const rawLine of tomlText.split(/\r?\n/)) {
    const line = rawLine.trim();
    if (line.startsWith("[")) {
      inPackage = line === "[package]";
      continue;
    }
    if (!inPackage) continue;
    const eq = line.indexOf("=");
    if (eq === -1) continue;
    const key = line.slice(0, eq).trim();
    if (key !== "version") continue;
    const value = line.slice(eq + 1).split("#")[0].trim();
    if (value.startsWith('"') && value.endsWith('"') && value.length >= 2) {
      return value.slice(1, -1);
    }
  }
  throw new Error(`missing [package] version in ${sourceLabel}`);
}

/**
 * Recursively copies a package directory while skipping local build caches
 * (`.flick`, `dist`, `node_modules`) and refusing symlinks.
 */
function copyPackageTree(srcDir, dstDir) {
  fs.mkdirSync(dstDir, { recursive: true });
  for (const entry of fs.readdirSync(srcDir)) {
    if (entry === ".flick" || entry === "dist" || entry === "node_modules") {
      continue;
    }
    const srcPath = path.join(srcDir, entry);
    const dstPath = path.join(dstDir, entry);
    const stat = fs.lstatSync(srcPath);
    if (stat.isSymbolicLink()) {
      throw new Error(`refusing symlink in official package: ${srcPath}`);
    }
    if (stat.isDirectory()) {
      copyPackageTree(srcPath, dstPath);
    } else if (stat.isFile()) {
      fs.copyFileSync(srcPath, dstPath);
    } else {
      throw new Error(`refusing non-regular file in official package: ${srcPath}`);
    }
  }
}

/**
 * Computes the canonical SHA-256 tree hash of `rootDir` matching Rust's
 * `download::tree_hash` / `seed::strict_tree_hash` (UTF-8 byte-sorted relative
 * paths joined by `/`, each followed by 0x00, u64 little-endian byte length,
 * and raw file bytes).
 */
export function treeHash(rootDir, prefix = "") {
  const files = [];
  const walk = (dir, relBase) => {
    for (const entry of fs.readdirSync(dir)) {
      const full = path.join(dir, entry);
      const stat = fs.lstatSync(full);
      if (stat.isSymbolicLink()) {
        throw new Error(`refusing symlink while hashing: ${full}`);
      }
      const rel = relBase === "" ? entry : `${relBase}/${entry}`;
      if (stat.isDirectory()) {
        walk(full, rel);
      } else if (stat.isFile()) {
        files.push({ rel, full });
      } else {
        throw new Error(`refusing non-regular entry while hashing: ${full}`);
      }
    }
  };
  walk(rootDir, prefix);
  files.sort((a, b) => Buffer.compare(Buffer.from(a.rel, "utf8"), Buffer.from(b.rel, "utf8")));

  const hash = createHash("sha256");
  const zero = Buffer.from([0]);
  const lenBuf = Buffer.alloc(8);
  for (const { rel, full } of files) {
    const bytes = fs.readFileSync(full);
    hash.update(Buffer.from(rel, "utf8"));
    hash.update(zero);
    lenBuf.writeBigUInt64LE(BigInt(bytes.length), 0);
    hash.update(lenBuf);
    hash.update(bytes);
  }
  return hash.digest("hex");
}

/**
 * Populates `outDir` with `packages/<name>/...` and `seed.json`.
 */
export function buildSeed({ packagesDir, outDir, packages = OFFICIAL_PACKAGES }) {
  fs.rmSync(outDir, { recursive: true, force: true });
  fs.mkdirSync(path.join(outDir, "packages"), { recursive: true });

  const entries = [];
  for (const name of packages) {
    const srcPkg = path.join(packagesDir, name);
    const manifestPath = path.join(srcPkg, "flick.toml");
    const manifestText = fs.readFileSync(manifestPath, "utf8");
    const version = parsePackageVersion(manifestText, manifestPath);
    const dstPkg = path.join(outDir, "packages", name);
    copyPackageTree(srcPkg, dstPkg);
    const hash = treeHash(dstPkg, `packages/${name}`);
    entries.push({
      name,
      version,
      source: `git+${OFFICIAL_REPOSITORY}?tag=std-v${version}&subdir=packages/${name}`,
      tree_hash: hash,
    });
  }

  const manifest = {
    version: 1,
    packages: entries,
  };
  fs.writeFileSync(path.join(outDir, "seed.json"), `${JSON.stringify(manifest, null, 2)}\n`);
  return manifest;
}

/** Adds the built-in modules as `flick` saves them, checked from the package `std`. */
export function seedBuiltins({ flick, seedDir, std = path.join(seedDir, "packages/std") }) {
  const work = fs.mkdtempSync(path.join(tmpdir(), "flick-seed-"));
  try {
    execFileSync(flick, ["prepare-builtins", "--seed", path.join(seedDir, "builtins")], {
      cwd: work,
      stdio: "inherit",
      env: { ...process.env, XDG_CACHE_HOME: path.join(work, "cache"), FLICK_STD_PATH: std },
    });
  } finally {
    fs.rmSync(work, { recursive: true, force: true });
  }
}

function main(argv) {
  const repoRoot = fileURLToPath(new URL("../../", import.meta.url));
  let outDir = "";
  let flick = "";
  let packagesDir = path.join(repoRoot, "packages");
  for (let i = 0; i < argv.length; i += 1) {
    if (argv[i] === "--out" && argv[i + 1]) {
      outDir = path.resolve(argv[i + 1]);
      i += 1;
    } else if (argv[i] === "--packages-dir" && argv[i + 1]) {
      packagesDir = path.resolve(argv[i + 1]);
      i += 1;
    } else if (argv[i] === "--flick" && argv[i + 1]) {
      flick = path.resolve(argv[i + 1]);
      i += 1;
    } else {
      throw new Error(`unexpected argument: ${argv[i]}`);
    }
  }
  if (!outDir) {
    throw new Error("usage: node tools/release/seed.mjs --out <dir> [--packages-dir <dir>] [--flick <binary>]");
  }
  const manifest = buildSeed({ packagesDir, outDir });
  if (flick) seedBuiltins({ flick, seedDir: outDir });
  console.log(`Seeded ${manifest.packages.length} official packages into ${outDir}`);
}

const invoked =
  process.argv[1] !== undefined && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);
if (invoked) {
  main(process.argv.slice(2));
}
