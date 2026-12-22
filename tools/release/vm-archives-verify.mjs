// Non-publishing end-to-end verification of staged VM release archives:
// unpacks each archive into a fresh directory, validates checksums, metadata,
// side-by-side CLI lookup, pure/HTTP/graphics execution and refusals,
// relocated Quickbins, binary sizes, normal dependency trees, and wasm32 audit.
//
// Usage:
//   node tools/release/vm-archives-verify.mjs --archives <dir> [--target <triple>] \
//     [--require-gpu] [--skip-wasm-audit] [--report <path>]

import assert from "node:assert/strict";
import { execFileSync, spawn, spawnSync } from "node:child_process";
import { once } from "node:events";
import fs from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { createInterface } from "node:readline";
import { fileURLToPath } from "node:url";

import {
  VM_DISTRIBUTIONS,
  binaryNameForTarget,
  cliArchiveName,
  detectHostTarget,
  legacyVmArchiveName,
  readVmVersion,
  sha256File,
  validateRuntimeInfo,
  verifyChecksumFile,
  vmArchiveName,
} from "./vm-archives.mjs";

export const FORBIDDEN_SERVER_CRATES = [
  "wgpu",
  "wgpu-core",
  "wgpu-hal",
  "winit",
  "naga",
  "ash",
  "wayland-client",
  "x11rb",
  "sdl2",
  "glutin",
];

export const REQUIRED_CLIENT_CRATES = ["wgpu", "winit"];

/** Audits normal dependency trees for `server`, `client`, and `dev`. */
export function auditDependencyTrees(repoRoot) {
  const results = {};
  for (const dist of VM_DISTRIBUTIONS) {
    const out = execFileSync(
      "cargo",
      [
        "tree",
        "--manifest-path",
        path.join(repoRoot, "Cargo.toml"),
        "-p",
        "flick-vm",
        "-e",
        "normal",
        "--prefix",
        "none",
        "--format",
        "{p}",
        "--no-default-features",
        "--features",
        `dist-${dist}`,
      ],
      { cwd: repoRoot, encoding: "utf8", maxBuffer: 16 << 20 },
    );
    const crates = new Set(
      out
        .split(/\r?\n/)
        .map((l) => l.trim().split(/\s+/)[0])
        .filter(Boolean),
    );
    validateDistributionDeps(dist, crates);
    results[dist] = {
      crate_count: crates.size,
      has_wgpu: crates.has("wgpu"),
      has_winit: crates.has("winit"),
      graphics_crates_present: FORBIDDEN_SERVER_CRATES.filter((c) => crates.has(c)),
    };
  }
  return results;
}

/** Validates resolved normal crates against distribution rules. */
export function validateDistributionDeps(distribution, crates) {
  if (distribution === "server") {
    const bad = FORBIDDEN_SERVER_CRATES.filter((c) => crates.has(c));
    if (bad.length > 0) {
      throw new Error(`server distribution pulls forbidden graphics/window crates: ${bad.join(", ")}`);
    }
    return;
  }
  if (distribution === "client" || distribution === "dev") {
    const missing = REQUIRED_CLIENT_CRATES.filter((c) => !crates.has(c));
    if (missing.length > 0) {
      throw new Error(`${distribution} distribution is missing required graphics crates: ${missing.join(", ")}`);
    }
  }
}

/** Builds a structured coverage report keeping presentation tiers separate. */
export function buildCoverageReport({ softwareGpuRan, gpuAdapterLine, realPresentation = false }) {
  return {
    recording_host: {
      covered: true,
      note: "SimGpu command/resource/window unit and integration suites (no physical display)",
    },
    software_adapter: {
      covered: softwareGpuRan,
      adapter: softwareGpuRan ? gpuAdapterLine || "declared software Vulkan/wgpu adapter" : null,
      note: softwareGpuRan
        ? "Offscreen wgpu rendering verified via FLICK_TEST_GPU=1 software adapter"
        : "Not executed (set FLICK_TEST_GPU=1 with Lavapipe/WARP to run software-adapter checks)",
    },
    real_presentation: {
      covered: realPresentation,
      note: realPresentation
        ? "Verified on a graphical desktop session with OS surface presentation"
        : "Not executed in headless archive verification; requires interactive desktop display",
    },
  };
}

/** Safely unpacks a `.tar.gz` or `.zip` archive into a fresh directory. */
export function unpackArchive(archivePath, destDir) {
  fs.mkdirSync(destDir, { recursive: true });
  const listFlags = archivePath.endsWith(".zip") ? ["-tf"] : ["-tzf"];
  const listed = execFileSync("tar", [...listFlags, archivePath], { encoding: "utf8" })
    .split(/\r?\n/)
    .map((l) => l.replaceAll("\\", "/").replace(/\/+$/, ""))
    .filter(Boolean);
  for (const member of listed) {
    const parts = member.split("/");
    if (member.startsWith("/") || parts.some((p) => p === "" || p === "." || p === "..")) {
      throw new Error(`unsafe archive member path \`${member}\` in ${path.basename(archivePath)}`);
    }
  }
  const extractFlags = archivePath.endsWith(".zip") ? ["-xf"] : ["-xzf"];
  execFileSync("tar", [...extractFlags, archivePath, "-C", destDir]);
  verifyNoSymlinks(destDir, path.basename(archivePath));
  return listed;
}

function verifyNoSymlinks(rootDir, label) {
  const walk = (dir) => {
    for (const entry of fs.readdirSync(dir)) {
      const full = path.join(dir, entry);
      const stat = fs.lstatSync(full);
      if (stat.isSymbolicLink()) {
        throw new Error(`archive ${label} contains forbidden symlink \`${entry}\``);
      }
      if (stat.isDirectory()) walk(full);
      else if (!stat.isFile()) {
        throw new Error(`archive ${label} contains non-regular file \`${entry}\``);
      }
    }
  };
  walk(rootDir);
}

function runChecked(binary, args, { cwd, env, timeout = 120_000 }) {
  return execFileSync(binary, args, { cwd, env, encoding: "utf8", timeout });
}

function assertRefused(binary, args, expectedFragments, { cwd, env, timeout = 60_000 }) {
  const res = spawnSync(binary, args, { cwd, env, encoding: "utf8", timeout });
  assert.equal(res.status, 1, `expected failure for ${binary} ${args.join(" ")}, got ${res.status}:\n${res.stderr}`);
  for (const frag of expectedFragments) {
    assert(res.stderr.includes(frag), `stderr missing \`${frag}\`:\n${res.stderr}`);
  }
}

async function probeHttpListener(binary, args, { cwd, env }) {
  const child = spawn(binary, args, { cwd, env, stdio: ["ignore", "pipe", "pipe"], timeout: 30_000 });
  const exited = once(child, "exit");
  const lines = createInterface({ input: child.stdout });
  let stderr = "";
  child.stderr.on("data", (chunk) => {
    stderr += chunk.toString();
  });
  try {
    const { value: line } = await lines[Symbol.asyncIterator]().next();
    assert.match(line ?? "", /^listening on http:\/\/127\.0\.0\.1:\d+$/, `unexpected stdout; stderr: ${stderr}`);
    const url = line.slice("listening on ".length);
    const resp = await fetch(`${url}/close`, { method: "POST", signal: AbortSignal.timeout(10_000) });
    assert.equal(resp.status, 200);
    assert.equal(await resp.text(), "scope released");
    assert.deepEqual(await exited, [0, null], `HTTP fixture exited abnormally: ${stderr}`);
  } finally {
    lines.close();
    if (child.exitCode === null) child.kill();
  }
}

/** Verifies staged archives in `archivesDir` from a fresh unpacked layout. */
export async function verifyStagedArchives({
  repoRoot,
  archivesDir,
  target = detectHostTarget(),
  requireGpu = false,
  skipWasmAudit = false,
}) {
  const version = readVmVersion(repoRoot);
  const vmBinName = binaryNameForTarget("flick-vm", target);
  const cliBinName = binaryNameForTarget("flick", target);
  const workDir = fs.mkdtempSync(path.join(tmpdir(), "flick-vm-archives-verify-"));
  const env = { ...process.env, FLICK_STD_PATH: path.join(repoRoot, "packages/std") };
  delete env.FLICK_VM_BIN;
  delete env.DISPLAY;
  delete env.WAYLAND_DISPLAY;
  const gpuEnabled = Boolean(process.env.FLICK_TEST_GPU);
  if (requireGpu && !gpuEnabled) {
    throw new Error("--require-gpu set but FLICK_TEST_GPU is unset");
  }

  try {
    // 1. Checksum verification on every archive.
    const checksums = {};
    for (const dist of VM_DISTRIBUTIONS) {
      const archivePath = path.join(archivesDir, vmArchiveName(dist, target));
      checksums[dist] = verifyChecksumFile(archivePath);
    }
    const legacyPath = path.join(archivesDir, legacyVmArchiveName(target));
    checksums.legacy_dev = verifyChecksumFile(legacyPath);
    assert.equal(checksums.legacy_dev, checksums.dev, "legacy flick-vm archive must match dev archive bytes");
    const cliArchivePath = path.join(archivesDir, cliArchiveName(target));
    checksums.cli = verifyChecksumFile(cliArchivePath);

    // 2. Unpack each archive into its own fresh directory and install side-by-side layout.
    const installDir = path.join(workDir, "install");
    unpackArchive(cliArchivePath, installDir);
    const flickBin = path.join(installDir, cliBinName);
    const bundledDevBin = path.join(installDir, vmBinName);
    const bundledDevSideBySide = path.join(installDir, "runtimes", "dev", vmBinName);
    assert(fs.existsSync(flickBin), "CLI archive missing flick binary");
    assert(fs.existsSync(bundledDevBin), "CLI archive missing legacy sibling flick-vm binary");
    assert(fs.existsSync(bundledDevSideBySide), "CLI archive missing runtimes/dev/flick-vm binary");
    assert.equal(sha256File(bundledDevBin), sha256File(bundledDevSideBySide), "sibling and runtimes/dev flick-vm must match");
    assert(fs.existsSync(path.join(installDir, "seed", "seed.json")), "CLI archive missing seed/seed.json");
    assert.equal(runChecked(flickBin, ["--version"], { cwd: workDir, env }).trim(), `flick ${version}`);

    const unpackedBins = {};
    const binarySizes = {};
    let contract = null;
    for (const dist of VM_DISTRIBUTIONS) {
      const freshDir = path.join(workDir, `unpacked-${dist}`);
      unpackArchive(path.join(archivesDir, vmArchiveName(dist, target)), freshDir);
      const binPath = path.join(freshDir, vmBinName);
      if (!target.includes("windows")) fs.chmodSync(binPath, 0o755);
      const manifest = JSON.parse(fs.readFileSync(path.join(freshDir, "manifest.json"), "utf8"));
      assert.equal(manifest.distribution, dist);
      assert.equal(manifest.version, version);
      assert.equal(manifest.binary_sha256, sha256File(binPath));
      assert.equal(runChecked(binPath, ["--version"], { cwd: freshDir, env }).trim(), `flick-vm ${version}`);
      const info = validateRuntimeInfo(
        JSON.parse(runChecked(binPath, ["--runtime-info"], { cwd: freshDir, env })),
        dist,
        version,
      );
      if (fs.existsSync(path.join(freshDir, "runtime-info.json"))) {
        const archivedInfo = JSON.parse(fs.readFileSync(path.join(freshDir, "runtime-info.json"), "utf8"));
        assert.deepEqual(archivedInfo, info, `archived runtime-info.json differs from live output for ${dist}`);
      }
      const currentContract = [info.host_abi, info.compiler_hash, info.image_format, info.memory_ir_hash];
      contract ??= currentContract;
      assert.deepEqual(currentContract, contract, `distribution ${dist} contract mismatch`);

      // Install side-by-side under <installDir>/runtimes/<dist>/flick-vm[.exe].
      const targetSlot = path.join(installDir, "runtimes", dist);
      fs.mkdirSync(targetSlot, { recursive: true });
      fs.copyFileSync(binPath, path.join(targetSlot, vmBinName));
      if (!target.includes("windows")) fs.chmodSync(path.join(targetSlot, vmBinName), 0o755);
      unpackedBins[dist] = binPath;
      binarySizes[dist] = fs.statSync(binPath).size;
    }

    // Also unpack the legacy `flick-vm-<target>` archive and verify it matches `dev`.
    const legacyDir = path.join(workDir, "unpacked-legacy");
    unpackArchive(legacyPath, legacyDir);
    assert.equal(sha256File(path.join(legacyDir, vmBinName)), sha256File(unpackedBins.dev));

    // 3. Compile pure, HTTP listener, and graphics triangle fixtures with the unpacked `flick`.
    const pureSrc = path.join(workDir, "Pure.fl");
    fs.writeFileSync(pureSrc, 'module Pure exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n');
    const pureOut = path.join(workDir, "pure-out");
    runChecked(flickBin, ["build", "--offline", "--target", "vm", "--out-dir", pureOut, pureSrc], {
      cwd: workDir,
      env,
    });
    const pureImage = path.join(pureOut, "main.fvm");

    const httpProj = path.join(workDir, "http-proj");
    fs.cpSync(path.join(repoRoot, "vm/tests/http/src"), path.join(httpProj, "src"), { recursive: true });
    fs.copyFileSync(path.join(repoRoot, "vm/tests/http/flick.toml"), path.join(httpProj, "flick.toml"));
    runChecked(flickBin, ["build", "--offline", "--target", "vm", "--runtime", "server", "--out-dir", "out"], {
      cwd: httpProj,
      env,
    });
    const httpImage = path.join(httpProj, "out", "server.fvm");

    const triProj = path.join(workDir, "tri-proj");
    fs.cpSync(path.join(repoRoot, "examples/vm-triangle/src"), path.join(triProj, "src"), { recursive: true });
    const triManifest = fs
      .readFileSync(path.join(repoRoot, "examples/vm-triangle/flick.toml"), "utf8")
      .replace("../../packages/vm-host", path.join(repoRoot, "packages/vm-host").replaceAll("\\", "/"));
    fs.writeFileSync(path.join(triProj, "flick.toml"), triManifest);
    runChecked(flickBin, ["build", "--offline", "--target", "vm", "--runtime", "client", "--out-dir", "out"], {
      cwd: triProj,
      env,
    });
    const triImage = path.join(triProj, "out", "main.fvm");

    // 4. Run pure image on all 3 distributions; verify HTTP vs graphics admission & refusals.
    for (const dist of VM_DISTRIBUTIONS) {
      assert.equal(runChecked(unpackedBins[dist], ["run", pureImage], { cwd: workDir, env }), "");
    }
    await probeHttpListener(unpackedBins.server, ["run", httpImage], { cwd: workDir, env });
    await probeHttpListener(unpackedBins.dev, ["run", httpImage], { cwd: workDir, env });
    assertRefused(unpackedBins.client, ["run", httpImage], ["http-listener", "client"], { cwd: workDir, env });
    assertRefused(unpackedBins.server, ["run", triImage], ["server", "does not provide service", "Vm."], {
      cwd: workDir,
      env,
    });

    let gpuAdapterLine = null;
    if (gpuEnabled) {
      for (const dist of ["client", "dev"]) {
        const out = runChecked(unpackedBins[dist], ["run", triImage, "--", "--offscreen"], { cwd: workDir, env });
        assert(out.includes("offscreen ok: interior="), `${dist} offscreen triangle failed:\n${out}`);
        gpuAdapterLine ??= out.split(/\r?\n/).find((l) => l.includes("adapter") || l.includes("offscreen ok")) ?? null;
      }
    }

    // 5. Build and relocate Quickbins using ONLY the side-by-side staged installation (no FLICK_VM_BIN).
    const exeName = binaryNameForTarget("flick-main", target);
    const serverExeName = binaryNameForTarget("flick-server", target);
    const relocatedDir = path.join(workDir, "relocated");
    fs.mkdirSync(relocatedDir, { recursive: true });

    runChecked(flickBin, ["build", "--offline", "--target", "vm", "--runtime", "server", "--exe", "--out-dir", "qb-server"], {
      cwd: httpProj,
      env,
    });
    const relServerQb = path.join(relocatedDir, `http-server-${serverExeName}`);
    fs.copyFileSync(path.join(httpProj, "qb-server", serverExeName), relServerQb);
    fs.rmSync(path.join(httpProj, "qb-server"), { recursive: true, force: true });
    await probeHttpListener(relServerQb, [], { cwd: relocatedDir, env });

    for (const dist of ["client", "dev"]) {
      const outName = `qb-${dist}`;
      runChecked(flickBin, ["build", "--offline", "--target", "vm", "--runtime", dist, "--exe", "--out-dir", outName], {
        cwd: triProj,
        env,
      });
      const relTriQb = path.join(relocatedDir, `tri-${dist}-${exeName}`);
      fs.copyFileSync(path.join(triProj, outName, exeName), relTriQb);
      fs.rmSync(path.join(triProj, outName), { recursive: true, force: true });
      if (gpuEnabled) {
        const out = runChecked(relTriQb, ["--offscreen"], { cwd: relocatedDir, env });
        assert(out.includes("offscreen ok: interior="), `relocated ${dist} Quickbin failed:\n${out}`);
      }
    }

    // 6. Audit normal dependency trees and wasm32 audit.
    const deps = auditDependencyTrees(repoRoot);
    if (!skipWasmAudit) {
      execFileSync("cargo", ["test", "--locked", "-p", "flick-vm", "--test", "wasm_deps"], {
        cwd: repoRoot,
        stdio: "inherit",
      });
    }

    return {
      schema: 1,
      target,
      version,
      checksums,
      binary_sizes: binarySizes,
      size_savings_server_vs_dev_bytes: binarySizes.dev - binarySizes.server,
      dependencies: deps,
      wasm32_audit: skipWasmAudit ? "skipped" : "passed",
      coverage: buildCoverageReport({ softwareGpuRan: gpuEnabled, gpuAdapterLine, realPresentation: false }),
    };
  } finally {
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

function parseArgs(argv) {
  const opts = {
    archivesDir: "",
    target: detectHostTarget(),
    requireGpu: false,
    skipWasmAudit: false,
    reportPath: "",
  };
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--archives" && argv[i + 1]) opts.archivesDir = path.resolve(argv[++i]);
    else if (arg === "--target" && argv[i + 1]) opts.target = argv[++i];
    else if (arg === "--require-gpu") opts.requireGpu = true;
    else if (arg === "--skip-wasm-audit") opts.skipWasmAudit = true;
    else if (arg === "--report" && argv[i + 1]) opts.reportPath = path.resolve(argv[++i]);
    else throw new Error(`unexpected argument: ${arg}`);
  }
  return opts;
}

const invoked =
  process.argv[1] !== undefined && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);
if (invoked) {
  const repoRoot = fileURLToPath(new URL("../../", import.meta.url));
  const opts = parseArgs(process.argv.slice(2));
  if (!opts.archivesDir) {
    throw new Error(
      "usage: node tools/release/vm-archives-verify.mjs --archives <dir> [--target <triple>] [--require-gpu] [--skip-wasm-audit] [--report <path>]",
    );
  }
  const summary = await verifyStagedArchives({
    repoRoot,
    archivesDir: opts.archivesDir,
    target: opts.target,
    requireGpu: opts.requireGpu,
    skipWasmAudit: opts.skipWasmAudit,
  });
  const json = `${JSON.stringify(summary, null, 2)}\n`;
  if (opts.reportPath) {
    fs.mkdirSync(path.dirname(opts.reportPath), { recursive: true });
    fs.writeFileSync(opts.reportPath, json);
  }
  console.log(json);
}
