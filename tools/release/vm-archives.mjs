// Stages and packages separate `server`, `client`, and `dev` VM release
// archives (plus the legacy `flick-vm-<target>` dev alias and optional
// `flick-<target>` CLI bundle with `runtimes/dev/` and `seed/`).
//
// Each distribution is built in its own Cargo invocation with
// `--no-default-features --features dist-<name>` and staged before building
// the next so Cargo's shared output path can never mix artifacts.
//
// Usage:
//   node tools/release/vm-archives.mjs stage --target <triple> --out <dir> \
//     [--profile release|dev] [--with-cli] [--cli-bin <path>] \
//     [--seed-dir <dir>] [--no-exec] [--distributions server,client,dev]

import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { buildSeed } from "./seed.mjs";

export const VM_DISTRIBUTIONS = ["server", "client", "dev"];

export const EXPECTED_SERVICES = {
  server: ["host-bridge", "http-listener", "native-ffi", "native-host"],
  client: ["graphics", "host-bridge", "input", "native-ffi", "native-host", "window"],
  dev: ["graphics", "host-bridge", "http-listener", "input", "native-ffi", "native-host", "window"],
};

const TARGET_EXT = (target) => (target.includes("windows") ? "zip" : "tar.gz");
export const binaryNameForTarget = (base, target) =>
  target.includes("windows") ? `${base}.exe` : base;

/** Canonical archive filename for a VM distribution (`server`, `client`, `dev`). */
export function vmArchiveName(distribution, target) {
  if (!VM_DISTRIBUTIONS.includes(distribution)) {
    throw new Error(`unknown VM distribution \`${distribution}\``);
  }
  return `flick-vm-${distribution}-${target}.${TARGET_EXT(target)}`;
}

/** Legacy `flick-vm-<target>.{tar.gz,zip}` archive name (dev distribution alias). */
export function legacyVmArchiveName(target) {
  return `flick-vm-${target}.${TARGET_EXT(target)}`;
}

/** Main CLI bundle archive name (`flick-<target>.{tar.gz,zip}`). */
export function cliArchiveName(target) {
  return `flick-${target}.${TARGET_EXT(target)}`;
}

/** SHA-256 hex digest of raw bytes. */
export function sha256Bytes(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

/** SHA-256 hex digest of a file on disk. */
export function sha256File(filePath) {
  return sha256Bytes(fs.readFileSync(filePath));
}

/** Writes `<file>.sha256` in standard `sha256sum` format (`<hex>  <basename>\n`). */
export function writeChecksumFile(archivePath) {
  const digest = sha256File(archivePath);
  const name = path.basename(archivePath);
  const checksumPath = `${archivePath}.sha256`;
  fs.writeFileSync(checksumPath, `${digest}  ${name}\n`);
  return { digest, checksumPath };
}

/** Verifies `<archive>.sha256` matches the exact archive bytes and filename. */
export function verifyChecksumFile(archivePath) {
  const checksumPath = `${archivePath}.sha256`;
  const line = fs
    .readFileSync(checksumPath, "utf8")
    .split(/\r?\n/)
    .find((l) => l.trim() !== "");
  const match = /^([0-9a-f]{64})  (.+)$/.exec(line ?? "");
  if (match === null) {
    throw new Error(`invalid checksum file: ${checksumPath}`);
  }
  const expectedName = path.basename(archivePath);
  if (match[2] !== expectedName) {
    throw new Error(`checksum file ${checksumPath} names \`${match[2]}\`, expected \`${expectedName}\``);
  }
  const actual = sha256File(archivePath);
  if (actual !== match[1]) {
    throw new Error(`checksum mismatch for ${expectedName}: got ${actual}, expected ${match[1]}`);
  }
  return actual;
}

/** Reads the `flick-vm` crate version from `vm/flick-vm/Cargo.toml`. */
export function readVmVersion(repoRoot) {
  const text = fs.readFileSync(path.join(repoRoot, "vm/flick-vm/Cargo.toml"), "utf8");
  const match = /^version\s*=\s*"([^"]+)"/m.exec(text);
  if (!match) throw new Error("missing version in vm/flick-vm/Cargo.toml");
  return match[1];
}

/** Validates `--runtime-info` JSON against the expected distribution contract. */
export function validateRuntimeInfo(info, distribution, expectedVersion) {
  if (info?.schema !== 1) {
    throw new Error(`unexpected runtime-info schema: ${JSON.stringify(info?.schema)}`);
  }
  if (info.distribution !== distribution) {
    throw new Error(`runtime-info distribution \`${info.distribution}\` != \`${distribution}\``);
  }
  if (expectedVersion !== undefined && info.version !== undefined && info.version !== expectedVersion) {
    throw new Error(`runtime-info version \`${info.version}\` != \`${expectedVersion}\``);
  }
  const actualServices = [...(info.services ?? [])].sort();
  const expectedServices = [...EXPECTED_SERVICES[distribution]].sort();
  if (JSON.stringify(actualServices) !== JSON.stringify(expectedServices)) {
    throw new Error(
      `runtime-info services for \`${distribution}\` mismatch: got ${JSON.stringify(actualServices)}, expected ${JSON.stringify(expectedServices)}`,
    );
  }
  return info;
}

/** Builds the archive manifest metadata JSON for a staged VM distribution. */
export function buildVmManifest({ distribution, target, version, binaryName, binaryBytes, runtimeInfo }) {
  return {
    schema: 1,
    distribution,
    version,
    target,
    binary: binaryName,
    binary_sha256: sha256Bytes(binaryBytes),
    binary_bytes: binaryBytes.length,
    services: runtimeInfo?.services ? [...runtimeInfo.services].sort() : [...EXPECTED_SERVICES[distribution]],
    runtime_info_present: runtimeInfo !== null,
  };
}

/** Packages `entries` inside `sourceDir` into `.tar.gz` or `.zip` at `archivePath`. */
export function packArchive(sourceDir, entries, archivePath) {
  fs.mkdirSync(path.dirname(archivePath), { recursive: true });
  fs.rmSync(archivePath, { force: true });
  if (archivePath.endsWith(".zip")) {
    if (process.platform === "win32") {
      const quoted = entries.map((e) => `'${e.replaceAll("'", "''")}'`).join(",");
      execFileSync(
        "pwsh",
        [
          "-NoProfile",
          "-Command",
          `Compress-Archive -Path ${quoted} -DestinationPath '${archivePath.replaceAll("'", "''")}'`,
        ],
        { cwd: sourceDir, stdio: "inherit" },
      );
    } else {
      execFileSync("zip", ["-rq", archivePath, ...entries], { cwd: sourceDir, stdio: "inherit" });
    }
  } else {
    execFileSync("tar", ["-czf", archivePath, "-C", sourceDir, ...entries], { stdio: "inherit" });
  }
  return writeChecksumFile(archivePath);
}

/** Builds one VM distribution in an isolated Cargo invocation and stages it immediately. */
export function buildAndStageDistribution({
  repoRoot,
  distribution,
  target,
  profile = "release",
  stageRoot,
  noExec = false,
  cargoTargetFlag = true,
}) {
  const args =
    profile === "release"
      ? [`build-vm-${distribution}`, "--locked", "--message-format=json-render-diagnostics"]
      : [
          "build",
          "--locked",
          "--message-format=json-render-diagnostics",
          "-p",
          "flick-vm",
          "--bin",
          "flick-vm",
          "--no-default-features",
          "--features",
          `dist-${distribution}`,
        ];
  if (cargoTargetFlag && target) {
    args.push("--target", target);
  }
  const output = execFileSync("cargo", args, {
    cwd: repoRoot,
    encoding: "utf8",
    stdio: ["ignore", "pipe", "inherit"],
    maxBuffer: 32 << 20,
  });
  const artifact = output
    .trim()
    .split("\n")
    .filter(Boolean)
    .map((line) => JSON.parse(line))
    .find((msg) => msg.target?.name === "flick-vm" && msg.executable);
  if (!artifact) {
    throw new Error(`missing flick-vm executable for distribution \`${distribution}\``);
  }
  const features = artifact.features ?? [];
  const distFeatures = features.filter((f) => f.startsWith("dist-"));
  if (distFeatures.length !== 1 || distFeatures[0] !== `dist-${distribution}`) {
    throw new Error(
      `distribution \`${distribution}\` compiled with unexpected dist features: ${JSON.stringify(distFeatures)}`,
    );
  }

  const version = readVmVersion(repoRoot);
  const binName = binaryNameForTarget("flick-vm", target);
  const distDir = path.join(stageRoot, distribution);
  fs.rmSync(distDir, { recursive: true, force: true });
  fs.mkdirSync(distDir, { recursive: true });
  const stagedBin = path.join(distDir, binName);
  fs.copyFileSync(artifact.executable, stagedBin);
  if (!target.includes("windows")) {
    fs.chmodSync(stagedBin, 0o755);
  }

  let runtimeInfo = null;
  const canExec = !noExec && target === detectHostTarget();
  if (canExec) {
    const versionOut = execFileSync(stagedBin, ["--version"], { encoding: "utf8" }).trim();
    if (versionOut !== `flick-vm ${version}`) {
      throw new Error(`staged \`${distribution}\` printed \`${versionOut}\`, expected \`flick-vm ${version}\``);
    }
    const infoText = execFileSync(stagedBin, ["--runtime-info"], { encoding: "utf8" });
    runtimeInfo = validateRuntimeInfo(JSON.parse(infoText), distribution, version);
    fs.writeFileSync(path.join(distDir, "runtime-info.json"), `${JSON.stringify(runtimeInfo, null, 2)}\n`);
  }

  const binaryBytes = fs.readFileSync(stagedBin);
  const manifest = buildVmManifest({
    distribution,
    target,
    version,
    binaryName: binName,
    binaryBytes,
    runtimeInfo,
  });
  fs.writeFileSync(path.join(distDir, "manifest.json"), `${JSON.stringify(manifest, null, 2)}\n`);
  return { distDir, stagedBin, binName, version, manifest, runtimeInfo, features };
}

/** Stages all distributions and writes the release archives and report into `outDir`. */
export function stageAllArchives({
  repoRoot,
  target,
  outDir,
  profile = "release",
  distributions = VM_DISTRIBUTIONS,
  withCli = false,
  cliBin = "",
  seedDir = "",
  noExec = false,
  cargoTargetFlag = true,
}) {
  fs.mkdirSync(outDir, { recursive: true });
  const stageRoot = path.join(outDir, ".stage");
  fs.rmSync(stageRoot, { recursive: true, force: true });
  fs.mkdirSync(stageRoot, { recursive: true });

  const staged = {};
  const archives = {};
  for (const dist of distributions) {
    const built = buildAndStageDistribution({
      repoRoot,
      distribution: dist,
      target,
      profile,
      stageRoot,
      noExec,
      cargoTargetFlag,
    });
    staged[dist] = built;
    const entries = [built.binName, "manifest.json"];
    if (built.runtimeInfo !== null) entries.push("runtime-info.json");
    const archivePath = path.join(outDir, vmArchiveName(dist, target));
    const { digest } = packArchive(built.distDir, entries, archivePath);
    archives[dist] = {
      archive: path.basename(archivePath),
      sha256: digest,
      archive_bytes: fs.statSync(archivePath).size,
      binary_bytes: built.manifest.binary_bytes,
      binary_sha256: built.manifest.binary_sha256,
      services: built.manifest.services,
    };
  }

  // Legacy `flick-vm-<target>.{tar.gz,zip}` alias maps directly to `dev`.
  if (staged.dev) {
    const devArchive = path.join(outDir, vmArchiveName("dev", target));
    const legacyPath = path.join(outDir, legacyVmArchiveName(target));
    fs.copyFileSync(devArchive, legacyPath);
    const { digest } = writeChecksumFile(legacyPath);
    archives.legacy_dev = {
      archive: path.basename(legacyPath),
      alias_of: path.basename(devArchive),
      sha256: digest,
      archive_bytes: fs.statSync(legacyPath).size,
    };
  }

  // Main CLI bundle: `flick`, legacy sibling `flick-vm` (dev), `runtimes/dev/...`, and `seed/`.
  if (withCli) {
    if (!staged.dev) {
      throw new Error("--with-cli requires the `dev` distribution");
    }
    const cliName = binaryNameForTarget("flick", target);
    const cliSource =
      cliBin ||
      path.join(
        repoRoot,
        "target",
        cargoTargetFlag ? target : "",
        profile === "release" ? "release" : "debug",
        cliName,
      );
    const bundleDir = path.join(stageRoot, "cli-bundle");
    fs.mkdirSync(path.join(bundleDir, "runtimes", "dev"), { recursive: true });
    fs.copyFileSync(cliSource, path.join(bundleDir, cliName));
    fs.copyFileSync(staged.dev.stagedBin, path.join(bundleDir, staged.dev.binName));
    fs.copyFileSync(staged.dev.stagedBin, path.join(bundleDir, "runtimes", "dev", staged.dev.binName));
    fs.copyFileSync(
      path.join(staged.dev.distDir, "manifest.json"),
      path.join(bundleDir, "runtimes", "dev", "manifest.json"),
    );
    if (staged.dev.runtimeInfo !== null) {
      fs.copyFileSync(
        path.join(staged.dev.distDir, "runtime-info.json"),
        path.join(bundleDir, "runtimes", "dev", "runtime-info.json"),
      );
    }
    if (!target.includes("windows")) {
      fs.chmodSync(path.join(bundleDir, cliName), 0o755);
      fs.chmodSync(path.join(bundleDir, staged.dev.binName), 0o755);
      fs.chmodSync(path.join(bundleDir, "runtimes", "dev", staged.dev.binName), 0o755);
    }
    const seedTarget = path.join(bundleDir, "seed");
    if (seedDir) {
      fs.cpSync(seedDir, seedTarget, { recursive: true });
    } else {
      buildSeed({ packagesDir: path.join(repoRoot, "packages"), outDir: seedTarget });
    }
    const cliArchivePath = path.join(outDir, cliArchiveName(target));
    const { digest } = packArchive(bundleDir, [cliName, staged.dev.binName, "runtimes", "seed"], cliArchivePath);
    archives.cli = {
      archive: path.basename(cliArchivePath),
      sha256: digest,
      archive_bytes: fs.statSync(cliArchivePath).size,
      bundled_vm_distribution: "dev",
    };
  }

  fs.rmSync(stageRoot, { recursive: true, force: true });
  const report = {
    schema: 1,
    target,
    profile,
    version: readVmVersion(repoRoot),
    archives,
  };
  fs.writeFileSync(path.join(outDir, "vm-archives-report.json"), `${JSON.stringify(report, null, 2)}\n`);
  return report;
}

export function detectHostTarget() {
  const os = { linux: "unknown-linux-gnu", darwin: "apple-darwin", win32: "pc-windows-msvc" }[process.platform];
  const arch = { x64: "x86_64", arm64: "aarch64" }[process.arch];
  if (!os || !arch) {
    throw new Error(`unsupported host platform ${process.platform}/${process.arch}`);
  }
  return `${arch}-${os}`;
}

function parseArgs(argv) {
  const opts = {
    cmd: argv[0] ?? "",
    target: detectHostTarget(),
    outDir: "",
    profile: "release",
    withCli: false,
    cliBin: "",
    seedDir: "",
    noExec: false,
    noCargoTarget: false,
    distributions: VM_DISTRIBUTIONS,
  };
  for (let i = 1; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--target" && argv[i + 1]) opts.target = argv[++i];
    else if (arg === "--out" && argv[i + 1]) opts.outDir = path.resolve(argv[++i]);
    else if (arg === "--profile" && argv[i + 1]) opts.profile = argv[++i];
    else if (arg === "--with-cli") opts.withCli = true;
    else if (arg === "--cli-bin" && argv[i + 1]) opts.cliBin = path.resolve(argv[++i]);
    else if (arg === "--seed-dir" && argv[i + 1]) opts.seedDir = path.resolve(argv[++i]);
    else if (arg === "--no-exec") opts.noExec = true;
    else if (arg === "--host-target-dir") opts.noCargoTarget = true;
    else if (arg === "--distributions" && argv[i + 1]) opts.distributions = argv[++i].split(",").filter(Boolean);
    else throw new Error(`unexpected argument: ${arg}`);
  }
  return opts;
}

const invoked =
  process.argv[1] !== undefined && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);
if (invoked) {
  const repoRoot = fileURLToPath(new URL("../../", import.meta.url));
  const opts = parseArgs(process.argv.slice(2));
  if (opts.cmd !== "stage" || !opts.outDir) {
    throw new Error(
      "usage: node tools/release/vm-archives.mjs stage --out <dir> [--target <triple>] [--profile release|dev] [--with-cli] [--cli-bin <path>] [--seed-dir <dir>] [--no-exec] [--host-target-dir]",
    );
  }
  const report = stageAllArchives({
    repoRoot,
    target: opts.target,
    outDir: opts.outDir,
    profile: opts.profile,
    distributions: opts.distributions,
    withCli: opts.withCli,
    cliBin: opts.cliBin,
    seedDir: opts.seedDir,
    noExec: opts.noExec,
    cargoTargetFlag: !opts.noCargoTarget,
  });
  console.log(JSON.stringify(report, null, 2));
}
