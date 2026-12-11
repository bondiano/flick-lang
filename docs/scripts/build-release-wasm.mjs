// Build (or download from GitHub Releases) the latest tagged release's browser
// compiler WASM + JS backend component into `docs/public/compiler/release/` so
// the playground and tour can run both `main` and the latest release side by side.
//
// Usage:
//   node docs/scripts/build-release-wasm.mjs [--tag v0.3.0] [--out dir] [--current-dir] [--force]
//
// Env:
//   FLICK_SKIP_RELEASE_WASM=1   skip building the release compiler
//   FLICK_RELEASE_TAG=vX.Y.Z    override auto-detected latest `v*` tag
//   FLICK_RELEASE_REPO=owner/repo (default: bondiano/flick-lang)
//   FLICK_RELEASE_WASM_DOWNLOAD=0 disable GitHub Release tarball fast-path

import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  copyFileSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  renameSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const scriptDir = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(scriptDir, "../..");
const defaultOutDir = path.join(repoRoot, "docs/public/compiler/release");
const requiredFiles = [
  "manifest.json",
  "flick_wasm.js",
  "flick_wasm_bg.wasm",
  "component.wasm",
  "backend.json",
];

const parseSemver = (tag) => {
  const m = /^v(\d+)\.(\d+)\.(\d+)$/.exec(tag.trim());
  if (!m) return null;
  return [Number(m[1]), Number(m[2]), Number(m[3])];
};

const compareTagsDesc = (a, b) => {
  const pa = parseSemver(a);
  const pb = parseSemver(b);
  if (!pa || !pb) return b.localeCompare(a);
  for (let i = 0; i < 3; i++) {
    if (pa[i] !== pb[i]) return pb[i] - pa[i];
  }
  return 0;
};

const git = (args, cwd = repoRoot) =>
  execFileSync("git", args, { cwd, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] }).trim();

export const resolveLatestReleaseTag = (cwd = repoRoot) => {
  if (process.env.FLICK_RELEASE_TAG) return process.env.FLICK_RELEASE_TAG.trim();
  const localTags = git(["tag", "-l", "v[0-9]*"], cwd)
    .split(/\r?\n/)
    .map((line) => line.trim())
    .filter((tag) => parseSemver(tag) !== null)
    .sort(compareTagsDesc);
  if (localTags.length > 0) return localTags[0];

  // Shallow CI checkouts may have no local tags yet: ask origin for `v*` tags.
  try {
    const remote = git(["ls-remote", "--tags", "origin", "refs/tags/v[0-9]*"], cwd);
    const remoteTags = remote
      .split(/\r?\n/)
      .map((line) => line.split(/\s+/)[1] ?? "")
      .filter((ref) => ref.startsWith("refs/tags/") && !ref.endsWith("^{}"))
      .map((ref) => ref.slice("refs/tags/".length))
      .filter((tag) => parseSemver(tag) !== null)
      .sort(compareTagsDesc);
    if (remoteTags.length > 0) {
      const latest = remoteTags[0];
      git(["fetch", "--depth=1", "origin", `refs/tags/${latest}:refs/tags/${latest}`], cwd);
      return latest;
    }
  } catch {
    // Offline checkout without tags.
  }
  return "";
};

const hasCachedBuild = (outDir, tag) => {
  if (!requiredFiles.every((name) => existsSync(path.join(outDir, name)))) return false;
  try {
    const manifest = JSON.parse(readFileSync(path.join(outDir, "manifest.json"), "utf8"));
    return manifest.tag === tag;
  } catch {
    return false;
  }
};

const tryDownloadReleaseAsset = async (tag, outDir) => {
  if (process.env.FLICK_RELEASE_WASM_DOWNLOAD === "0") return false;
  const repo = process.env.FLICK_RELEASE_REPO || "bondiano/flick-lang";
  const archiveName = `flick-playground-wasm-${tag}.tar.gz`;
  const baseUrl = `https://github.com/${repo}/releases/download/${encodeURIComponent(tag)}`;
  const headers = process.env.GH_TOKEN ? { Authorization: `Bearer ${process.env.GH_TOKEN}` } : {};
  try {
    const [archiveRes, shaRes] = await Promise.all([
      fetch(`${baseUrl}/${archiveName}`, { headers, redirect: "follow" }),
      fetch(`${baseUrl}/${archiveName}.sha256`, { headers, redirect: "follow" }),
    ]);
    if (!archiveRes.ok || !shaRes.ok) return false;
    const bytes = Buffer.from(await archiveRes.arrayBuffer());
    const expectedSha = (await shaRes.text()).trim().split(/\s+/)[0] ?? "";
    const actualSha = createHash("sha256").update(bytes).digest("hex");
    if (!/^[0-9a-f]{64}$/i.test(expectedSha) || actualSha.toLowerCase() !== expectedSha.toLowerCase()) {
      throw new Error(`SHA-256 mismatch for ${archiveName}: expected ${expectedSha}, got ${actualSha}`);
    }
    const tmpRoot = path.join(repoRoot, "target/tmp");
    mkdirSync(tmpRoot, { recursive: true });
    const stage = mkdtempSync(path.join(tmpRoot, "release-wasm-dl-"));
    try {
      const archivePath = path.join(stage, archiveName);
      const extractDir = path.join(stage, "files");
      mkdirSync(extractDir, { recursive: true });
      writeFileSync(archivePath, bytes);
      execFileSync("tar", ["-xzf", archivePath, "-C", extractDir], { stdio: "inherit" });
      if (!requiredFiles.every((name) => existsSync(path.join(extractDir, name)))) {
        throw new Error(`Downloaded ${archiveName} is missing required release WASM files`);
      }
      rmSync(outDir, { recursive: true, force: true });
      mkdirSync(path.dirname(outDir), { recursive: true });
      renameSync(extractDir, outDir);
      console.log(`Downloaded verified release playground WASM for ${tag} into ${outDir}`);
      return true;
    } finally {
      rmSync(stage, { recursive: true, force: true });
    }
  } catch (error) {
    console.warn(`Could not download prebuilt release WASM for ${tag}; falling back to building from tag: ${error instanceof Error ? error.message : String(error)}`);
    return false;
  }
};

const wasmBindgenVersionFor = (worktreeDir) => {
  const lockPath = path.join(worktreeDir, "Cargo.lock");
  if (existsSync(lockPath)) {
    const lock = readFileSync(lockPath, "utf8");
    const match = /\[\[package\]\]\nname = "wasm-bindgen"\nversion = "([^"]+)"/.exec(lock);
    if (match?.[1]) return match[1];
  }
  return "0.2.130";
};

const ensureWasmBindgen = (version) => {
  const toolRoot = path.join(repoRoot, "target/tools");
  const bin = path.join(toolRoot, "bin/wasm-bindgen");
  if (existsSync(bin)) {
    try {
      const current = execFileSync(bin, ["--version"], { encoding: "utf8" }).trim();
      if (current.includes(version)) return bin;
    } catch {
      // reinstall below
    }
  }
  const versionedRoot = path.join(repoRoot, `target/tools-${version}`);
  const versionedBin = path.join(versionedRoot, "bin/wasm-bindgen");
  if (existsSync(versionedBin)) return versionedBin;
  const installRoot = version === "0.2.130" ? toolRoot : versionedRoot;
  execFileSync(
    "cargo",
    ["install", "wasm-bindgen-cli", "--version", version, "--locked", "--root", installRoot],
    { cwd: repoRoot, stdio: "inherit" },
  );
  return path.join(installRoot, "bin/wasm-bindgen");
};

const buildFromDirectory = (sourceDir, tag, outDir) => {
  const targetDir = path.join(repoRoot, "target/release-wasm");
  const tmpRoot = path.join(repoRoot, "target/tmp");
  mkdirSync(tmpRoot, { recursive: true });
  const stageDir = mkdtempSync(path.join(tmpRoot, "release-wasm-stage-"));
  try {
    const wbVersion = wasmBindgenVersionFor(sourceDir);
    const wasmBindgen = ensureWasmBindgen(wbVersion);
    console.log(`Building flick-wasm for ${tag} (wasm-bindgen ${wbVersion})...`);
    execFileSync(
      "cargo",
      ["build", "-p", "flick-wasm", "--target", "wasm32-unknown-unknown", "--release"],
      {
        cwd: sourceDir,
        stdio: "inherit",
        env: {
          ...process.env,
          CARGO_TARGET_DIR: targetDir,
          CARGO_PROFILE_RELEASE_OPT_LEVEL: "z",
          CARGO_PROFILE_RELEASE_LTO: "fat",
          CARGO_PROFILE_RELEASE_STRIP: "none",
        },
      },
    );

    const rawWasm = path.join(targetDir, "wasm32-unknown-unknown/release/flick_wasm.wasm");
    execFileSync(
      wasmBindgen,
      ["--keep-debug", "--no-demangle", "--target", "web", "--out-dir", stageDir, rawWasm],
      { cwd: repoRoot, stdio: "inherit" },
    );

    const bgWasm = path.join(stageDir, "flick_wasm_bg.wasm");
    execFileSync(process.execPath, [path.join(repoRoot, "tools/wasm-dedup/index.mjs"), bgWasm], {
      cwd: repoRoot,
      stdio: "inherit",
    });

    const jsBackendDir = path.join(sourceDir, "backends/js/package");
    copyFileSync(path.join(jsBackendDir, "component.wasm"), path.join(stageDir, "component.wasm"));
    copyFileSync(path.join(jsBackendDir, "backend.json"), path.join(stageDir, "backend.json"));

    const glueSource = readFileSync(path.join(stageDir, "flick_wasm.js"), "utf8");
    const protocol = glueSource.includes("finish_emit_with_bytes") ? "blob" : "b64";
    const coreToml = readFileSync(path.join(sourceDir, "flick-core/Cargo.toml"), "utf8");
    const versionMatch = /^version\s*=\s*"([^"]+)"/m.exec(coreToml);
    const version = versionMatch?.[1] ?? tag.replace(/^v/, "");

    const manifest = {
      tag,
      version,
      protocol,
      wasm: "flick_wasm_bg.wasm",
      glue: "flick_wasm.js",
      backendWasm: "component.wasm",
      backendPin: "backend.json",
    };

    const cleanDir = path.join(stageDir, "clean");
    mkdirSync(cleanDir, { recursive: true });
    for (const file of ["flick_wasm.js", "flick_wasm_bg.wasm", "component.wasm", "backend.json"]) {
      copyFileSync(path.join(stageDir, file), path.join(cleanDir, file));
    }
    writeFileSync(path.join(cleanDir, "manifest.json"), `${JSON.stringify(manifest, null, 2)}\n`);

    rmSync(outDir, { recursive: true, force: true });
    mkdirSync(path.dirname(outDir), { recursive: true });
    renameSync(cleanDir, outDir);
    console.log(`Built release playground WASM for ${tag} (protocol=${protocol}) in ${outDir}`);
  } finally {
    rmSync(stageDir, { recursive: true, force: true });
  }
};

const parseArgs = (argv) => {
  const opts = { tag: "", outDir: defaultOutDir, currentDir: false, force: false, noDownload: false };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--tag" && argv[i + 1]) opts.tag = argv[++i];
    else if (arg === "--out" && argv[i + 1]) opts.outDir = path.resolve(argv[++i]);
    else if (arg === "--current-dir") opts.currentDir = true;
    else if (arg === "--force") opts.force = true;
    else if (arg === "--no-download") opts.noDownload = true;
    else throw new Error(`Unknown argument: ${arg}`);
  }
  return opts;
};

const main = async () => {
  if (process.env.FLICK_SKIP_RELEASE_WASM === "1") {
    console.log("FLICK_SKIP_RELEASE_WASM=1: skipping release playground WASM build.");
    return;
  }
  const opts = parseArgs(process.argv.slice(2));
  const tag = opts.tag || resolveLatestReleaseTag();
  if (!tag) {
    console.warn("No release tag matching vX.Y.Z found; skipping release playground WASM build.");
    return;
  }
  if (!opts.force && hasCachedBuild(opts.outDir, tag)) {
    console.log(`Release playground WASM for ${tag} is already up to date in ${opts.outDir}`);
    return;
  }
  if (opts.currentDir) {
    buildFromDirectory(repoRoot, tag, opts.outDir);
    return;
  }
  if (!opts.noDownload && await tryDownloadReleaseAsset(tag, opts.outDir)) {
    return;
  }

  try {
    git(["rev-parse", "--verify", `refs/tags/${tag}^{commit}`]);
  } catch {
    git(["fetch", "--depth=1", "origin", `refs/tags/${tag}:refs/tags/${tag}`]);
  }
  const tmpRoot = path.join(repoRoot, "target/tmp");
  mkdirSync(tmpRoot, { recursive: true });
  const worktreeDir = mkdtempSync(path.join(tmpRoot, `release-wt-${tag}-`));
  rmSync(worktreeDir, { recursive: true, force: true });
  try {
    execFileSync("git", ["worktree", "add", "--detach", worktreeDir, tag], { cwd: repoRoot, stdio: "inherit" });
    buildFromDirectory(worktreeDir, tag, opts.outDir);
  } finally {
    try {
      execFileSync("git", ["worktree", "remove", "--force", worktreeDir], { cwd: repoRoot, stdio: "ignore" });
    } catch {
      rmSync(worktreeDir, { recursive: true, force: true });
    }
  }
};

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  await main();
}
