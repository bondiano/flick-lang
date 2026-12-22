// Installs optional standalone VM runtime archives (`server`, `client`, `dev`)
// under `<install-dir>/runtimes/<name>/` and validates bundled runtime trees.

import { execFileSync } from "node:child_process";
import {
  chmodSync,
  copyFileSync,
  existsSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  renameSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";

export const VM_RUNTIMES = ["server", "client", "dev"];

/** Validates a comma-separated `vm-runtimes` input (`server`, `client`, `dev`). */
export const parseVmRuntimes = (raw) => {
  const text = String(raw ?? "").trim();
  if (text === "") return [];
  const seen = new Set();
  const out = [];
  for (const part of text.split(",")) {
    const name = part.trim();
    if (!VM_RUNTIMES.includes(name)) {
      throw new Error(
        `\`vm-runtimes\` must list only ${VM_RUNTIMES.join(", ")}, not \`${name}\``,
      );
    }
    if (!seen.has(name)) {
      seen.add(name);
      out.push(name);
    }
  }
  return out;
};

/** Archive filename for a VM runtime distribution (`flick-vm-<name>-<target>.<ext>`). */
export const vmRuntimeAsset = (distribution, found) => {
  if (!VM_RUNTIMES.includes(distribution)) {
    throw new Error(`unknown VM runtime \`${distribution}\``);
  }
  return `flick-vm-${distribution}-${found.target}.${found.archive}`;
};

/** Verifies that `root` and every descendant is a regular file or directory (never a symlink). */
export const verifyRegularTree = (root, label) => {
  const info = lstatSync(root, { throwIfNoEntry: false });
  if (info === undefined || info.isSymbolicLink() || !info.isDirectory()) {
    throw new Error(`the archive's \`${label}\` is not a regular directory: nothing was installed`);
  }
  const walk = (dir) => {
    for (const entry of readdirSync(dir)) {
      const full = path.join(dir, entry);
      const stat = lstatSync(full);
      if (stat.isSymbolicLink()) {
        throw new Error(
          `the archive's \`${label}\` contains a symlink (\`${entry}\`): nothing was installed`,
        );
      }
      if (stat.isDirectory()) {
        walk(full);
      } else if (!stat.isFile()) {
        throw new Error(
          `the archive's \`${label}\` contains a non-regular entry (\`${entry}\`): nothing was installed`,
        );
      }
    }
  };
  walk(root);
};

/** Validates every listed member under `prefix` has no unsafe path traversal segments. */
export const validateSafeMembers = (members, label) => {
  for (const member of members) {
    const segments = member.split("/");
    if (
      member.startsWith("/") ||
      segments.some((segment) => segment === "" || segment === "." || segment === "..")
    ) {
      throw new Error(
        `the archive's \`${label}\` contains an unsafe path (\`${member}\`): nothing was installed`,
      );
    }
  }
};

/** Extracts and validates a regular directory tree (`seed` or `runtimes`) from an archive. */
export const extractArchiveTree = (archive, flags, dir, listed, prefix, requiredMember) => {
  const members = listed.filter((m) => m === prefix || m.startsWith(`${prefix}/`));
  if (!members.includes(requiredMember)) return undefined;
  validateSafeMembers(members, prefix);
  execFileSync("tar", [...flags, archive, "-C", dir, prefix], {
    stdio: ["ignore", "pipe", "pipe"],
  });
  const root = path.join(dir, prefix);
  verifyRegularTree(root, prefix);
  return root;
};

/** Verifies `binary --runtime-info` distribution when supported by the binary. */
const confirmDistribution = (binary, distribution) => {
  let printed;
  try {
    printed = execFileSync(binary, ["--runtime-info"], {
      encoding: "utf8",
      stdio: ["ignore", "pipe", "pipe"],
    }).trim();
  } catch {
    return;
  }
  if (printed === "") return;
  let info;
  try {
    info = JSON.parse(printed);
  } catch {
    throw new Error(`\`${binary} --runtime-info\` did not print valid JSON`);
  }
  if (info.distribution !== distribution) {
    throw new Error(
      `\`${binary} --runtime-info\` reported \`${info.distribution}\`, expected \`${distribution}\``,
    );
  }
};

/** Unpacks `<vmBinary>` (plus optional regular metadata JSON) from a VM runtime archive. */
const unpackVmRuntime = (bytes, file, vmBinary) => {
  const dir = mkdtempSync(path.join(tmpdir(), "flick-vm-runtime-"));
  try {
    const archive = path.join(dir, file);
    writeFileSync(archive, bytes, { mode: 0o600 });
    const flags = file.endsWith(".zip") ? ["-xf"] : ["-xzf"];
    const listFlags = file.endsWith(".zip") ? ["-tf"] : ["-tzf"];
    const listed = execFileSync("tar", [...listFlags, archive], {
      encoding: "utf8",
      stdio: ["ignore", "pipe", "pipe"],
    })
      .split(/\r?\n/)
      .map((line) => line.replace(/\\/g, "/").replace(/\/+$/, ""))
      .filter((line) => line !== "");
    execFileSync("tar", [...flags, archive, "-C", dir, vmBinary], {
      stdio: ["ignore", "pipe", "pipe"],
    });
    const unpacked = path.join(dir, vmBinary);
    const info = lstatSync(unpacked, { throwIfNoEntry: false });
    if (info === undefined || !info.isFile()) {
      throw new Error(`the archive's \`${vmBinary}\` is not a regular file: nothing was installed`);
    }
    chmodSync(unpacked, 0o755);

    const metadata = [];
    for (const meta of ["manifest.json", "runtime-info.json"]) {
      if (!listed.includes(meta)) continue;
      execFileSync("tar", [...flags, archive, "-C", dir, meta], {
        stdio: ["ignore", "pipe", "pipe"],
      });
      const metaPath = path.join(dir, meta);
      const metaInfo = lstatSync(metaPath, { throwIfNoEntry: false });
      if (metaInfo === undefined || !metaInfo.isFile()) {
        throw new Error(`the archive's \`${meta}\` is not a regular file: nothing was installed`);
      }
      metadata.push({ name: meta, source: metaPath });
    }
    return { unpacked, metadata, dir };
  } catch (error) {
    rmSync(dir, { recursive: true, force: true });
    throw error;
  }
};

/**
 * Installs each requested VM distribution under `<directory>/runtimes/<dist>/`.
 * Already-present runtimes are confirmed and reused without downloading.
 */
export const installVmRuntimes = async ({
  runtimes,
  directory,
  found,
  tagName,
  fetch,
  base,
  repo,
  download,
  confirms,
  log,
}) => {
  const installed = [];
  for (const dist of runtimes) {
    const slotDir = path.join(directory, "runtimes", dist);
    const target = path.join(slotDir, found.vmBinary);
    if (existsSync(target)) {
      log(`${target} is already installed`);
      confirms(target, tagName, "flick-vm");
      confirmDistribution(target, dist);
      installed.push(dist);
      continue;
    }
    const file = vmRuntimeAsset(dist, found);
    const bytes = await download({ fetch, base, repo, tagName, file, log });
    const { unpacked, metadata, dir } = unpackVmRuntime(bytes, file, found.vmBinary);
    try {
      confirms(unpacked, tagName, "flick-vm");
      confirmDistribution(unpacked, dist);
      mkdirSync(slotDir, { recursive: true });
      const staged = `${target}.${process.pid}.part`;
      try {
        copyFileSync(unpacked, staged);
        chmodSync(staged, 0o755);
        for (const item of metadata) {
          const dest = path.join(slotDir, item.name);
          const stagedMeta = `${dest}.${process.pid}.part`;
          copyFileSync(item.source, stagedMeta);
          renameSync(stagedMeta, dest);
        }
        renameSync(staged, target);
      } catch (error) {
        rmSync(staged, { force: true });
        throw error;
      }
      log(`installed ${dist} VM runtime to ${target}`);
      installed.push(dist);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
  return installed;
};
