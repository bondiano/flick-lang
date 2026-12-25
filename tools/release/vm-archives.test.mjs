import assert from "node:assert/strict";
import fs from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import {
  EXPECTED_SERVICES,
  binaryNameForTarget,
  buildVmManifest,
  cliArchiveName,
  legacyVmArchiveName,
  packArchive,
  validateRuntimeInfo,
  verifyChecksumFile,
  vmArchiveName,
} from "./vm-archives.mjs";
import {
  buildCoverageReport,
  unpackArchive,
  validateDistributionDeps,
} from "./vm-archives-verify.mjs";

test("archive and binary naming cover Unix and Windows release triples", () => {
  assert.equal(vmArchiveName("server", "x86_64-unknown-linux-gnu"), "flick-vm-server-x86_64-unknown-linux-gnu.tar.gz");
  assert.equal(vmArchiveName("client", "aarch64-apple-darwin"), "flick-vm-client-aarch64-apple-darwin.tar.gz");
  assert.equal(vmArchiveName("dev", "x86_64-pc-windows-msvc"), "flick-vm-dev-x86_64-pc-windows-msvc.zip");
  assert.equal(legacyVmArchiveName("x86_64-unknown-linux-gnu"), "flick-vm-x86_64-unknown-linux-gnu.tar.gz");
  assert.equal(legacyVmArchiveName("aarch64-pc-windows-msvc"), "flick-vm-aarch64-pc-windows-msvc.zip");
  assert.equal(cliArchiveName("x86_64-pc-windows-msvc"), "flick-x86_64-pc-windows-msvc.zip");
  assert.equal(binaryNameForTarget("flick-vm", "x86_64-unknown-linux-gnu"), "flick-vm");
  assert.equal(binaryNameForTarget("flick-vm", "x86_64-pc-windows-msvc"), "flick-vm.exe");
  assert.throws(() => vmArchiveName("mobile", "x86_64-unknown-linux-gnu"), /unknown VM distribution/);
});

test("runtime-info validation accepts exact distribution services and rejects mismatches", () => {
  for (const dist of ["server", "client", "dev"]) {
    const info = validateRuntimeInfo(
      { schema: 1, distribution: dist, version: "0.5.0", services: [...EXPECTED_SERVICES[dist]] },
      dist,
      "0.5.0",
    );
    assert.equal(info.distribution, dist);
  }
  assert.throws(
    () =>
      validateRuntimeInfo(
        { schema: 1, distribution: "dev", version: "0.5.0", services: EXPECTED_SERVICES.dev },
        "server",
        "0.5.0",
      ),
    /distribution/,
  );
  assert.throws(
    () =>
      validateRuntimeInfo(
        { schema: 1, distribution: "server", version: "0.5.0", services: [...EXPECTED_SERVICES.server, "graphics"] },
        "server",
        "0.5.0",
      ),
    /services/,
  );
});

test("packArchive, checksum verification, and unpack detect tampering and preserve manifests", () => {
  const root = fs.mkdtempSync(path.join(tmpdir(), "flick-vm-archive-test-"));
  try {
    const stage = path.join(root, "stage");
    fs.mkdirSync(stage, { recursive: true });
    const bytes = Buffer.from("#!/bin/sh\necho fake\n");
    fs.writeFileSync(path.join(stage, "flick-vm"), bytes);
    const manifest = buildVmManifest({
      distribution: "server",
      target: "x86_64-unknown-linux-gnu",
      version: "0.5.0",
      binaryName: "flick-vm",
      binaryBytes: bytes,
      runtimeInfo: { schema: 1, distribution: "server", services: EXPECTED_SERVICES.server },
    });
    fs.writeFileSync(path.join(stage, "manifest.json"), JSON.stringify(manifest));

    const archive = path.join(root, vmArchiveName("server", "x86_64-unknown-linux-gnu"));
    const { digest } = packArchive(stage, ["flick-vm", "manifest.json"], archive);
    assert.equal(verifyChecksumFile(archive), digest);

    const out = path.join(root, "unpacked");
    unpackArchive(archive, out);
    const readManifest = JSON.parse(fs.readFileSync(path.join(out, "manifest.json"), "utf8"));
    assert.equal(readManifest.binary_sha256, manifest.binary_sha256);
    assert.equal(readManifest.distribution, "server");

    // Tamper with archive bytes -> checksum verification must fail.
    fs.appendFileSync(archive, Buffer.from([0]));
    assert.throws(() => verifyChecksumFile(archive), /checksum mismatch/);
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});

test("dependency tree validator rejects graphics in server and missing graphics in client/dev", () => {
  validateDistributionDeps("server", new Set(["flick-vm", "flick-vm-host"]));
  assert.throws(
    () => validateDistributionDeps("server", new Set(["flick-vm", "wgpu"])),
    /forbidden graphics\/window crates: wgpu/,
  );
  assert.throws(
    () => validateDistributionDeps("server", new Set(["flick-vm", "winit", "naga"])),
    /winit, naga/,
  );
  validateDistributionDeps("client", new Set(["flick-vm", "wgpu", "winit"]));
  validateDistributionDeps("dev", new Set(["flick-vm", "wgpu", "winit"]));
  assert.throws(
    () => validateDistributionDeps("client", new Set(["flick-vm", "wgpu"])),
    /missing required graphics crates: winit/,
  );
});

test("coverage report separates recording host, software adapter, and real presentation", () => {
  const headless = buildCoverageReport({ softwareGpuRan: true, gpuAdapterLine: "llvmpipe", realPresentation: false });
  assert.equal(headless.recording_host.covered, true);
  assert.equal(headless.software_adapter.covered, true);
  assert.equal(headless.software_adapter.adapter, "llvmpipe");
  assert.equal(headless.real_presentation.covered, false);

  const noGpu = buildCoverageReport({ softwareGpuRan: false, gpuAdapterLine: null, realPresentation: false });
  assert.equal(noGpu.software_adapter.covered, false);
  assert.equal(noGpu.software_adapter.adapter, null);
});
