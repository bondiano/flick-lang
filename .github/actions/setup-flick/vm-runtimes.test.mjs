// Tests for optional VM runtime archive installation (`vm-runtimes` input
// and bundled `runtimes/dev/` trees) in the Setup Flick action.
//
//   node --test .github/actions/setup-flick/vm-runtimes.test.mjs

import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import path from "node:path";
import { after, before, test } from "node:test";

import { install } from "./install.mjs";
import { parseVmRuntimes, vmRuntimeAsset } from "./vm-runtimes.mjs";

const sha = (bytes) => createHash("sha256").update(bytes).digest("hex");
const TARGET = "x86_64-unknown-linux-gnu";

const makeVmScript = (version, dist) =>
  `#!/bin/sh
if [ "\${1:-}" = "--runtime-info" ]; then
  echo '{"schema":1,"distribution":"${dist}","version":"${version}"}'
  exit 0
fi
echo "flick-vm ${version}"
`;

const makeVmArchive = (version, dist, reportedDist = dist) => {
  const dir = mkdtempSync(path.join(tmpdir(), "flick-vm-rt-fixture-"));
  writeFileSync(path.join(dir, "flick-vm"), makeVmScript(version, reportedDist), { mode: 0o755 });
  writeFileSync(
    path.join(dir, "manifest.json"),
    JSON.stringify({ schema: 1, distribution: dist, version }),
  );
  const file = path.join(dir, `flick-vm-${dist}.tar.gz`);
  execFileSync("tar", ["-czf", file, "-C", dir, "flick-vm", "manifest.json"], { stdio: "ignore" });
  return readFileSync(file);
};

const makeCliArchiveWithDevRuntime = (version) => {
  const dir = mkdtempSync(path.join(tmpdir(), "flick-cli-rt-fixture-"));
  writeFileSync(path.join(dir, "flick"), `#!/bin/sh\necho "flick ${version}"\n`, { mode: 0o755 });
  writeFileSync(path.join(dir, "flick-vm"), makeVmScript(version, "dev"), { mode: 0o755 });
  mkdirSync(path.join(dir, "runtimes", "dev"), { recursive: true });
  writeFileSync(path.join(dir, "runtimes", "dev", "flick-vm"), makeVmScript(version, "dev"), {
    mode: 0o755,
  });
  const file = path.join(dir, "flick.tar.gz");
  execFileSync("tar", ["-czf", file, "-C", dir, "flick", "flick-vm", "runtimes"], {
    stdio: "ignore",
  });
  return readFileSync(file);
};

const cliArchive = makeCliArchiveWithDevRuntime("0.4.0");
const serverArchive = makeVmArchive("0.4.0", "server");
const clientArchive = makeVmArchive("0.4.0", "client");
const wrongDistArchive = makeVmArchive("0.4.1", "server", "dev");

const routes = {
  [`/owner/repo/releases/download/v0.4.0/flick-${TARGET}.tar.gz`]: { body: cliArchive },
  [`/owner/repo/releases/download/v0.4.0/flick-${TARGET}.tar.gz.sha256`]: {
    body: Buffer.from(`${sha(cliArchive)}  flick-${TARGET}.tar.gz\n`),
  },
  [`/owner/repo/releases/download/v0.4.0/flick-vm-server-${TARGET}.tar.gz`]: {
    body: serverArchive,
  },
  [`/owner/repo/releases/download/v0.4.0/flick-vm-server-${TARGET}.tar.gz.sha256`]: {
    body: Buffer.from(`${sha(serverArchive)}  flick-vm-server-${TARGET}.tar.gz\n`),
  },
  [`/owner/repo/releases/download/v0.4.0/flick-vm-client-${TARGET}.tar.gz`]: {
    body: clientArchive,
  },
  [`/owner/repo/releases/download/v0.4.0/flick-vm-client-${TARGET}.tar.gz.sha256`]: {
    body: Buffer.from(`${sha(clientArchive)}  flick-vm-client-${TARGET}.tar.gz\n`),
  },
  [`/owner/repo/releases/download/v0.4.1/flick-${TARGET}.tar.gz`]: {
    body: makeCliArchiveWithDevRuntime("0.4.1"),
  },
  [`/owner/repo/releases/download/v0.4.1/flick-vm-server-${TARGET}.tar.gz`]: {
    body: wrongDistArchive,
  },
};
routes[`/owner/repo/releases/download/v0.4.1/flick-${TARGET}.tar.gz.sha256`] = {
  body: Buffer.from(
    `${sha(routes[`/owner/repo/releases/download/v0.4.1/flick-${TARGET}.tar.gz`].body)}  flick-${TARGET}.tar.gz\n`,
  ),
};
routes[`/owner/repo/releases/download/v0.4.1/flick-vm-server-${TARGET}.tar.gz.sha256`] = {
  body: Buffer.from(`${sha(wrongDistArchive)}  flick-vm-server-${TARGET}.tar.gz\n`),
};

let server;
let base;
let archiveDownloads = 0;

before(async () => {
  server = createServer((req, res) => {
    const route = routes[req.url ?? ""];
    if (!route) {
      res.writeHead(404);
      res.end("not found");
      return;
    }
    if ((req.url ?? "").endsWith(".tar.gz")) archiveDownloads += 1;
    res.writeHead(200, { "content-type": "application/octet-stream" });
    res.end(route.body);
  });
  await new Promise((ready) => server.listen(0, "127.0.0.1", ready));
  base = `http://127.0.0.1:${server.address().port}`;
});

after(() => server.close());

const envFor = (overrides = {}) => {
  const dir = mkdtempSync(path.join(tmpdir(), "flick-vm-rt-action-"));
  return {
    INPUT_VERSION: "v0.4.0",
    INPUT_REPOSITORY: "owner/repo",
    INPUT_INSTALL_DIR: path.join(dir, "cache"),
    INPUT_TOKEN: "",
    GITHUB_PATH: path.join(dir, "github_path"),
    GITHUB_OUTPUT: path.join(dir, "github_output"),
    FLICK_ACTION_BASE: base,
    FLICK_ACTION_API: "",
    FLICK_ACTION_PLATFORM: "linux",
    FLICK_ACTION_ARCH: "x64",
    ...overrides,
  };
};

test("parseVmRuntimes accepts deduplicated server, client, dev and refuses invalid values", () => {
  assert.deepEqual(parseVmRuntimes(""), []);
  assert.deepEqual(parseVmRuntimes("server, client, server"), ["server", "client"]);
  assert.deepEqual(parseVmRuntimes("dev"), ["dev"]);
  for (const bad of ["mobile", "server; rm -rf /", "server,", "unknown"]) {
    assert.throws(() => parseVmRuntimes(bad), /`vm-runtimes` must list only/, bad);
  }
  assert.equal(
    vmRuntimeAsset("server", { target: TARGET, archive: "tar.gz" }),
    `flick-vm-server-${TARGET}.tar.gz`,
  );
  assert.equal(
    vmRuntimeAsset("client", { target: "x86_64-pc-windows-msvc", archive: "zip" }),
    "flick-vm-client-x86_64-pc-windows-msvc.zip",
  );
});

test("install unpacks bundled runtimes/dev and downloads requested server/client runtimes side by side", async () => {
  const env = envFor({ INPUT_VM_RUNTIMES: "server,client" });
  const beforeCount = archiveDownloads;
  const { directory } = await install({ env, log: () => {} });

  assert.equal(archiveDownloads - beforeCount, 3, "cli + server + client archives");
  for (const dist of ["dev", "server", "client"]) {
    const bin = path.join(directory, "runtimes", dist, "flick-vm");
    assert.ok(existsSync(bin), `missing ${bin}`);
    const info = JSON.parse(execFileSync(bin, ["--runtime-info"], { encoding: "utf8" }));
    assert.equal(info.distribution, dist);
  }
  assert.ok(existsSync(path.join(directory, "runtimes", "server", "manifest.json")));

  // Re-running reuses all cached runtimes without downloading again.
  const cachedCount = archiveDownloads;
  await install({ env, log: () => {} });
  assert.equal(archiveDownloads, cachedCount, "cached VM runtimes are not re-downloaded");
});

test("install rejects a VM runtime whose --runtime-info mismatches the requested distribution", async () => {
  const env = envFor({ INPUT_VERSION: "v0.4.1", INPUT_VM_RUNTIMES: "server" });
  await assert.rejects(
    install({ env, log: () => {} }),
    /reported `dev`, expected `server`/,
  );
  assert.equal(existsSync(env.GITHUB_PATH), false, "no PATH written on runtime failure");
});
