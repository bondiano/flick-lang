// Build each distribution independently. Cargo reuses the target directory,
// so stage the executable before starting the next build.
import assert from "node:assert/strict";
import { execFileSync, spawn, spawnSync } from "node:child_process";
import { once } from "node:events";
import { copyFileSync, cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { createInterface } from "node:readline";
import { probeOutbound } from "./runtime-outbound.mjs";
import { verifyQuickbins } from "../../flick/tests/cli/vm_exe/distributions.mjs";

const suffix = process.platform === "win32" ? ".exe" : "";
const root = resolve(import.meta.dirname, "../..");
const stage = mkdtempSync(join(tmpdir(), "flick vm matrix "));
const env = { ...process.env, FLICK_STD_PATH: join(root, "packages/std") };
delete env.FLICK_VM_BIN;
delete env.DISPLAY;
delete env.WAYLAND_DISPLAY;

function build(name, destination, features = []) {
  const args = ["build", "--locked", "--message-format=json-render-diagnostics", "-p", name, "--bin", name, ...features];
  const output = execFileSync("cargo", args, { cwd: root, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"], maxBuffer: 32 << 20 });
  const result = output.trim().split("\n").map(line => JSON.parse(line))
    .find(msg => msg.target?.name === name && msg.executable);
  assert(result, `missing ${name} artifact`);
  mkdirSync(destination, { recursive: true });
  const staged = join(destination, name + suffix);
  copyFileSync(result.executable, staged);
  return { staged, features: result.features };
}

function run(binary, args, cwd = stage) {
  const timeout = args[0] === "build" ? 180_000 : 60_000;
  return execFileSync(binary, args, { cwd, env, encoding: "utf8", timeout });
}

async function probeListener(runtime, args) {
  const server = spawn(runtime, args, { cwd: stage, env, stdio: ["ignore", "pipe", "inherit"], timeout: 30_000 });
  const exited = once(server, "exit");
  const lines = createInterface({ input: server.stdout });
  try {
    const { value: line } = await lines[Symbol.asyncIterator]().next();
    assert.match(line ?? "", /^listening on http:\/\/127\.0\.0\.1:\d+$/);
    const url = line.slice("listening on ".length);
    const response = await fetch(url + "/close", { method: "POST", signal: AbortSignal.timeout(10_000) });
    assert.equal(response.status, 200);
    assert.equal(await response.text(), "scope released");
    assert.deepEqual(await exited, [0, null]);
  } finally {
    lines.close();
    if (server.exitCode === null) server.kill();
  }
}

async function probeImages(command, args, distribution, { pure, listener }) {
  assert.equal(run(command, [...args, pure]), "");
  if (distribution === "server" || distribution === "dev") {
    await probeListener(command, [...args, listener]);
    return;
  }
  const denied = spawnSync(command, [...args, listener], { cwd: stage, env, encoding: "utf8", timeout: 15_000 });
  assert.equal(denied.status, 1, denied.stderr);
  assert.equal(denied.stdout, "");
  assert.match(denied.stderr, /http-listener/);
  assert(denied.stderr.includes(distribution), denied.stderr);
}

// These probes stop at service or permission checks and need no display.
function checkRefusal(command, args, expected, cwd = stage) {
  const timeout = args[0] === "build" ? 180_000 : 30_000;
  const result = spawnSync(command, args, { cwd, env, encoding: "utf8", timeout });
  assert.equal(result.status, 1, result.stderr);
  assert.equal(result.stdout, "");
  for (const part of expected) assert(result.stderr.includes(part), result.stderr);
}

function inspect(runtime, distribution, features) {
  const info = JSON.parse(run(runtime, ["--runtime-info"]));
  assert.equal(info.schema, 1);
  assert.equal(info.distribution, distribution);
  assert.equal(info.native_regions, features.includes("native-regions"));
  assert.deepEqual(info.tiers, ["reference", "engine"]);
  assert.equal(info.platform.os, { darwin: "macos", win32: "windows" }[process.platform] ?? process.platform);
  assert.equal(info.platform.arch, { arm64: "aarch64", x64: "x86_64" }[process.arch] ?? process.arch);
  const listener = distribution === "server" || distribution === "dev";
  const window = distribution === "client" || distribution === "dev";
  const mobile = distribution === "mobile";
  assert.equal(features.includes("http"), listener);
  assert.equal(features.includes("native-regions"), !mobile);
  assert.equal(features.includes("native-host"), !mobile);
  assert.equal(features.includes("ffi"), !mobile);
  assert.deepEqual(features.filter(f => f.startsWith("dist-")), ["dist-" + distribution]);
  const services = mobile ? [] : ["native-host", "host-bridge", "native-ffi"];
  for (const feature of ["graphics", "window"]) {
    assert.equal(features.includes(feature), window);
  }
  if (window) services.push("graphics", "window", "input");
  if (listener) services.push("http-listener");
  assert.deepEqual(info.services.sort(), services.sort());
  console.log(distribution, info.services.join(", "));
  return [info.host_abi, info.compiler_hash, info.image_format, info.memory_ir_hash];
}

try {
  // This build has enough host support for a client, but no HTTP listener.
  // Build it first so that the normal CLI is restored by the next invocation.
  const { staged: reduced } = build("flick", join(stage, "reduced"),
    ["--no-default-features", "--features", "vm"]);
  const { staged: flick } = build("flick", stage);
  const fixture = join(stage, "http");
  cpSync(join(root, "vm/tests/http/src"), join(fixture, "src"), { recursive: true });
  copyFileSync(join(root, "vm/tests/http/flick.toml"), join(fixture, "flick.toml"));
  writeFileSync(join(stage, "Pure.fl"), "module Pure exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n");
  const demo = join(stage, "window");
  cpSync(join(root, "examples/vm-window/src"), join(demo, "src"), { recursive: true });
  const manifest = readFileSync(join(root, "examples/vm-window/flick.toml"), "utf8")
    .replace("../../packages/vm-host", join(root, "packages/vm-host").replaceAll("\\", "/"));
  writeFileSync(join(demo, "flick.toml"), manifest);
  run(flick, ["build", "--offline", "--runtime", "client", "--out-dir", "out"], demo);
  const windowImage = join(demo, "out/main.fvm");
  const triangle = join(stage, "triangle");
  cpSync(join(root, "examples/vm-triangle/src"), join(triangle, "src"), { recursive: true });
  const triManifest = readFileSync(join(root, "examples/vm-triangle/flick.toml"), "utf8")
    .replace("../../packages/vm-host", join(root, "packages/vm-host").replaceAll("\\", "/"));
  writeFileSync(join(triangle, "flick.toml"), triManifest);
  const triMainPath = join(triangle, "src/App/Main.fl");
  const triMain = readFileSync(triMainPath, "utf8");
  writeFileSync(
    triMainPath,
    triMain.replace("let main () =\n", 'let main () =\n  Platform.stdout_line "MARKER:triangle"\n'),
  );
  run(flick, ["build", "--offline", "--runtime", "client", "--out-dir", "out"], triangle);
  const triangleImage = join(triangle, "out/main.fvm");
  const fixtures = ["debug", "release"].map(profile => {
    const build = ["build", "--offline", "--target", "vm", "--profile", profile, "--out-dir", profile];
    run(flick, [...build, "Pure.fl"]);
    run(flick, build, fixture);
    return {
      pure: join(stage, profile, "main.fvm"),
      listener: join(fixture, profile, "server.fvm"),
    };
  });
  const { pure } = fixtures[0];
  const runVM = ["run", "--offline", "--target", "vm"];
  assert.equal(run(reduced, [...runVM, "--runtime", "client", pure]), "");
  for (const dist of ["server", "dev"]) {
    const result = spawnSync(reduced, [...runVM, "--runtime", dist, pure], { cwd: stage, env, encoding: "utf8", timeout: 15_000 });
    assert.equal(result.status, 1, result.stderr);
    assert.equal(result.stdout, "");
    assert.match(result.stderr, /unavailable/);
    assert(result.stderr.includes(dist));
  }
  let contract;
  for (const dist of ["server", "client", "mobile", "dev"]) {
    const { staged: runtime, features } = build("flick-vm", join(stage, "runtimes", dist),
      ["--no-default-features", "--features", "dist-" + dist]);
    const current = inspect(runtime, dist, features);
    if (dist === "mobile") {
      checkRefusal(runtime, ["run", "--native", "on", pure], [dist, "--native on"]);
    }
    if (dist === "server" || dist === "mobile") {
      checkRefusal(runtime, ["run", windowImage], [dist, "does not provide service", "Vm."]);
      checkRefusal(runtime, ["run", triangleImage], [dist, "does not provide service", "Vm."]);
      checkRefusal(flick, ["build", "--offline", "--runtime", dist, "--exe"], [dist, "Vm."], demo);
      checkRefusal(flick, ["build", "--offline", "--runtime", dist, "--exe"], [dist, "Vm."], triangle);
    } else {
      for (const cap of ["graphics", "window", "input"]) {
        checkRefusal(runtime, ["run", "--deny", cap, windowImage], ["denied", cap]);
        checkRefusal(runtime, ["run", "--deny", cap, triangleImage], ["denied", cap]);
      }
      // Building an executable replaces the output directory. Keep the
      // original .fvm for the next distribution's denial checks.
      const bin = "bin-" + dist;
      run(flick, ["build", "--offline", "--runtime", dist, "--exe", "--out-dir", bin,
        "--deny-capability", "input"], demo);
      checkRefusal(join(demo, bin, "flick-main" + suffix), [], ["denied", "input"]);
      const triBin = "bin-" + dist;
      run(flick, ["build", "--offline", "--runtime", dist, "--exe", "--out-dir", triBin], triangle);
      const relocatedTri = join(stage, `triangle-${dist}${suffix}`);
      copyFileSync(join(triangle, triBin, "flick-main" + suffix), relocatedTri);
      if (process.env.FLICK_TEST_GPU) {
        const triOut = run(relocatedTri, ["--offscreen"], stage);
        assert(triOut.includes("offscreen ok: interior="), triOut);
      }
    }
    contract ??= current;
    assert.deepEqual(current, contract);
    if (dist === "client") await probeOutbound(stage, flick, runtime, env);
    for (const images of fixtures) {
      for (const tier of ["reference", "engine"]) {
        await probeImages(runtime, ["run", "--tier", tier], dist, images);
        await probeImages(flick, [...runVM, "--runtime", dist, "--tier", tier], dist, images);
      }
    }
  }
  verifyQuickbins(stage, flick, reduced, env);
} finally {
  rmSync(stage, { recursive: true, force: true });
}
