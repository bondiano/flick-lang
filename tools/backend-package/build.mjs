// The distributed guest uses canonical source paths on every build machine.
// usage: build.mjs <name>, the crate flick-backend-<name> or a VM plugin's;
// writes the core module to target/backend-guest/<name>.core.wasm
import { spawnSync } from "node:child_process";
import { copyFileSync, readFileSync } from "node:fs";
import { homedir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { guestEnvironment, nativeEnvironment } from "./environment.mjs";

const root = resolve(dirname(fileURLToPath(import.meta.url)), "../..");
const backend = process.argv[2];
if (!/^[a-z]+(-[a-z]+)*$/.test(backend ?? "")) throw new Error("usage: build.mjs <name>");
// VM plugins pinned like the backends, by the crate that builds each
const vmPlugins = { "vm-fixture": "flick-test-vm-fixture", "vm-bytes": "flick-test-vm-bytes" };
const crate = vmPlugins[backend] ?? `flick-backend-${backend}`;
const channel = /^channel = "([^"]+)"/m.exec(readFileSync(join(root, "rust-toolchain.toml"), "utf8"))?.[1];
if (!channel) throw new Error("rust-toolchain.toml must pin a compiler channel");
const cargoHome = resolve(process.env.CARGO_HOME ?? join(homedir(), ".cargo"));
const tool = (name) => {
  const result = spawnSync("rustup", ["which", "--toolchain", channel, name], { cwd: root, encoding: "utf8" });
  if (result.error) throw result.error;
  if (result.status !== 0) throw new Error(result.stderr || `cannot locate pinned ${name}`);
  return result.stdout.trim();
};
const cargo = tool("cargo");
const rustc = tool("rustc");
const version = spawnSync(rustc, ["-vV"], { cwd: root, encoding: "utf8" });
if (version.error) throw version.error;
if (version.status !== 0) throw new Error(version.stderr || "cannot inspect the pinned rustc");
const native = nativeEnvironment({ root, cargo, rustc, environment: process.env });
const bootstrap = spawnSync(cargo, ["build", "--locked", "-p", "flick-component-build", "--bin", "flick-guest-rustc"], { cwd: root, env: native, stdio: "inherit" });
if (bootstrap.error) throw bootstrap.error;
if (bootstrap.status !== 0) process.exit(bootstrap.status ?? 1);
const wrapper = join(native.CARGO_TARGET_DIR, "debug", `flick-guest-rustc${process.platform === "win32" ? ".exe" : ""}`);
const env = guestEnvironment({ root, cargoHome, cargo, rustc, wrapper, rustcVersion: version.stdout, environment: process.env });
// Go compiles every module of a cold build in the guest: speed is worth its size there.
const buildArgs = vmPlugins[backend] || backend === "go"
  ? ["--release"]
  : ["--release", "--config", 'profile.release.opt-level="s"'];
for (const [command, extra] of [["build", buildArgs], ["clippy", ["--", "-D", "warnings"]]]) {
  const result = spawnSync(cargo, [command, "-p", crate, "--features", "guest", "--target", "wasm32-unknown-unknown", ...extra], { cwd: root, env, stdio: "inherit" });
  if (result.error) throw result.error;
  if (result.status !== 0) process.exit(result.status ?? 1);
}
const out = join(env.CARGO_TARGET_DIR, "wasm32-unknown-unknown/release");
copyFileSync(join(out, `${crate.replaceAll("-", "_")}.wasm`), join(env.CARGO_TARGET_DIR, `${backend}.core.wasm`));
