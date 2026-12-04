import assert from "node:assert/strict";
import { cpSync, existsSync, mkdirSync, readFileSync, readdirSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import path from "node:path";
import { prepareConsumer } from "../../examples/typed-dsl/consumer.mjs";
import { execute, isolatedEnv, order, repo } from "./common.mjs";

export function measureCli({ bin, components, scratch, plan, rows }) {
  for (const command of ["check", "build"]) {
    for (let iteration = 0; iteration < plan.cli; iteration++) {
      for (const guest of order(iteration)) {
        const dir = path.join(scratch, `cli-${command}-${iteration}-${guest}`);
        const app = prepareConsumer(dir, components[guest]);
        const env = isolatedEnv(dir);
        const args = ["--offline", command];
        for (const phase of ["cli-cold", "cli-warm"]) {
          const result = execute(bin, args, app, env);
          rows.push({ guest, phase, hook: command, iteration, ns: result.ns });
          if (command === "build") assert.ok(existsSync(path.join(app, "dist/Main.js")), "missing JS entry");
        }
        const { stdout } = execute(bin, ["--offline", "expand"], app, env);
        assert.match(stdout, /PositiveDsl\.positive\s+\(?42\b/, "consumer must expand the installed guest");
        rmSync(dir, { recursive: true });
      }
    }
  }
}

function authorWorkspace(scratch) {
  const root = path.join(scratch, "authors");
  const guest = path.join(root, "examples/typed-dsl/plugin");
  mkdirSync(guest, { recursive: true });
  // Keep the exact workspace membership, release profile and lockfile. Only
  // the two leaf projects are mutable; Cargo writes into its own target dir.
  for (const entry of readdirSync(repo, { withFileTypes: true })) {
    if (entry.isDirectory() && !entry.name.startsWith(".") && !["target", "examples", "node_modules"].includes(entry.name)) {
      symlinkSync(path.join(repo, entry.name), path.join(root, entry.name), "junction");
    }
  }
  for (const file of ["Cargo.toml", "Cargo.lock", "rust-toolchain.toml"]) cpSync(path.join(repo, file), path.join(root, file));
  const source = path.join(repo, "examples/typed-dsl/plugin");
  for (const relative of ["Cargo.toml", "src", "flick/flick.toml", "flick/src"]) {
    cpSync(path.join(source, relative), path.join(guest, relative), { recursive: true });
  }
  return guest;
}

export function measureAuthors({ bin, scratch, plan, rows }) {
  const guest = authorWorkspace(scratch);
  const env = isolatedEnv(path.join(scratch, "author-cache"));
  const cargo = execute("rustup", ["which", "cargo"]).stdout.trim();
  const rustc = execute("rustup", ["which", "rustc"]).stdout.trim();
  const rustEnv = { ...env, CARGO_TARGET_DIR: path.join(scratch, "rust-target"), RUSTC: rustc, RUSTC_WRAPPER: "", RUSTC_WORKSPACE_WRAPPER: "", CARGO_INCREMENTAL: "0" };
  const leaf = { rust: path.join(guest, "src/lib.rs"), flick: path.join(guest, "flick/src/Validation/Guest.fl") };
  const originals = Object.fromEntries(Object.entries(leaf).map(([name, file]) => [name, readFileSync(file, "utf8")]));
  function build(name, fresh) {
    if (name === "rust") {
      const args = ["build", "--locked", "--offline", "--release", "--target", "wasm32-wasip2", "--features", "guest", "--message-format=json"];
      const measured = execute(cargo, args, guest, rustEnv);
      const artifacts = measured.stdout.trim().split("\n").map((line) => JSON.parse(line)).filter((row) => row.reason === "compiler-artifact");
      const artifact = artifacts.find((row) => row.target.name === "flick_example_typed_dsl");
      assert.ok(artifact?.filenames.some((file) => file.endsWith(".wasm") && existsSync(file)), "missing Rust guest artifact");
      if (fresh !== undefined) {
        assert.equal(artifact.fresh, fresh, "unexpected Rust author crate freshness");
        assert.ok(artifacts.filter((row) => row !== artifact).every((row) => row.fresh), "Rust dependency recompiled during a sample");
      }
      return measured.ns;
    }
    const dir = path.join(guest, "flick");
    const result = execute(bin, ["--offline", "--timings", "build", "--profile", "release"], dir, env);
    assert.ok(existsSync(path.join(dir, "dist/component.wasm")), "missing Flick guest artifact");
    if (fresh !== undefined) {
      const log = result.stderr + result.stdout;
      assert.match(log, fresh ? /Restoring cached artifacts/ : /Emitting backend output/, "unexpected Flick author cache path");
    }
    return result.ns;
  }
  build("rust");
  build("flick");
  for (let iteration = 0; iteration < plan.author; iteration++) {
    for (const name of order(iteration)) {
      writeFileSync(leaf[name], `${originals[name]}\n// Benchmark revision ${iteration}\n`);
      for (const [phase, fresh] of [["author-rebuild", false], ["author-noop", true]]) {
        const ns = build(name, fresh);
        rows.push({ guest: name, phase, hook: "release", iteration, ns });
      }
    }
  }
}
