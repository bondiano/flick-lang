#!/usr/bin/env node
// Shared native backend conformance harness (#494 / N5).
//
// Verifies the official `flick/native` component end-to-end across:
// 1. Cross-engine semantic oracles & fault-injection mutations (native + wasm32 + JS/Go/VM)
// 2. Independent foreign C99 ABI, CPS, boundary, 32/64-bit layout & symbol audits
// 3. Multi-module semantic suite in debug & release, offline mode & cache determinism
// 4. T2 explicit target-support profile validation & early diagnostics
// 5. Missing/disallowed host toolchain failure diagnostics with zero partial artifacts
// 6. AArch64 cross-codegen ELF64 object verification (explicitly reporting skipped native exec on x86_64)
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { arch, platform } from "node:os";
import { dirname, join, resolve } from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const root = resolve(dirname(fileURLToPath(import.meta.url)), "../..");
const compiler = resolve(process.argv[2] ?? join(root, "target/debug/flick"));
const skipCrossEngine = process.argv.includes("--skip-cross-engine");

export function sha256File(path) {
  return createHash("sha256").update(readFileSync(path)).digest("hex");
}

export function isElf64Aarch64(bytes) {
  return (
    bytes.length >= 20 &&
    bytes[0] === 0x7f &&
    bytes[1] === 0x45 &&
    bytes[2] === 0x4c &&
    bytes[3] === 0x46 &&
    bytes[4] === 2 &&
    bytes.readUInt16LE(18) === 183
  );
}

function run(cmd, args, opts = {}) {
  const res = spawnSync(cmd, args, { encoding: "utf8", maxBuffer: 16 << 20, ...opts });
  if (res.error) throw res.error;
  return res;
}

function mustPass(cmd, args, label, opts = {}) {
  const res = run(cmd, args, opts);
  assert.equal(
    res.status,
    0,
    `${label} failed (status=${res.status}):\nSTDOUT:\n${res.stdout}\nSTDERR:\n${res.stderr}`,
  );
  return res;
}

function createSemanticProject(dir) {
  mkdirSync(join(dir, "src"), { recursive: true });
  writeFileSync(
    join(dir, "flick.toml"),
    `schema-version = 1

[project]
kind = "app"
entry = "Main"
source-dir = "src"

[build]
target = "native"
environment = "native/linux-x86_64"

[tools]
"flick/native" = ["opt", "llc", "clang", "wasm-ld"]

[dependencies]
std = "0.5.0"
`,
  );
  writeFileSync(
    join(dir, "src/Math.fl"),
    `module Math exposing (step_sum, eval_order)

step_sum : Int -> Int -> Int
let rec step_sum n acc =
  if n <= 0 then acc else step_sum (n - 1) (acc + n)

eval_order : Int -> Int
let eval_order x =
  let a = x * 3
  let b = a - 5
  (b * 2) + (7 / 0) + (-7 / 2) + (-7 % 2)
`,
  );
  writeFileSync(
    join(dir, "src/Main.fl"),
    `module Main exposing (main)

import Host
import Int
import Math exposing (step_sum, eval_order)

type Box = Empty | Pair Int Int

sum_box : Box -> Int
let sum_box b =
  match b with
  | Empty -> 0
  | Pair x y -> x + y

effect Accum =
  control add : Int -> Int

run_effect : Int -> Int
let run_effect seed =
  try
    let a = Accum.add seed
    let b = Accum.add (a + 1)
    b
  with
  | Accum.add x ->
    let rest = resume (x + 10)
    rest + 1

main : Unit ->{IO} Unit
let main () =
  let s = step_sum 100 0
  let o = eval_order 10
  let bx = sum_box (Pair 17 25)
  let ef = run_effect 5
  Host.raw_stdout_line (Int.to_string (s + o + bx + ef))
`,
  );
}

// Independent analytical expected result for Main.main:
// - step_sum 100 0 = 5050
// - eval_order 10: a=30, b=25, b*2=50, 7/0=0, -7/2=-3, -7%2=-1 => 46
// - sum_box (Pair 17 25) = 42
// - run_effect 5: add(5)->15, add(16)->26, returns 26, unwind +1 (second), +1 (first) => 28
// Total = 5050 + 46 + 42 + 28 = 5166.
const EXPECTED_MAIN_EXIT_OR_VALUE = 5166;

async function main() {
  const env = { ...process.env, FLICK_STD_PATH: join(root, "packages/std") };
  const tmpRoot = join(root, "target/tmp");
  mkdirSync(tmpRoot, { recursive: true });
  const work = mkdtempSync(join(tmpRoot, "native-conformance-n5-"));

  try {
    // 1. Shared cross-engine semantic oracles & fault-injection suite.
    if (!skipCrossEngine) {
      mustPass("node", [join(root, "tools/backend-conformance/cross_engine.mjs"), compiler], "cross_engine", {
        cwd: root,
        env,
      });
      console.log("[N5 1/6] cross-engine semantic suite & mutations: PASS");
    }

    // 2. Independent foreign C99 ABI, CPS, boundary & 32/64-bit symbol audit.
    mustPass("node", [join(root, "backends/native/runtime/tests/run.mjs")], "c99 runtime consumer", {
      cwd: root,
      env,
    });
    console.log("[N5 2/6] foreign C99 ABI / CPS / boundary / layout / symbol audit: PASS");

    // 3. Multi-module semantic project: debug + release + offline + cache determinism.
    const proj = join(work, "proj");
    createSemanticProject(proj);
    for (const profile of ["debug", "release"]) {
      const outDir = join(work, `dist-${profile}`);
      const b1 = mustPass(
        compiler,
        ["--offline", "--project", proj, "build", "--target", "native", "--profile", profile, "--out-dir", outDir],
        `native build (${profile}, cold)`,
        { env },
      );
      void b1;
      const exe = join(outDir, "app");
      assert.ok(existsSync(exe), `missing native executable at ${exe}`);
      const h1 = sha256File(exe);
      const exec1 = mustPass(exe, [], `native exec (${profile})`, { env });
      assert.equal(exec1.stdout.trim(), String(EXPECTED_MAIN_EXIT_OR_VALUE), `${profile}: unexpected stdout`);

      // Repeat offline build hits cache and preserves identical artifact bytes & output.
      mustPass(
        compiler,
        ["--offline", "--project", proj, "build", "--target", "native", "--profile", profile, "--out-dir", outDir],
        `native build (${profile}, cached)`,
        { env },
      );
      const h2 = sha256File(exe);
      assert.equal(h2, h1, `${profile}: cached rebuild changed executable hash`);
      const exec2 = mustPass(exe, [], `native cached exec (${profile})`, { env });
      assert.equal(exec2.stdout.trim(), String(EXPECTED_MAIN_EXIT_OR_VALUE));
      console.log(`[N5 3/6] semantic project (${profile}, offline + cached): PASS (stdout=${EXPECTED_MAIN_EXIT_OR_VALUE}, sha256=${h1.slice(0, 12)})`);
    }

    // 4. T2 explicit target-support profiles & early rejection of unsupported host I/O / triples.
    mustPass(
      compiler,
      ["--offline", "--project", proj, "check", "--target", "native", "--environment", "native/linux-x86_64"],
      "T2 check linux-x86_64",
      { env },
    );
    const wasmHostIo = run(
      compiler,
      ["--offline", "--project", proj, "check", "--target", "native", "--environment", "native/wasm32"],
      { env },
    );
    assert.notEqual(wasmHostIo.status, 0, "freestanding native/wasm32 check must refuse host stdout");
    assert.match(`${wasmHostIo.stdout}\n${wasmHostIo.stderr}`, /P012|wasm32|raw_stdout_line/);

    const pureProj = join(work, "pure-wasm32");
    mkdirSync(join(pureProj, "src"), { recursive: true });
    writeFileSync(
      join(pureProj, "flick.toml"),
      `schema-version = 1

[project]
kind = "lib"
source-dir = "src"

[build]
target = "native"
environment = "native/wasm32"
`,
    );
    writeFileSync(
      join(pureProj, "src/Pure.fl"),
      "module Pure exposing (add)\nadd : Int -> Int -> Int\nlet add a b = a + b\n",
    );
    mustPass(
      compiler,
      ["--offline", "--project", pureProj, "check", "--target", "native", "--environment", "native/wasm32"],
      "T2 check pure wasm32",
      { env },
    );
    const badTriple = run(
      compiler,
      [
        "--offline",
        "--project",
        proj,
        "build",
        "--target",
        "native",
        "--triple",
        "riscv64-unknown-none",
        "--out-dir",
        join(work, "dist-bad-triple"),
      ],
      { env },
    );
    assert.notEqual(badTriple.status, 0, "unsupported triple must fail");
    assert.match(`${badTriple.stdout}\n${badTriple.stderr}`, /P012|unsupported LLVM target triple/);
    assert.ok(!existsSync(join(work, "dist-bad-triple/app")), "unsupported triple must emit no executable");
    console.log("[N5 4/6] T2 target-support profile checks & unsupported triple refusal: PASS");

    // 5. Toolchain failure path (standalone file without --allow-tool opt) -> explicit diagnostic, zero artifacts.
    const noToolDir = join(work, "dist-no-tool");
    const singleFile = join(work, "Single.fl");
    writeFileSync(
      singleFile,
      "module Single exposing (main)\n\nimport Host\nimport Int\n\nmain : Unit ->{IO} Unit\nlet main () = Host.raw_stdout_line (Int.to_string (7 + 35))\n",
    );
    const noTool = run(
      compiler,
      ["--offline", "build", "--target", "native", "--out-dir", noToolDir, singleFile],
      { env },
    );
    assert.notEqual(noTool.status, 0, "missing allowed host tool must fail");
    assert.match(`${noTool.stdout}\n${noTool.stderr}`, /P012|P051|allow-tool|requires pinned host tool/);
    assert.ok(!existsSync(join(noToolDir, "app")), "toolchain failure must leave zero executable");
    console.log("[N5 5/6] toolchain refusal diagnostic & zero partial artifact: PASS");

    // 6. AArch64 cross-codegen ELF64 object check (never claims execution on x86_64 host).
    const aarchProj = join(work, "aarch64-proj");
    mkdirSync(join(aarchProj, "src"), { recursive: true });
    writeFileSync(
      join(aarchProj, "flick.toml"),
      `schema-version = 1

[project]
kind = "app"
entry = "Main"
source-dir = "src"

[build]
target = "native"
environment = "native/linux-aarch64"

[tools]
"flick/native" = ["opt", "llc"]

[dependencies]
std = "0.5.0"
`,
    );
    writeFileSync(
      join(aarchProj, "src/Main.fl"),
      "module Main exposing (main)\n\nimport Host\nimport Int\n\nmain : Unit ->{IO} Unit\nlet main () = Host.raw_stdout_line (Int.to_string (7 + 35))\n",
    );
    const aarchOut = join(work, "dist-aarch64");
    mustPass(
      compiler,
      [
        "--offline",
        "--project",
        aarchProj,
        "build",
        "--target",
        "native",
        "--triple",
        "aarch64-unknown-linux-gnu",
        "--out-dir",
        aarchOut,
      ],
      "aarch64 cross-codegen object",
      { env },
    );
    const aarchObj = join(aarchOut, "module.o");
    assert.ok(existsSync(aarchObj), "expected aarch64 module.o");
    assert.ok(isElf64Aarch64(readFileSync(aarchObj)), "module.o must be ELF64 EM_AARCH64");
    const execNote =
      arch() === "arm64" && platform() === "linux"
        ? "native host matches aarch64"
        : `SKIPPED execution (host is ${platform()}-${arch()}; real aarch64 runner required before declaring full support)`;
    console.log(`[N5 6/6] aarch64-unknown-linux-gnu ELF64 cross-codegen: PASS (${execNote})`);
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
}

if (resolve(process.argv[1] ?? "") === fileURLToPath(import.meta.url)) {
  await main();
}
