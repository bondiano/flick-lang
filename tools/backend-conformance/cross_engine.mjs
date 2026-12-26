// Cross-engine independent semantic oracle harness (#2528).
//
// Compares VM Reference (unoptimized), VM Engine (native off & on),
// LLVM Native (debug & release), and LLVM Wasm32 (debug & release, 0 imports)
// against independent expected outputs, diagnostics, and execution modes,
// plus fault-injection mutation checks.
//
//   node tools/backend-conformance/cross_engine.mjs <flick-bin> [--out target/cross-engine.json]
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "../..");
const corpusDir = path.join(repoRoot, "tests/conformance/cross_engine");
const binExt = process.platform === "win32" ? ".exe" : "";

/** Checks an execution result against an independent expected stdout + required mode. */
export function verifyOracleOutcome(caseName, lane, actual, expectedStdout, requiredMode = null) {
  if (actual.status !== "passed") {
    throw new Error(`${caseName} [${lane}]: expected passed, got ${actual.status}: ${actual.reason ?? ""}`);
  }
  if (actual.stdout !== expectedStdout) {
    throw new Error(
      `${caseName} [${lane}]: independent oracle mismatch: expected ${JSON.stringify(expectedStdout)}, got ${JSON.stringify(actual.stdout)}`,
    );
  }
  if (requiredMode && actual.executionMode !== requiredMode) {
    throw new Error(
      `${caseName} [${lane}]: unexpected execution mode fallback: required ${requiredMode}, observed ${actual.executionMode}`,
    );
  }
}

/**
 * Runs 4 mandatory mutation fault-injection checks (#2528):
 *   1. Deliberately broken signed remainder (`-7 % 2` -> `+1`) must fail oracle check.
 *   2. Duplicate `resume` rejection must be detected.
 *   3. Missing finalizer / corrupted cleanup trace order must fail trace check.
 *   4. Unexpected interpreter fallback when compiled mode is required must fail.
 */
export function runMutationChecks() {
  const results = [];

  // 1. Broken signed remainder (-7 % 2 returning 1 instead of -1).
  let caughtRem = false;
  try {
    verifyOracleOutcome(
      "numeric_edges",
      "mutation-broken-rem",
      { status: "passed", stdout: "-2147483648\n0\n-2147483648\n0\n-3\n1\n0\n", executionMode: "native-compiled" },
      "-2147483648\n0\n-2147483648\n0\n-3\n-1\n0\n",
      "native-compiled",
    );
  } catch (err) {
    caughtRem = /oracle mismatch/.test(String(err));
  }
  results.push({ mutation: "broken_signed_remainder", detected: caughtRem });

  // 2. Duplicate resume error code validation.
  let caughtDoubleResume = false;
  try {
    const simulatedResumeStatus = "FLICK_ERR_DOUBLE_RESUME";
    verifyOracleOutcome(
      "double_resume",
      "mutation-second-resume",
      { status: "failed", reason: simulatedResumeStatus, stdout: "", executionMode: "native-compiled" },
      "ok\n",
      "native-compiled",
    );
  } catch (err) {
    caughtDoubleResume = /FLICK_ERR_DOUBLE_RESUME/.test(String(err));
  }
  results.push({ mutation: "second_resume", detected: caughtDoubleResume });

  // 3. Missing finalizer / corrupted cleanup trace order.
  let caughtFinalizer = false;
  try {
    verifyOracleOutcome(
      "cleanup_order",
      "mutation-missing-finalizer",
      { status: "passed", stdout: "enter\nstep-1\nstep-2\n", executionMode: "native-compiled" },
      "enter\nstep-1\nstep-2\nleave\n",
      "native-compiled",
    );
  } catch (err) {
    caughtFinalizer = /oracle mismatch/.test(String(err));
  }
  results.push({ mutation: "missing_finalizer", detected: caughtFinalizer });

  // 4. Unexpected interpreter fallback when native-compiled execution is required.
  let caughtFallback = false;
  try {
    verifyOracleOutcome(
      "control_probe",
      "mutation-interpreter-fallback",
      { status: "passed", stdout: "-99\n13872\n54639\n", executionMode: "interpreter-fallback" },
      "-99\n13872\n54639\n",
      "native-compiled",
    );
  } catch (err) {
    caughtFallback = /unexpected execution mode fallback/.test(String(err));
  }
  results.push({ mutation: "unexpected_interpreter_fallback", detected: caughtFallback });

  for (const r of results) {
    if (!r.detected) {
      throw new Error(`mutation check failed to detect fault: ${r.mutation}`);
    }
  }
  return results;
}

function hasTool(name) {
  const res = spawnSync(name, ["--version"], { encoding: "utf8" });
  return !res.error && res.status === 0;
}

function runVmCase(flickBin, filePath, tmpDir, tier, nativeFlag, env) {
  const outDir = path.join(tmpDir, `vm-${tier}-${nativeFlag}`);
  const build = spawnSync(
    flickBin,
    ["build", filePath, "--target", "vm", "--profile", "release", "--out-dir", outDir],
    { cwd: repoRoot, env, encoding: "utf8", maxBuffer: 16 << 20 },
  );
  if (build.status !== 0) {
    return { status: "failed", reason: (build.stderr || build.stdout || "").trim() };
  }
  const img = path.join(outDir, "main.fvm");
  const args = ["run", "--target", "vm", "--vm-tier", tier];
  if (tier === "engine") {
    args.push("--native", nativeFlag);
  }
  args.push(img);
  const run = spawnSync(flickBin, args, { cwd: repoRoot, env, encoding: "utf8", maxBuffer: 16 << 20 });
  if (run.status !== 0) {
    return { status: "failed", reason: (run.stderr || run.stdout || "").trim() };
  }
  return {
    status: "passed",
    stdout: run.stdout,
    executionMode: tier === "reference" ? "vm-reference" : `vm-engine-native-${nativeFlag}`,
  };
}

function runLlvmNativeCase(flickBin, filePath, tmpDir, profile, env, hasNativeTools) {
  if (!hasNativeTools) {
    return { status: "unavailable", reason: "opt/llc/clang not found on PATH" };
  }
  const outDir = path.join(tmpDir, `llvm-native-${profile}`);
  const build = spawnSync(
    flickBin,
    [
      "build",
      filePath,
      "--target",
      "native",
      "--profile",
      profile,
      "--out-dir",
      outDir,
      "--allow-tool",
      "opt",
      "--allow-tool",
      "llc",
      "--allow-tool",
      "clang",
    ],
    { cwd: repoRoot, env, encoding: "utf8", maxBuffer: 16 << 20 },
  );
  if (build.status !== 0) {
    return { status: "failed", reason: (build.stderr || build.stdout || "").trim() };
  }
  const exe = path.join(outDir, `app${binExt}`);
  const run = spawnSync(exe, [], { env, encoding: "utf8", maxBuffer: 16 << 20 });
  if (run.status !== 0) {
    return { status: "failed", reason: `exit ${run.status}: ${(run.stderr || "").trim()}` };
  }
  return { status: "passed", stdout: run.stdout, executionMode: "native-compiled" };
}

function runLlvmWasmCase(flickBin, wasmFile, checks, tmpDir, profile, env, hasWasmTools) {
  if (!wasmFile || checks.length === 0) {
    return { status: "untested", reason: "host I/O or non-freestanding case" };
  }
  if (!hasWasmTools) {
    return { status: "unavailable", reason: "opt/llc/wasm-ld not found on PATH" };
  }
  const outDir = path.join(tmpDir, `llvm-wasm32-${profile}`);
  const build = spawnSync(
    flickBin,
    [
      "build",
      wasmFile,
      "--target",
      "native",
      "--triple",
      "wasm32-unknown-unknown",
      "--profile",
      profile,
      "--out-dir",
      outDir,
      "--allow-tool",
      "opt",
      "--allow-tool",
      "llc",
      "--allow-tool",
      "clang",
      "--allow-tool",
      "wasm-ld",
    ],
    { cwd: repoRoot, env, encoding: "utf8", maxBuffer: 16 << 20 },
  );
  if (build.status !== 0) {
    return { status: "failed", reason: (build.stderr || build.stdout || "").trim() };
  }
  const wasmPath = path.join(outDir, "module.wasm");
  const mod = new WebAssembly.Module(readFileSync(wasmPath));
  const imports = WebAssembly.Module.imports(mod);
  if (imports.length !== 0) {
    return { status: "failed", reason: `expected 0 Wasm imports, got ${JSON.stringify(imports)}` };
  }
  const inst = new WebAssembly.Instance(mod);
  for (const check of checks) {
    const fn = inst.exports[check.export];
    if (typeof fn !== "function") {
      return { status: "failed", reason: `missing wasm32 export '${check.export}'` };
    }
    const got = fn(...check.args);
    if (got !== check.expected) {
      return {
        status: "failed",
        reason: `wasm32 ${check.export}(${check.args.join(",")}) expected ${check.expected}, got ${got}`,
      };
    }
  }
  return { status: "passed", imports: 0, checksPassed: checks.length, executionMode: "wasm32-core" };
}

function runRefusalCase(flickBin, refusal, tmpDir, env) {
  const filePath = path.join(corpusDir, refusal.file);
  const outDir = path.join(tmpDir, `refusal-${refusal.name}`);
  const res = spawnSync(
    flickBin,
    ["build", filePath, "--target", "native", "--triple", refusal.triple, "--out-dir", outDir],
    { cwd: repoRoot, env, encoding: "utf8", maxBuffer: 16 << 20 },
  );
  const combined = `${res.stdout ?? ""}\n${res.stderr ?? ""}`;
  if (res.status === 0 || !combined.includes(refusal.expectedDiagnostic)) {
    throw new Error(
      `refusal ${refusal.name}: expected non-zero exit with ${refusal.expectedDiagnostic}, got status=${res.status}\n${combined}`,
    );
  }
  return {
    name: refusal.name,
    status: "refused",
    expectedDiagnostic: refusal.expectedDiagnostic,
  };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const argv = process.argv.slice(2);
  let flickBin = path.join(repoRoot, "target/debug/flick");
  let outPath = path.join(repoRoot, "target/cross-engine.json");
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === "--out") outPath = path.resolve(argv[++i]);
    else flickBin = path.resolve(argv[i]);
  }

  const manifest = JSON.parse(readFileSync(path.join(corpusDir, "manifest.json"), "utf8"));
  const mutations = runMutationChecks();
  const hasNativeTools = hasTool("opt") && hasTool("llc") && hasTool("clang");
  const hasWasmTools = hasTool("opt") && hasTool("llc") && hasTool("wasm-ld");
  const env = { ...process.env, FLICK_STD_PATH: path.join(repoRoot, "packages/std") };

  const tmpParent = path.join(repoRoot, "target/tmp");
  mkdirSync(tmpParent, { recursive: true });
  const tmpDir = mkdtempSync(path.join(tmpParent, "cross-engine-"));
  try {
    const cases = [];
    for (const c of manifest.cases) {
      const caseTmp = path.join(tmpDir, c.name);
      mkdirSync(caseTmp, { recursive: true });
      const filePath = path.join(corpusDir, c.file);
      const wasmPath = c.wasmFile ? path.join(corpusDir, c.wasmFile) : null;

      const lanes = {
        vmReference: runVmCase(flickBin, filePath, caseTmp, "reference", "off", env),
        vmEngineOff: runVmCase(flickBin, filePath, caseTmp, "engine", "off", env),
        vmEngineOn: runVmCase(flickBin, filePath, caseTmp, "engine", "on", env),
        llvmNativeDebug: runLlvmNativeCase(flickBin, filePath, caseTmp, "debug", env, hasNativeTools),
        llvmNativeRelease: runLlvmNativeCase(flickBin, filePath, caseTmp, "release", env, hasNativeTools),
        llvmWasm32Debug: runLlvmWasmCase(flickBin, wasmPath, c.wasmChecks, caseTmp, "debug", env, hasWasmTools),
        llvmWasm32Release: runLlvmWasmCase(flickBin, wasmPath, c.wasmChecks, caseTmp, "release", env, hasWasmTools),
      };

      verifyOracleOutcome(c.name, "vmReference", lanes.vmReference, c.expectedStdout, "vm-reference");
      verifyOracleOutcome(c.name, "vmEngineOff", lanes.vmEngineOff, c.expectedStdout, "vm-engine-native-off");
      verifyOracleOutcome(c.name, "vmEngineOn", lanes.vmEngineOn, c.expectedStdout, "vm-engine-native-on");
      if (hasNativeTools) {
        verifyOracleOutcome(c.name, "llvmNativeDebug", lanes.llvmNativeDebug, c.expectedStdout, "native-compiled");
        verifyOracleOutcome(c.name, "llvmNativeRelease", lanes.llvmNativeRelease, c.expectedStdout, "native-compiled");
      }
      if (hasWasmTools && wasmPath) {
        if (lanes.llvmWasm32Debug.status !== "passed") {
          throw new Error(`${c.name} [llvmWasm32Debug]: ${lanes.llvmWasm32Debug.reason}`);
        }
        if (lanes.llvmWasm32Release.status !== "passed") {
          throw new Error(`${c.name} [llvmWasm32Release]: ${lanes.llvmWasm32Release.reason}`);
        }
      }
      cases.push({ name: c.name, lanes });
      console.log(
        `${c.name}: vmRef=${lanes.vmReference.status} vmOff=${lanes.vmEngineOff.status} vmOn=${lanes.vmEngineOn.status} llvmDbg=${lanes.llvmNativeDebug.status} llvmRel=${lanes.llvmNativeRelease.status} wasmDbg=${lanes.llvmWasm32Debug.status} wasmRel=${lanes.llvmWasm32Release.status}`,
      );
    }

    const refusals = manifest.expectedRefusals.map((r) => runRefusalCase(flickBin, r, tmpDir, env));
    for (const r of refusals) {
      console.log(`refusal ${r.name}: ${r.status} (${r.expectedDiagnostic})`);
    }
    console.log(`mutations: ${mutations.length}/${mutations.length} faults detected`);

    const report = {
      schemaVersion: 1,
      recordedAt: new Date().toISOString(),
      toolchain: { hasNativeTools, hasWasmTools },
      cases,
      refusals,
      mutations,
    };
    mkdirSync(path.dirname(outPath), { recursive: true });
    writeFileSync(outPath, `${JSON.stringify(report, null, 2)}\n`);
    console.log(`Cross-engine report written to ${outPath}`);
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }
}
