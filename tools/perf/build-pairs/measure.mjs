// Timed build execution, OS resource measurement, independent binary validation,
// and anti-cheat contract checks for paired Flick native vs Go builds (#2547).
import { createHash } from "node:crypto";
import { execFileSync, spawnSync } from "node:child_process";
import {
  existsSync,
  mkdirSync,
  readFileSync,
  readdirSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import path from "node:path";

/** Detects a native executable header (ELF, Mach-O, or PE/MZ); rejects scripts, JS, and .fvm. */
export function isNativeExecutableBytes(bytes) {
  if (!bytes || bytes.length < 4) return false;
  // ELF: 0x7f 'E' 'L' 'F'
  if (bytes[0] === 0x7f && bytes[1] === 0x45 && bytes[2] === 0x4c && bytes[3] === 0x46) return true;
  // Mach-O 32/64/fat
  const m = ((bytes[0] << 24) | (bytes[1] << 16) | (bytes[2] << 8) | bytes[3]) >>> 0;
  if ([0xfeedface, 0xcefaedfe, 0xfeedfacf, 0xcffaedfe, 0xcafebabe, 0xbebafeca].includes(m)) return true;
  // Windows PE ("MZ")
  if (bytes[0] === 0x4d && bytes[1] === 0x5a) return true;
  return false;
}

export function sha256File(filePath) {
  return createHash("sha256").update(readFileSync(filePath)).digest("hex");
}

export function writeFiles(dir, files) {
  for (const [rel, content] of Object.entries(files)) {
    const full = path.join(dir, rel);
    mkdirSync(path.dirname(full), { recursive: true });
    writeFileSync(full, content);
  }
}

export function directoryInventory(dir) {
  if (!existsSync(dir)) return { files: 0, bytes: 0 };
  let files = 0;
  let bytes = 0;
  const walk = (cur) => {
    for (const entry of readdirSync(cur, { withFileTypes: true })) {
      const full = path.join(cur, entry.name);
      if (entry.isDirectory()) walk(full);
      else if (entry.isFile()) {
        files++;
        bytes += statSync(full).size;
      }
    }
  };
  walk(dir);
  return { files, bytes };
}

/** Finds GNU `time` or BSD `/usr/bin/time` capable of reporting max RSS & CPU. */
export function findOsTime() {
  const candidates = [];
  if (existsSync("/usr/bin/time")) candidates.push("/usr/bin/time");
  if (existsSync("/run/current-system/sw/bin/time")) candidates.push("/run/current-system/sw/bin/time");
  const which = spawnSync("which", ["time"], { encoding: "utf8" });
  if (which.status === 0 && which.stdout.trim()) candidates.push(which.stdout.trim());

  for (const bin of [...new Set(candidates)]) {
    if (process.platform === "darwin") {
      return { bin, kind: "bsd" };
    }
    const probe = spawnSync(bin, ["-f", "ok=%M", "true"], { encoding: "utf8" });
    if (probe.status === 0 && /ok=\d+/.test(probe.stderr || "")) {
      return { bin, kind: "gnu" };
    }
  }
  return null;
}

const GNU_FMT = "bp-metrics:user=%U;sys=%S;rss_kib=%M;in=%I;out=%O";

export function parseOsTime(stderr, kind) {
  if (kind === "gnu") {
    const m = /^bp-metrics:user=([\d.]+);sys=([\d.]+);rss_kib=(\d+);in=(\d+);out=(\d+)$/m.exec(stderr);
    if (!m) return { userMs: null, sysMs: null, cpuMs: null, peakRssBytes: null, ioInputs: null, ioOutputs: null };
    const userMs = Number(m[1]) * 1000;
    const sysMs = Number(m[2]) * 1000;
    return {
      userMs,
      sysMs,
      cpuMs: userMs + sysMs,
      peakRssBytes: Number(m[3]) * 1024,
      ioInputs: Number(m[4]),
      ioOutputs: Number(m[5]),
    };
  }
  if (kind === "bsd") {
    const rss = /^\s*(\d+)\s+maximum resident set size/m.exec(stderr);
    const user = /^\s*([\d.]+)\s+user/m.exec(stderr);
    const sys = /^\s*([\d.]+)\s+sys/m.exec(stderr);
    const userMs = user ? Number(user[1]) * 1000 : null;
    const sysMs = sys ? Number(sys[1]) * 1000 : null;
    return {
      userMs,
      sysMs,
      cpuMs: userMs != null && sysMs != null ? userMs + sysMs : null,
      peakRssBytes: rss ? Number(rss[1]) : null,
      ioInputs: null,
      ioOutputs: null,
    };
  }
  return { userMs: null, sysMs: null, cpuMs: null, peakRssBytes: null, ioInputs: null, ioOutputs: null };
}

export function runTimedCommand(cmd, args, cwd, env, osTime) {
  const execFile = osTime ? osTime.bin : cmd;
  const execArgs = osTime
    ? osTime.kind === "gnu"
      ? ["-f", GNU_FMT, cmd, ...args]
      : ["-lp", cmd, ...args]
    : args;
  const started = performance.now();
  const res = spawnSync(execFile, execArgs, {
    cwd,
    env,
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
    timeout: 600_000,
  });
  const wallMs = performance.now() - started;
  if (res.error) throw res.error;
  const metrics = osTime ? parseOsTime(res.stderr || "", osTime.kind) : parseOsTime("", "none");
  return {
    status: res.status ?? -1,
    stdout: res.stdout || "",
    stderr: res.stderr || "",
    wallMs,
    ...metrics,
    command: [cmd, ...args],
  };
}

export function parseFlickTimings(stderr) {
  const events = stderr
    .split("\n")
    .filter((line) => line.startsWith("{"))
    .map((line) => {
      try {
        return JSON.parse(line);
      } catch {
        return null;
      }
    })
    .filter(Boolean);
  const timings = events.findLast((e) => e.type === "timings") ?? null;
  const diagnostics = events.filter((e) => e.type === "diagnostic");
  if (!timings) {
    return {
      diagnostics,
      recheckedDeclarations: null,
      modulesChecked: null,
      modulesReused: null,
      modulesRestored: null,
      regeneratedObjects: null,
      linkInvocations: null,
      stepCacheObjectHits: null,
      stepCacheObjectMisses: null,
      stepCacheLinkHits: null,
      stepCacheLinkMisses: null,
      buildCacheHits: null,
      cacheMisses: null,
      stagesUs: null,
    };
  }
  const stages = timings.stages ?? [];
  const stageCount = (label) => stages.filter((s) => s.label === label).length;
  const decisions = timings["module-cache"] ?? [];
  const backendEmits = stageCount("Emitting backend output");
  const buildCacheHits = stageCount("Restoring cached artifacts");
  const stagesUs = {};
  for (const s of stages) stagesUs[s.label] = (stagesUs[s.label] ?? 0) + s.micros;
  const counters = {};
  for (const c of timings.counters ?? []) {
    if (c && typeof c.label === "string" && typeof c.count === "number") {
      counters[c.label] = (counters[c.label] ?? 0) + c.count;
    }
  }
  const hasStepCacheStats =
    "step cache object hits" in counters ||
    "step cache object misses" in counters ||
    "step cache link hits" in counters ||
    "step cache link misses" in counters;
  const stepCacheObjectHits = hasStepCacheStats ? (counters["step cache object hits"] ?? 0) : null;
  const stepCacheObjectMisses = hasStepCacheStats ? (counters["step cache object misses"] ?? 0) : null;
  const stepCacheLinkHits = hasStepCacheStats ? (counters["step cache link hits"] ?? 0) : null;
  const stepCacheLinkMisses = hasStepCacheStats ? (counters["step cache link misses"] ?? 0) : null;
  return {
    diagnostics,
    recheckedDeclarations: timings.modules?.length ?? null,
    modulesChecked: timings.modules?.length ?? null,
    modulesReused: decisions.filter((d) => d.reason === "reused").length,
    modulesRestored: decisions.filter((d) => d.reason === "taken from the store").length,
    regeneratedObjects: hasStepCacheStats ? stepCacheObjectMisses : backendEmits,
    linkInvocations: hasStepCacheStats ? stepCacheLinkMisses : backendEmits,
    stepCacheObjectHits,
    stepCacheObjectMisses,
    stepCacheLinkHits,
    stepCacheLinkMisses,
    buildCacheHits,
    cacheMisses: timings["cache-misses"] ?? null,
    stagesUs,
  };
}

export function parseGoWorkCounts(stderr, cacheBefore, cacheAfter) {
  // When `go build -x` is enabled, count compile/link tool invocations directly.
  const lines = stderr.split("\n");
  const compileLines = lines.filter((l) => /\bcompile\b.*-o\s+/.test(l)).length;
  const linkLines = lines.filter((l) => /\blink\b.*-o\s+/.test(l)).length;
  const cacheDeltaFiles = Math.max(0, cacheAfter.files - cacheBefore.files);
  return {
    regeneratedObjects: compileLines > 0 ? compileLines : cacheDeltaFiles > 0 ? cacheDeltaFiles : 0,
    linkInvocations: linkLines,
    cacheDeltaFiles,
    cacheDeltaBytes: cacheAfter.bytes - cacheBefore.bytes,
  };
}

/**
 * Validates a produced executable outside the build timer.
 * Enforces every anti-cheat rule of #2547:
 *  - binary must exist and be a genuine native executable (never JS / VM image)
 *  - exit code must be 0 and stdout must equal expectedStdout + "\n"
 *  - never substitute Flick-to-Go transpilation for `--target native`
 */
export function validateNativeBinary({
  lane,
  binaryPath,
  expectedStdout,
  cwd,
  env,
  command,
  cleanHash = null,
  cleanStdout = null,
}) {
  if (lane === "flick") {
    const targetIdx = command.indexOf("--target");
    const target = targetIdx >= 0 ? command[targetIdx + 1] : null;
    if (target !== "native") {
      return {
        valid: false,
        reason: `anti-cheat refusal: Flick build target was ${JSON.stringify(target)}, not "native"`,
        artifactSha256: null,
        artifactBytes: 0,
        stdout: null,
      };
    }
  }
  if (!existsSync(binaryPath)) {
    return {
      valid: false,
      reason: `missing executable at ${binaryPath}`,
      artifactSha256: null,
      artifactBytes: 0,
      stdout: null,
    };
  }
  const bytes = readFileSync(binaryPath);
  if (!isNativeExecutableBytes(bytes)) {
    return {
      valid: false,
      reason: `artifact at ${binaryPath} is not a native executable (refusing VM/JS substitute)`,
      artifactSha256: null,
      artifactBytes: bytes.length,
      stdout: null,
    };
  }
  const artifactSha256 = createHash("sha256").update(bytes).digest("hex");
  const run = spawnSync(binaryPath, [], { cwd, env, encoding: "utf8", timeout: 60_000 });
  if (run.error) {
    return {
      valid: false,
      reason: `failed to execute ${binaryPath}: ${run.error.message}`,
      artifactSha256,
      artifactBytes: bytes.length,
      stdout: null,
    };
  }
  const actual = (run.stdout || "").trimEnd();
  if (run.status !== 0) {
    return {
      valid: false,
      reason: `executable exited with status ${run.status}: ${(run.stderr || "").trim()}`,
      artifactSha256,
      artifactBytes: bytes.length,
      stdout: actual,
    };
  }
  if (actual !== expectedStdout) {
    return {
      valid: false,
      reason: `answer mismatch (stale or wrong output): expected ${JSON.stringify(expectedStdout)}, got ${JSON.stringify(actual)}`,
      artifactSha256,
      artifactBytes: bytes.length,
      stdout: actual,
    };
  }
  if (cleanStdout !== null && actual !== cleanStdout) {
    return {
      valid: false,
      reason: `rebuilt output ${JSON.stringify(actual)} differs from clean build ${JSON.stringify(cleanStdout)}`,
      artifactSha256,
      artifactBytes: bytes.length,
      stdout: actual,
    };
  }
  return {
    valid: true,
    reason: null,
    artifactSha256,
    artifactBytes: bytes.length,
    stdout: actual,
    matchesCleanHash: cleanHash !== null ? artifactSha256 === cleanHash : null,
  };
}

/** Validates paired cache symmetry before comparing Flick and Go samples. */
export function checkCacheSymmetry(flickSample, goSample) {
  if (flickSample.cacheState !== goSample.cacheState) {
    return `unequal cache setup: flick=${flickSample.cacheState} vs go=${goSample.cacheState}`;
  }
  if (flickSample.sessionMode !== goSample.sessionMode) {
    return `unequal session mode: flick=${flickSample.sessionMode} vs go=${goSample.sessionMode}`;
  }
  if (flickSample.jobs !== goSample.jobs) {
    return `unequal worker quota: flick=${flickSample.jobs} vs go=${goSample.jobs}`;
  }
  return null;
}

export function buildFlickNative({
  flickBin,
  projectDir,
  profile,
  env,
  osTime,
  expectedStdout,
  cleanHash = null,
  cleanStdout = null,
}) {
  const args = [
    "build",
    "--target",
    "native",
    "--profile",
    profile,
    "--out-dir",
    "dist",
    "--timings",
    "--diagnostics",
    "json",
    "--color",
    "never",
    "--offline",
  ];
  const timed = runTimedCommand(flickBin, args, projectDir, env, osTime);
  const work = parseFlickTimings(timed.stderr);
  const ext = process.platform === "win32" ? ".exe" : "";
  const binPath = path.join(projectDir, "dist", `app${ext}`);
  if (timed.status !== 0) {
    const firstErr =
      work.diagnostics.find((d) => d.severity === "error")?.message ??
      timed.stderr.trim().split("\n").slice(-3).join(" | ");
    const unsupported = /unsupported|not (?:yet )?supported|refused|missing tool|cannot find/i.test(firstErr);
    return {
      status: unsupported ? "unsupported" : "invalid",
      reason: firstErr || `flick build exited with ${timed.status}`,
      timed,
      work,
      validation: null,
    };
  }
  const validation = validateNativeBinary({
    lane: "flick",
    binaryPath: binPath,
    expectedStdout,
    cwd: projectDir,
    env,
    command: timed.command,
    cleanHash,
    cleanStdout,
  });
  return {
    status: validation.valid ? "ok" : "invalid",
    reason: validation.reason,
    timed,
    work,
    validation,
  };
}

export function buildGoNative({
  projectDir,
  pkg,
  profile,
  jobs,
  env,
  osTime,
  expectedStdout,
  cleanHash = null,
  cleanStdout = null,
}) {
  const ext = process.platform === "win32" ? ".exe" : "";
  const outRel = path.join("dist", `app${ext}`);
  mkdirSync(path.join(projectDir, "dist"), { recursive: true });
  const cacheBefore = directoryInventory(env.GOCACHE);
  const args = ["build", "-p", String(jobs)];
  if (profile === "release") {
    // Match release debug-metadata policy cleanly.
    args.push("-trimpath");
  }
  args.push("-o", outRel, pkg);
  const timed = runTimedCommand("go", args, projectDir, env, osTime);
  const cacheAfter = directoryInventory(env.GOCACHE);
  const work = parseGoWorkCounts(timed.stderr, cacheBefore, cacheAfter);
  const binPath = path.join(projectDir, outRel);
  if (timed.status !== 0) {
    return {
      status: "invalid",
      reason: timed.stderr.trim() || `go build exited with ${timed.status}`,
      timed,
      work,
      validation: null,
    };
  }
  const validation = validateNativeBinary({
    lane: "go",
    binaryPath: binPath,
    expectedStdout,
    cwd: projectDir,
    env,
    command: timed.command,
    cleanHash,
    cleanStdout,
  });
  return {
    status: validation.valid ? "ok" : "invalid",
    reason: validation.reason,
    timed,
    work,
    validation,
  };
}

export function cleanDir(dir) {
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
}

export function resolveCleanPath(basePath) {
  // Exclude kache shim directory when real clang lives alongside opt/llc, unless
  // clang is only available via kache (allows reliable execution pre- and post-#494).
  const parts = (basePath || "").split(path.delimiter).filter(Boolean);
  const withoutKache = parts.filter((p) => !/kache[^/]*\/shims$/.test(p));
  const hasClang = withoutKache.some((p) => existsSync(path.join(p, "clang")));
  return hasClang ? withoutKache.join(path.delimiter) : basePath || "";
}

export function commandVersion(cmd, args) {
  try {
    return execFileSync(cmd, args, { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] })
      .trim()
      .split("\n")[0];
  } catch {
    return null;
  }
}
