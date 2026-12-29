// Benchmarks the `flick/native` LLVM backend against hand-written Go
// (`tools/bench/native/<name>/main.go`) using the shared `rusage` harness.
//
//   node tools/bench/native-run.mjs target/debug/flick [runs] [filter]
import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, statSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { buildRusage, discoverBenchPrograms, measurePair } from "./index.mjs";

const here = import.meta.dirname;
const binExt = process.platform === "win32" ? ".exe" : "";
const exe = `flick-main${binExt}`;

const run = (cmd, args, opts = {}) => {
  const res = spawnSync(cmd, args, { encoding: "utf8", maxBuffer: 64 * 1024 * 1024, ...opts });
  if (res.status !== 0) {
    throw new Error(`${cmd} ${args.join(" ")} failed (${res.status}):\n${res.stderr || res.stdout}`);
  }
  return res.stdout;
};

const main = () => {
  const flick = process.argv[2] ?? "target/debug/flick";
  const runs = Number(process.argv[3] ?? 5);
  const filter = process.argv[4] ?? null;
  const gogc = process.env.GOGC ?? "400";

  const out = join(here, "../../target/tmp/bench-native");
  const nativeDir = join(here, "native");
  const nativeOut = join(out, "native-go");
  mkdirSync(nativeOut, { recursive: true });
  const rusageBin = buildRusage(out);

  const programs = discoverBenchPrograms(here).filter(
    (p) => p.kind === "file" && existsSync(join(nativeDir, p.name, "main.go")) && (!filter || p.name.includes(filter)),
  );

  let wins = 0;
  let mismatches = 0;
  console.log(
    `${"BENCH".padEnd(20)} ${"FL_CPU".padStart(8)} ${"GO_CPU".padStart(8)} ${"RATIO".padStart(7)} ${"SPEEDUP".padStart(8)} ${"FL_WALL".padStart(8)} ${"GO_WALL".padStart(8)} ${"FL_RSS".padStart(8)} ${"GO_RSS".padStart(8)} ${"FL_KB".padStart(7)}`,
  );

  for (const { name, input } of programs) {
    const flOut = join(out, "flick-native", name);
    mkdirSync(flOut, { recursive: true });
    run(flick, [
      "build",
      ...input,
      "--target",
      "native",
      "--profile",
      "release",
      "--out-dir",
      flOut,
      "--allow-tool",
      "clang",
      "--allow-tool",
      "opt",
      "--allow-tool",
      "llc",
    ]);
    const flBin = join(flOut, exe);
    const goBin = join(nativeOut, `${name}${binExt}`);
    run("go", ["build", "-o", goBin, `./${name}`], { cwd: nativeDir });

    const pair = measurePair(rusageBin, { runs, gogc, goBin: flBin, nativeBin: goBin });
    const exact = pair.go.stdout === pair.native.stdout;
    if (!exact) {
      mismatches += 1;
      console.error(`MISMATCH ${name}: flick=${JSON.stringify(pair.go.stdout)} go=${JSON.stringify(pair.native.stdout)}`);
    }
    const flCpu = pair.go.cpuMinMs;
    const goCpu = pair.native.cpuMinMs;
    const ratio = goCpu > 0 ? flCpu / goCpu : 0;
    const speedup = flCpu > 0 ? `${(goCpu / flCpu).toFixed(2)}x` : "infx";
    if (exact && flCpu <= goCpu) wins += 1;
    const flKb = Math.round(statSync(flBin).size / 1024);
    console.log(
      `${name.padEnd(20)} ${flCpu.toFixed(2).padStart(8)} ${goCpu.toFixed(2).padStart(8)} ${(ratio.toFixed(2) + "x").padStart(7)} ${speedup.padStart(8)} ${pair.go.wallMinMs.toFixed(2).padStart(8)} ${pair.native.wallMinMs.toFixed(2).padStart(8)} ${(pair.go.maxRssKb + "K").padStart(8)} ${(pair.native.maxRssKb + "K").padStart(8)} ${(flKb + "K").padStart(7)}`,
    );
  }

  console.log(`\nSummary: ${wins}/${programs.length} faster than or equal to Go (stdout mismatches: ${mismatches})`);
  if (mismatches > 0) process.exitCode = 1;
};

if (process.argv[1] === fileURLToPath(import.meta.url)) main();
