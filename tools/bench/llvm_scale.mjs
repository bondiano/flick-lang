#!/usr/bin/env node
// Repeatable #2540 scaling, concurrency, backpressure, cancellation, and
// steady-state reclamation harness comparing Flick->Native against Manual Go.
//
//   node tools/bench/llvm_scale.mjs <flick-bin> [--runs 5] [--lto thin] [--out target/bench-scale.json]
import { execFileSync, spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { classifyComparison } from "./llvm_lane.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "../..");

function buildRusage(tmpDir) {
  const bin = path.join(tmpDir, "rusage");
  execFileSync("go", ["build", "-o", bin, "."], {
    cwd: path.join(here, "rusage"),
    stdio: ["ignore", "pipe", "pipe"],
  });
  return bin;
}

function runPair(rusageBin, goBin, llvmBin, runs, env) {
  const out = execFileSync(
    rusageBin,
    ["--runs", String(runs), "--gogc", "100", "--pair", goBin, llvmBin],
    { env, encoding: "utf8", maxBuffer: 32 << 20 },
  );
  return JSON.parse(out);
}

function runSingle(rusageBin, cmd, runs, env) {
  const out = execFileSync(
    rusageBin,
    ["--runs", String(runs), "--gogc", "100", "--", ...cmd],
    { env, encoding: "utf8", maxBuffer: 32 << 20 },
  );
  return JSON.parse(out);
}

function buildGo(goSrc, workDir, name, env) {
  const dir = path.join(workDir, `go-${name}`);
  mkdirSync(dir, { recursive: true });
  writeFileSync(path.join(dir, "go.mod"), `module scale_${name}\n\ngo 1.24\n`);
  writeFileSync(path.join(dir, "main.go"), goSrc);
  const bin = path.join(workDir, `go-${name}.bin`);
  const t0 = performance.now();
  execFileSync("go", ["build", "-o", bin, "."], { cwd: dir, env, stdio: "pipe" });
  return { bin, compileMs: performance.now() - t0, bytes: statSync(bin).size };
}

function buildNative(flickBin, flSrc, workDir, name, opts, env) {
  const flFile = path.join(workDir, `${name}.fl`);
  const outDir = path.join(workDir, `nat-${name}`);
  writeFileSync(flFile, flSrc);
  const args = ["build"];
  if (opts.project) args.push("--project", opts.project);
  args.push(flFile, "--target", "native", "--profile", "release", "--out-dir", outDir);
  if (!opts.project) {
    args.push("--allow-tool", "opt", "--allow-tool", "llc", "--allow-tool", "clang");
  }
  if (opts.lto) args.push("--lto", opts.lto);
  const t0 = performance.now();
  const res = spawnSync(flickBin, args, { cwd: repoRoot, env, encoding: "utf8", maxBuffer: 32 << 20 });
  if (res.status !== 0) {
    throw new Error(`native build failed for ${name}:\n${res.stderr || res.stdout}`);
  }
  const bin = path.join(outDir, "app");
  return { bin, compileMs: performance.now() - t0, bytes: statSync(bin).size };
}

function scaleSource(filePath, replacements) {
  let text = readFileSync(path.join(repoRoot, filePath), "utf8");
  for (const [pat, rep] of replacements) {
    const next = text.replaceAll(pat, rep);
    if (next === text) throw new Error(`scale replacement ${pat} did not match in ${filePath}`);
    text = next;
  }
  return text;
}

function makeScaledSpecs() {
  return [
    {
      name: "scalar_loop_5x",
      label: "50M scalar loop",
      fl: scaleSource("tools/bench/llvm/workloads/scalar_loop.fl", [
        ["by_loop 5000000 + by_call 5000000 0", "by_loop 25000000 + by_call 25000000 0"],
      ]),
      go: scaleSource("tools/bench/llvm/go/scalar_loop/main.go", [
        ["const turns int32 = 5000000", "const turns int32 = 25000000"],
      ]),
    },
    {
      name: "adt_closure_10x",
      label: "1M ADT + closure",
      fl: scaleSource("tools/bench/llvm/workloads/adt_closure.fl", [["run 100000", "run 1000000"]]),
      go: scaleSource("tools/bench/llvm/go/adt_closure/main.go", [["run(100000)", "run(1000000)"]]),
    },
    {
      name: "suspend_pressure_50x",
      label: "204.8k suspend pressure",
      fl: scaleSource("tools/bench/llvm/workloads/suspend_pressure.fl", [["run 4096", "run 204800"]]),
      go: scaleSource("tools/bench/llvm/go/suspend_pressure/main.go", [["run(4096)", "run(204800)"]]),
    },
    {
      name: "strict_pipeline_chain_50x",
      label: "200k fused List pipeline",
      fl: scaleSource("tools/bench/fp/flick/strict_pipeline_chain.fl", [["run_workload 4000", "run_workload 200000"]]),
      go: scaleSource("tools/bench/fp/go/strict_pipeline_chain/main.go", [["const n int32 = 4000", "const n int32 = 200000"]]),
    },
    {
      name: "adt_closure_transform_50x",
      label: "100k ADT/closure transform",
      fl: scaleSource("tools/bench/fp/flick/adt_closure_transform.fl", [["run_workload 2000", "run_workload 100000"]]),
      go: scaleSource("tools/bench/fp/go/adt_closure_transform/main.go", [["const n int32 = 2000", "const n int32 = 100000"]]),
    },
    {
      name: "persistent_map_retained_32x",
      label: "8192-key persistent HashMap + snapshot",
      fl: scaleSource("tools/bench/fp/flick/persistent_map_retained.fl", [["run_workload 256", "run_workload 8192"]]),
      go: scaleSource("tools/bench/fp/go/persistent_map_retained/main.go", [["const mid int32 = 256", "const mid int32 = 8192"]]),
    },
    {
      name: "polymorphic_callback_50x",
      label: "50k polymorphic callbacks",
      fl: scaleSource("tools/bench/fp/flick/polymorphic_callback.fl", [["run_workload 1000", "run_workload 50000"]]),
      go: scaleSource("tools/bench/fp/go/polymorphic_callback/main.go", [["const n int32 = 1000", "const n int32 = 50000"]]),
    },
    {
      name: "local_control_handler_50x",
      label: "200k local control handler",
      fl: scaleSource("tools/bench/fp/flick/local_control_handler.fl", [["run_workload 4096 12345", "run_workload 204800 12345"]]),
      go: scaleSource("tools/bench/fp/go/local_control_handler/main.go", [["drive(4096, 12345, adjust)", "drive(204800, 12345, adjust)"]]),
    },
    {
      name: "suspended_handler_64x",
      label: "64x non-tail suspended handler",
      fl: scaleSource("tools/bench/fp/flick/suspended_handler.fl", [["run_workload 128 16", "run_workload 8192 16"]]),
      go: scaleSource("tools/bench/fp/go/suspended_handler/main.go", [["const rounds int32 = 128", "const rounds int32 = 8192"]]),
    },
  ];
}

function makeParStreamFl(items, concurrency, bursts) {
  return `module Bench.Scale.ParStream exposing (main)

import Host
import Int
import Resource
import Stream

type error StreamAbort = StreamAbort Int
type Pool = Pool { tag : String; salt : Int }

say : String ->{IO} Unit
let say = Host.raw_stdout_line

ended : Exit e b -> String
let ended exit =
  if Exit.is_success exit then "succeeded"
  else if Exit.has_interrupts exit then "interrupted"
  else "failed"

open_pool : String -> Int ->{IO, Async, Scope s} Pool^{s}
let open_pool name salt =
  Resource.make
    (task { Pool { tag = name; salt = salt } })
    (fun (Pool info) exit ->
      if info.salt < 0 then say ("close:" ++ info.tag ++ ":" ++ ended exit) else ()
    )

work_item : Pool^{s} -> Int -> Int
let work_item (Pool info) x =
  let rec spin k v =
    if k <= 0 then v else spin (k - 1) ((v * 37 + info.salt + k) % 1009)
  spin 16 x

run_ok_burst : Unit ->{IO, Async} (Int, Int)
let run_ok_burst () = scope {
  let pool = open_pool "pool" 13
  Scope.defer (fun exit -> if Exit.has_interrupts exit then say "int" else ())
  Stream.range 1 ${items}
  |> Stream.map_effect_par { concurrency = Some ${concurrency}; unordered = false } (work_item pool _)
  |> Stream.filter (fun x -> x % 2 == 0)
  |> Stream.run_fold (0, 0) (fun (acc, cnt) y -> ((acc * 31 + y) % 1000003, cnt + 1))
}

run_cancel_burst : Unit ->{IO, Async; StreamAbort} Int
let run_cancel_burst () = scope {
  let pool = open_pool "guarded" 29
  Stream.range 1 256
  |> Stream.map_effect_par { concurrency = Some ${concurrency}; unordered = false } (fun x ->
      if x == 5 then Fail.fail (StreamAbort x) else work_item pool x
    )
  |> Stream.run_fold 0 (fun acc y -> (acc + y) % 1000003)
}

run_bursts : Int -> Int -> Int -> Int ->{IO, Async} (Int, Int, Int)
let rec run_bursts rem acc kept errs =
  if rem <= 0 then (acc, kept, errs)
  else
    let (c, k) = run_ok_burst ()
    let e = try run_cancel_burst () with | StreamAbort code -> code
    run_bursts (rem - 1) ((acc + c) % 1000003) (kept + k) (errs + e)

main : Unit ->{IO, Async; AppError} Unit
let main () =
  let (checksum, kept, errs) = run_bursts ${bursts} 0 0 0
  say ("par checksum=" ++ Int.to_string checksum ++ " kept=" ++ Int.to_string kept ++ " errs=" ++ Int.to_string errs)
`;
}

function makeParStreamGo(items, concurrency, bursts) {
  return `package main

import (
	"errors"
	"fmt"
	"sync"
)

type pool struct { tag string; salt int32 }
type abortErr struct { code int32 }
func (e abortErr) Error() string { return "abort" }

func workItem(p pool, x int32) int32 {
	v := x
	for k := int32(16); k > 0; k-- {
		v = (v*37 + p.salt + k) % 1009
	}
	return v
}

func runOkBurst() (checksum, kept int32) {
	p := pool{tag: "pool", salt: 13}
	defer func() { _ = p.tag }()
	const n = ${items}
	const w = ${concurrency}
	results := make([]int32, n)
	jobs := make(chan int, w*2)
	var wg sync.WaitGroup
	for i := 0; i < w; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for idx := range jobs {
				results[idx] = workItem(p, int32(idx+1))
			}
		}()
	}
	for i := 0; i < n; i++ {
		jobs <- i
	}
	close(jobs)
	wg.Wait()
	for _, y := range results {
		if y%2 == 0 {
			checksum = (checksum*31 + y) % 1000003
			kept++
		}
	}
	return
}

func runCancelBurst() error {
	p := pool{tag: "guarded", salt: 29}
	defer func() { _ = p.tag }()
	const n = 256
	const w = ${concurrency}
	errs := make([]error, n)
	jobs := make(chan int, w*2)
	var wg sync.WaitGroup
	for i := 0; i < w; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for idx := range jobs {
				x := int32(idx + 1)
				if x == 5 {
					errs[idx] = abortErr{code: x}
					continue
				}
				_ = workItem(p, x)
			}
		}()
	}
	for i := 0; i < n; i++ {
		jobs <- i
	}
	close(jobs)
	wg.Wait()
	for _, e := range errs {
		if e != nil {
			return e
		}
	}
	return nil
}

func main() {
	var acc, kept, errSum int32
	for b := 0; b < ${bursts}; b++ {
		c, k := runOkBurst()
		acc = (acc + c) % 1000003
		kept += k
		err := runCancelBurst()
		var ae abortErr
		if errors.As(err, &ae) {
			errSum += ae.code
		}
	}
	fmt.Printf("par checksum=%d kept=%d errs=%d\\n", acc, kept, errSum)
}
`;
}

function parseArgs(argv) {
  const opts = { flickBin: path.join(repoRoot, "target/release/flick"), runs: 5, lto: null, out: path.join(repoRoot, "target/bench-scale.json") };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--runs") opts.runs = Number.parseInt(argv[++i], 10);
    else if (a === "--lto") opts.lto = argv[++i];
    else if (a === "--out") opts.out = path.resolve(argv[++i]);
    else if (!a.startsWith("-")) opts.flickBin = path.resolve(a);
  }
  return opts;
}

const opts = parseArgs(process.argv.slice(2));
const tmpParent = path.join(repoRoot, "target/tmp");
mkdirSync(tmpParent, { recursive: true });
const workDir = mkdtempSync(path.join(tmpParent, "bench-scale-"));
const env = {
  ...process.env,
  FLICK_STD_PATH: path.join(repoRoot, "packages/std"),
  FLICK_BACKENDS_PATH: path.join(repoRoot, "backends"),
  GOGC: "100",
};
const rule = { relativeNoiseBand: 0.05, maxSpreadRatio: 0.25 };
const fpProject = path.join(repoRoot, "tools/bench/fp/flick.toml");

try {
  const rusageBin = buildRusage(workDir);

  // 1. Separate empty startup baseline (binary size + process startup + RSS).
  const emptyGo = buildGo("package main\nfunc main() {}\n", workDir, "empty", env);
  const emptyNat = buildNative(opts.flickBin, "module Bench.Empty exposing (main)\nmain : Unit -> Unit\nlet main () = ()\n", workDir, "empty", { lto: opts.lto }, env);
  const emptyPair = runPair(rusageBin, emptyGo.bin, emptyNat.bin, opts.runs, env);

  // 2. 5x-64x scaled compute + allocation + effect workloads.
  const scaleRows = [];
  for (const spec of makeScaledSpecs()) {
    const g = buildGo(spec.go, workDir, spec.name, env);
    const n = buildNative(opts.flickBin, spec.fl, workDir, spec.name, { lto: opts.lto }, env);
    const pair = runPair(rusageBin, g.bin, n.bin, opts.runs, env);
    if (pair.go.stdout !== pair.native.stdout) {
      throw new Error(`${spec.name}: stdout mismatch:\n  Go: ${pair.go.stdout}\n  Native: ${pair.native.stdout}`);
    }
    const cmp = classifyComparison(pair.native, pair.go, rule);
    scaleRows.push({ name: spec.name, label: spec.label, go: { ...g, run: pair.go }, native: { ...n, run: pair.native }, cmp });
  }

  // 3. Concurrency, backpressure, cancellation & steady-state burst reclamation.
  const parScenarios = [
    { name: "par_low_w2_10k", label: "Bounded stream W=2 (10k items + cancel)", items: 10000, w: 2, bursts: 1 },
    { name: "par_high_w16_10k", label: "Bounded stream W=16 (10k items + cancel)", items: 10000, w: 16, bursts: 1 },
    { name: "par_steady_1x5k", label: "Single burst 1x5k + cancel (W=4)", items: 5000, w: 4, bursts: 1 },
    { name: "par_steady_8x5k", label: "Steady-state 8x5k bursts + 8 cancels (W=4)", items: 5000, w: 4, bursts: 8 },
  ];
  const parRows = [];
  for (const sc of parScenarios) {
    const g = buildGo(makeParStreamGo(sc.items, sc.w, sc.bursts), workDir, sc.name, env);
    const n = buildNative(opts.flickBin, makeParStreamFl(sc.items, sc.w, sc.bursts), workDir, sc.name, { project: fpProject, lto: opts.lto }, env);
    const pair = runPair(rusageBin, g.bin, n.bin, opts.runs, env);
    if (pair.go.stdout !== pair.native.stdout) {
      throw new Error(`${sc.name}: stdout mismatch:\n  Go: ${pair.go.stdout}\n  Native: ${pair.native.stdout}`);
    }
    const cmp = classifyComparison(pair.native, pair.go, rule);
    parRows.push({ name: sc.name, label: sc.label, go: { ...g, run: pair.go }, native: { ...n, run: pair.native }, cmp });
  }

  const report = {
    schemaVersion: 1,
    recordedAt: new Date().toISOString(),
    lto: opts.lto ?? "none",
    runs: opts.runs,
    startup: {
      go: { ...emptyGo, run: emptyPair.go },
      native: { ...emptyNat, run: emptyPair.native },
    },
    scaled: scaleRows,
    concurrency: parRows,
  };
  mkdirSync(path.dirname(opts.out), { recursive: true });
  writeFileSync(opts.out, `${JSON.stringify(report, null, 2)}\n`);

  console.log("### Empty startup & binary size");
  console.log(`Manual Go: ${emptyPair.go.wallMedianMs.toFixed(2)} ms / ${emptyPair.go.maxRssKb} KiB / ${(emptyGo.bytes / 1024).toFixed(1)} KiB bin`);
  console.log(`Native:    ${emptyPair.native.wallMedianMs.toFixed(2)} ms / ${emptyPair.native.maxRssKb} KiB / ${(emptyNat.bytes / 1024).toFixed(1)} KiB bin\n`);
  console.log("| Workload | Manual Go (ms / KiB) | Native (ms / KiB) | Time | RSS | Verdict |");
  console.log("| --- | ---: | ---: | ---: | ---: | --- |");
  for (const r of [...scaleRows, ...parRows]) {
    console.log(
      `| \`${r.name}\` | ${r.go.run.wallMedianMs.toFixed(2)} ms / ${r.go.run.maxRssKb} KiB | ${r.native.run.wallMedianMs.toFixed(2)} ms / ${r.native.run.maxRssKb} KiB | ${r.cmp.wallRatio.toFixed(2)}x | ${r.cmp.rssRatio.toFixed(2)}x | ${r.cmp.verdict} |`,
    );
  }
} finally {
  rmSync(workDir, { recursive: true, force: true });
}
