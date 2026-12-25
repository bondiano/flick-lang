// Type-level reduction cost & latency harness (#1377).
//
// Measures ASCII banner (1x & 2x), Advent Sudoku (Day22), and Record row
// transforms (Records.Dto) across:
//   - cold process (`flick check --project`, empty cache)
//   - warm repeated import (`flick check --project`, prewarmed cache)
//   - unrelated edit (LSP didChange + hover)
//   - dependent helper edit (LSP didChange on `type let` helper + hover)
//   - cancelled live edit (LSP hover interrupted by $/cancelRequest + edit)
//
// Usage:
//   node tools/perf/type-reduction/bench.mjs <flick-binary> [--runs 5] [--lsp-samples 15] [--out <file>]
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, cpus, platform, arch, release, totalmem, tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { parseArgs } from "node:util";
import { connect } from "../../lsp-bench/client.mjs";
import { readRss, sampleRss } from "../rss.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../../..");

const { values, positionals } = parseArgs({
  options: {
    runs: { type: "string", default: "5" },
    "lsp-samples": { type: "string", default: "15" },
    warmup: { type: "string", default: "3" },
    out: { type: "string" },
  },
  allowPositionals: true,
});

const flick = path.resolve(positionals[0] ?? path.join(root, "target/release/flick"));
const runs = Number(values.runs);
const lspSamples = Number(values["lsp-samples"]);
const warmup = Number(values.warmup);
assert.ok(runs >= 3 && lspSamples >= 5 && warmup >= 1);

const stats = (xs) => {
  const sorted = [...xs].sort((a, b) => a - b);
  const quantile = (q) => {
    const idx = (sorted.length - 1) * q;
    const lo = Math.floor(idx);
    const hi = Math.ceil(idx);
    return lo === hi ? sorted[lo] : sorted[lo] + (sorted[hi] - sorted[lo]) * (idx - lo);
  };
  const q25 = quantile(0.25);
  const median = quantile(0.5);
  const q75 = quantile(0.75);
  const p95 = quantile(0.95);
  return {
    n: sorted.length,
    min: Number(sorted[0].toFixed(3)),
    q25: Number(q25.toFixed(3)),
    median: Number(median.toFixed(3)),
    q75: Number(q75.toFixed(3)),
    iqr: Number((q75 - q25).toFixed(3)),
    p95: Number(p95.toFixed(3)),
    max: Number(sorted.at(-1).toFixed(3)),
    raw: sorted.map((v) => Number(v.toFixed(3))),
  };
};

const cmdOut = (cmd, args) => {
  try {
    return execFileSync(cmd, args, { encoding: "utf8", cwd: root }).trim();
  } catch {
    return "unknown";
  }
};

const envBase = {
  ...process.env,
  FLICK_STD_PATH: path.join(root, "packages/std"),
  FLICK_BACKENDS_PATH: path.join(root, "backends"),
};

/** Runs `flick check --project <dir>` and captures wall-clock ms and kernel peak RSS (MiB). */
const runCheck = (projectDir, cacheDir) => {
  const env = { ...envBase, XDG_CACHE_HOME: cacheDir };
  const py = [
    "import json, resource, subprocess, sys, time",
    "t0 = time.perf_counter()",
    "r = subprocess.run(sys.argv[1:], capture_output=True, text=True)",
    "dt = (time.perf_counter() - t0) * 1000.0",
    "rss_kib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss",
    "print(json.dumps({'status': r.returncode, 'ms': dt, 'rss_kib': rss_kib, 'out': r.stdout, 'err': r.stderr}))",
  ].join("; ");
  const res = spawnSync("python3", ["-c", py, flick, "check", "--project", projectDir], {
    env,
    encoding: "utf8",
  });
  assert.equal(res.status, 0, `wrapper failed: ${res.stderr}`);
  const parsed = JSON.parse(res.stdout);
  assert.equal(parsed.status, 0, `flick check failed on ${projectDir}:\n${parsed.out}\n${parsed.err}`);
  return {
    elapsedMs: parsed.ms,
    peakRssMiB: Number((parsed.rss_kib / 1024).toFixed(2)),
  };
};

const tmp = mkdtempSync(path.join(tmpdir(), "flick-type-red-bench-"));

const writeProject = (name, files) => {
  const dir = path.join(tmp, name);
  mkdirSync(dir, { recursive: true });
  writeFileSync(path.join(dir, "flick.toml"), 'schema-version = 1\n[project]\nkind = "lib"\n[dependencies]\nstd = "0.5.0"\n');
  for (const [rel, content] of Object.entries(files)) {
    const full = path.join(dir, rel);
    mkdirSync(path.dirname(full), { recursive: true });
    writeFileSync(full, content);
  }
  return dir;
};

const day20Src = readFileSync(path.join(root, "examples/advent-of-typescript-2023/src/Advent/Day20.fl"), "utf8");
const day22Src = readFileSync(path.join(root, "examples/advent-of-typescript-2023/src/Advent/Day22.fl"), "utf8");
const dtoSrc = readFileSync(path.join(root, "examples/type-level-records/src/Records/Dto.fl"), "utf8");

// 2x banner: doubles each line of test_0 and asserts the exact doubled 6-row result type.
const rows0 = [
  "░░░░░#░░░█▄░▄█ █▀▀ █▀█ █▀█ █ █ ░░░#░░░░░",
  "░░░#░░░#░█ ▀ █ █▀▀ ██▀ ██▀ ▀█▀ ░#░░░#░░░",
  "░░░░░#░░░▀ ░░▀ ▀▀▀ ▀ ▀ ▀ ▀ ░▀ ░░░░#░░░░░",
  "░░█▀▀ █ █ █▀█ █ █▀▀ ▀█▀ █▄░▄█ █▀█ █▀▀ ░░",
  "░░█ ░░█▀█ ██▀ █ ▀▀█ ░█ ░█ ▀ █ █▀█ ▀▀█ ░░",
  "░░▀▀▀ ▀ ▀ ▀ ▀ ▀ ▀▀▀ ░▀ ░▀ ░░▀ ▀ ▀ ▀▀▀ ░░",
];
const doubledRows = rows0.map((r) => `        ${JSON.stringify(r + r)},`).join("\n");
const day20x2Consumer = `module App.Banner2x exposing (..)
import Advent.Day20 exposing (..)
import Result exposing (Outcome(..))

test_2x :
  Banner (ToAsciiArt AdventFont "   * : * Merry * : *      * : * Merry * : *   \\n  Christmas    Christmas  ") ->
  Banner
    (Ok
      [
${doubledRows}
      ])
let test_2x b = b
`;

const banner1xConsumer = `module App.BannerUse exposing (..)
import Advent.Day20 exposing (..)
import Result exposing (Outcome(..))

check_banner :
  Banner (ToAsciiArt AdventFont "   * : * Merry * : *   \\n  Christmas  ") ->
  Banner
    (Ok
      [
${rows0.map((r) => `        ${JSON.stringify(r)},`).join("\n")}
      ])
let check_banner b = b

unrelated : Int -> Int
let unrelated x = x + 1
`;

const sudokuConsumer = `module App.SudokuUse exposing (..)
import Advent.Day22 exposing (..)
import Row exposing (Truth(..))

check_board1 : Verdict (Validate Board1) -> Verdict Yes
let check_board1 v = v

check_latin : Verdict (Validate LatinSquare) -> Verdict No
let check_latin v = v
`;

const dtoConsumer = `module App.DtoUse exposing (..)
import Records.Dto exposing (..)

check_v2 : V2 (Public User) -> { api_id : String; api_display : String; revision : Int }
let check_v2 v = v

check_patch : Patch (Public User) -> { api_id : Option Int; api_display : Option String }
let check_patch p = p
`;

const lspEditFixture = `module App.LspBench exposing (..)

type JoinAcc : Nat -> Symbol -> Symbol -> Symbol
type let rec JoinAcc n acc s =
  match n with
  | 0 -> acc
  | Succ m -> JoinAcc m (Symbol.Append acc s) s

type Helper : Symbol -> Symbol
type let Helper s = Symbol.Append "v1_" s

type Derived : Symbol -> Symbol
type let Derived s = Helper s

type Box (s : Symbol) = Box

derived_val : Box (Derived "ok") -> Box (Derived "ok")
let derived_val b = b

heavy_val : Box (JoinAcc 200 "" "ab") -> Box (JoinAcc 200 "" "ab")
let heavy_val b = b

unrelated : Int -> Int
let unrelated x = x + 1
`;

const positionOf = (text, needle) => {
  const idx = text.indexOf(needle);
  assert.ok(idx >= 0, `needle not found: ${needle}`);
  const before = text.slice(0, idx);
  const lines = before.split("\n");
  return { line: lines.length - 1, character: lines.at(-1).length + 1 };
};

const measureLsp = async (projectDir, fileRel, initialText, scenarios) => {
  const filePath = path.join(projectDir, fileRel);
  const uri = pathToFileURL(filePath).href;
  const cacheDir = path.join(tmp, `lsp-cache-${Math.random().toString(36).slice(2)}`);
  mkdirSync(cacheDir, { recursive: true });
  const client = connect(flick, { env: { ...envBase, XDG_CACHE_HOME: cacheDir } });
  const rss = sampleRss(client.server.pid);
  const out = {};
  try {
    await client.request("initialize", { capabilities: {}, rootUri: pathToFileURL(projectDir).href });
    client.send({ method: "initialized", params: {} });
    const opened = client.diagnostics(uri);
    client.send({ method: "textDocument/didOpen", params: { textDocument: { uri, languageId: "flick", version: 1, text: initialText } } });
    const diag = await opened;
    assert.ok(diag.params.diagnostics.every((d) => d.severity !== 1), JSON.stringify(diag.params.diagnostics));

    let version = 1;
    // Unrelated edit + hover
    if (scenarios.unrelated) {
      const times = [];
      const pos = positionOf(initialText, scenarios.unrelated.hoverNeedle);
      for (let i = 0; i < warmup + lspSamples; i++) {
        version += 1;
        const text = initialText.replace("let unrelated x = x + 1", `let unrelated x = x + ${i + 2}`);
        const started = performance.now();
        client.send({ method: "textDocument/didChange", params: { textDocument: { uri, version }, contentChanges: [{ text }] } });
        const reply = await client.request("textDocument/hover", { textDocument: { uri }, position: pos });
        const elapsed = performance.now() - started;
        const md = reply.result?.contents?.value ?? "";
        assert.ok(md.includes(scenarios.unrelated.expectContains), `unexpected hover: ${md}`);
        if (i >= warmup) times.push(elapsed);
      }
      out.unrelated_edit_ms = stats(times);
    }

    // Dependent helper edit + hover verifying updated answer
    if (scenarios.helperEdit) {
      const times = [];
      const pos = positionOf(initialText, scenarios.helperEdit.hoverNeedle);
      for (let i = 0; i < warmup + lspSamples; i++) {
        version += 1;
        const tag = `v${i + 2}_`;
        const text = initialText.replace('Symbol.Append "v1_" s', `Symbol.Append "${tag}" s`);
        const started = performance.now();
        client.send({ method: "textDocument/didChange", params: { textDocument: { uri, version }, contentChanges: [{ text }] } });
        const reply = await client.request("textDocument/hover", { textDocument: { uri }, position: pos });
        const elapsed = performance.now() - started;
        const md = reply.result?.contents?.value ?? "";
        assert.ok(md.includes(`"${tag}ok"`), `expected updated helper output "${tag}ok", got: ${md}`);
        if (i >= warmup) times.push(elapsed);
      }
      out.dependent_helper_edit_ms = stats(times);
    }

    // Cancelled live edit: start expensive hover, immediately cancel + edit, then verify recovery hover
    if (scenarios.cancelled) {
      const cancelTimes = [];
      const heavyPos = positionOf(initialText, scenarios.cancelled.heavyNeedle);
      const smallPos = positionOf(initialText, scenarios.cancelled.smallNeedle);
      for (let i = 0; i < warmup + lspSamples; i++) {
        const started = performance.now();
        const req = client.startRequest("textDocument/hover", {
          textDocument: { uri },
          position: heavyPos,
          maxSteps: 100000,
          maxDepth: 500,
        });
        client.send({ method: "$/cancelRequest", params: { id: req.id } });
        const reply = await req.reply;
        const elapsed = performance.now() - started;
        // Cancellation produces null/cancelled or completes cleanly; never errors
        assert.ok(reply.error === undefined || reply.error?.code === -32800, JSON.stringify(reply));
        if (i >= warmup) cancelTimes.push(elapsed);
      }
      // Verify the cancelled queries did not poison a subsequent hover.
      const follow = await client.request("textDocument/hover", { textDocument: { uri }, position: smallPos });
      const md = follow.result?.contents?.value ?? "";
      assert.ok(md.includes("Derived \"ok\" ="), `follow-up hover failed: ${md}`);
      out.cancelled_live_edit_ms = stats(cancelTimes);
    }

    const finalRss = readRss(client.server.pid);
    out.peak_rss_mib = Number(rss.stop().toFixed(2));
    out.retained_rss_mib = Number(finalRss.current.toFixed(2));
  } finally {
    client.server.kill();
    await new Promise((resolve) => {
      if (client.server.exitCode !== null || client.server.signalCode !== null) resolve();
      else client.server.once("exit", resolve);
    });
  }
  return out;
};

try {
  const projects = {
    banner_1x: writeProject("banner-1x", {
      "src/Advent/Day20.fl": day20Src,
      "src/App/BannerUse.fl": banner1xConsumer,
    }),
    banner_2x: writeProject("banner-2x", {
      "src/Advent/Day20.fl": day20Src,
      "src/App/Banner2x.fl": day20x2Consumer,
    }),
    sudoku: writeProject("sudoku", {
      "src/Advent/Day22.fl": day22Src,
      "src/App/SudokuUse.fl": sudokuConsumer,
    }),
    row_transform: writeProject("row-transform", {
      "src/Records/Dto.fl": dtoSrc,
      "src/App/DtoUse.fl": dtoConsumer,
    }),
    lsp_edits: writeProject("lsp-edits", {
      "src/App/LspBench.fl": lspEditFixture,
    }),
  };

  const cold = {};
  const warm = {};
  for (const key of ["banner_1x", "banner_2x", "sudoku", "row_transform"]) {
    const dir = projects[key];
    const coldMs = [];
    const coldRss = [];
    for (let i = 0; i < runs; i++) {
      const cache = path.join(tmp, `cold-${key}-${i}`);
      mkdirSync(cache, { recursive: true });
      const r = runCheck(dir, cache);
      coldMs.push(r.elapsedMs);
      if (r.peakRssMiB !== null) coldRss.push(r.peakRssMiB);
    }
    const warmCache = path.join(tmp, `warm-${key}`);
    mkdirSync(warmCache, { recursive: true });
    runCheck(dir, warmCache); // prewarm .iface & cache
    const warmMs = [];
    const warmRss = [];
    for (let i = 0; i < runs; i++) {
      const r = runCheck(dir, warmCache);
      warmMs.push(r.elapsedMs);
      if (r.peakRssMiB !== null) warmRss.push(r.peakRssMiB);
    }
    cold[key] = {
      time_ms: stats(coldMs),
      peak_rss_mib: coldRss.length ? stats(coldRss) : null,
    };
    warm[key] = {
      time_ms: stats(warmMs),
      peak_rss_mib: warmRss.length ? stats(warmRss) : null,
    };
  }

  const lspBanner = await measureLsp(projects.banner_1x, "src/App/BannerUse.fl", banner1xConsumer, {
    unrelated: { hoverNeedle: "ToAsciiArt AdventFont", expectContains: "Ok [" },
  });
  const lspEdits = await measureLsp(projects.lsp_edits, "src/App/LspBench.fl", lspEditFixture, {
    unrelated: { hoverNeedle: 'Derived "ok"', expectContains: '"v1_ok"' },
    helperEdit: { hoverNeedle: 'Derived "ok"', expectContains: "_ok" },
    cancelled: { heavyNeedle: 'JoinAcc 200 "" "ab"', smallNeedle: 'Derived "ok"' },
  });

  const report = {
    meta: {
      date: new Date().toISOString(),
      revision: cmdOut("git", ["rev-parse", "HEAD"]),
      flick_binary: flick,
      cpu: cpus()[0]?.model ?? "unknown",
      logical_cpus: availableParallelism(),
      total_ram_gib: Number((totalmem() / 1024 ** 3).toFixed(1)),
      os: `${platform()} ${release()} ${arch()}`,
      rustc: cmdOut("rustc", ["--version"]),
      node: process.version,
      runs,
      lsp_samples: lspSamples,
      warmup,
    },
    cold_check: cold,
    warm_repeated_import: warm,
    lsp_banner: lspBanner,
    lsp_edits: lspEdits,
  };

  const json = JSON.stringify(report, null, 2);
  if (values.out) {
    mkdirSync(path.dirname(path.resolve(values.out)), { recursive: true });
    writeFileSync(path.resolve(values.out), `${json}\n`);
  }
  console.log(json);
} finally {
  rmSync(tmp, { recursive: true, force: true });
}
