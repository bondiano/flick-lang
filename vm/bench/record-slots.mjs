// Run against optimized Flick executables from two revisions; each builds its own release images.
// node vm/bench/record-slots.mjs <baseline> [candidate] > samples.json
// Add --control target/e2e/examples/record_slot_control to compare name and slot in one binary.
// Set --sites-rounds 200 to run the unscaled projection_sites.fl workload.
import assert from "node:assert/strict";
import { spawn, spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { cpus, loadavg, tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { createInterface } from "node:readline";
import { parseArgs } from "node:util";

const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: {
    control: { type: "string" },
    samples: { type: "string", default: "7" },
    reads: { type: "string", default: "100000" },
    "sites-rounds": { type: "string", default: "2" },
  },
});
assert.ok(positionals.length === 1 || positionals.length === 2, "supply baseline and optionally candidate executables");
const binaries = positionals.map((binary) => resolve(binary));
if (values.control) assert.equal(binaries.length, 2, "--control requires both baseline and candidate");
const readsPerIteration = 16;
const [samples, reads, rounds] = [values.samples, values.reads, values["sites-rounds"]].map(Number);
assert.ok([samples, reads, rounds].every((n) => Number.isSafeInteger(n) && n > 0));
assert.ok(reads % (2 * readsPerIteration) === 0 && reads * 34 < 2147483647, "use whole pairs of read batches with an Int checksum");
const widths = [4, 32];
const cases = widths.flatMap((width) => [0, width / 2, width - 1].map((slot) => ({ width, slot })));
const label = (i) => `field_${String(i).padStart(2, "0")}`;
const root = resolve(import.meta.dirname, "../..");
const dir = realpathSync(mkdtempSync(join(tmpdir(), "flick-vm-record-slots-")));

function microSource() {
  const lines = ["module App.Main exposing (main)", ""];
  for (const width of widths) {
    const fields = Array.from({ length: width }, (_, i) => label(i));
    lines.push(`type alias Row${width} = { ${fields.map((f) => f + " : Int").join("; ")} }`, "",
      `make_${width} : Int -> Row${width}`, `let make_${width} seed =`,
      `  { ${fields.map((f, i) => f + " = seed + " + i).join("; ")} }`, "");
  }
  for (const { width, slot } of cases) {
    lines.push(`scan_${width}_${slot} : Row${width} -> Row${width} -> Int -> Int`,
      `let scan_${width}_${slot} a b count =`,
      `  let mut i = count / ${readsPerIteration}`, "  let mut acc = 0", "  while i > 0 do",
      "    let row = if i % 2 == 0 then a else b",
      `    acc = acc + ${Array(readsPerIteration).fill("row." + label(slot)).join(" + ")}`, "    i = i - 1", "  acc", "");
  }
  lines.push("measure : (Int -> Int) -> Int ->{Host.Clock, Host.Console; AppError} Unit",
    "let measure scan count =", "  let warm = scan 1024", "  let before = Clock.monotonic_time_nanos ()",
    "  let checksum = scan count", "  let after = Clock.monotonic_time_nanos ()",
    "  Platform.stdout_line (show warm)", "  Platform.stdout_line (show checksum)",
    "  Platform.stdout_line (show (after - before))", "",
    "main : Unit ->{Host.Arguments, Host.Clock, Host.Console; AppError} Unit", "let main () =",
    "  let seed = Option.with_default 1 (Option.bind Int.parse (List.head (Platform.args ())))",
    '  Platform.stdout_line "ready"', "  let before = Clock.monotonic_time_nanos ()");
  for (const width of widths) {
    lines.push(`  let a_${width} = make_${width} seed`, `  let b_${width} = make_${width} (seed + 1)`);
  }
  lines.push("  let after = Clock.monotonic_time_nanos ()", "  Platform.stdout_line (show (after - before))");
  for (const { width, slot } of cases) {
    lines.push(`  measure (scan_${width}_${slot} a_${width} b_${width}) ${reads}`);
  }
  return lines.join("\n") + "\n";
}

// Arithmetic model of the eight access paths and the check performed by projection_sites.fl.
function projectionChecksum() {
  const mod = 1000003;
  const sums = Array(8).fill(0);
  for (let i = 0; i < 1000; i++) {
    const fields = [i, i * 2, i % 7, i % 11, i, i + 1, i + 2, i + 3];
    fields.forEach((field, j) => { sums[j] = (sums[j] + field) % mod; });
  }
  const first = [0, 0, 3, 0, 1, 0, 0, 2];
  let round = 0;
  for (let i = 0; i < 64; i++) round += sums[i % 8] + first[i % 8] + i;
  let total = 0;
  for (let i = 0; i < rounds; i++) total = (total * 31 + round) % mod;
  return total;
}

function build(binary, input, out) {
  const start = performance.now();
  const child = spawnSync(binary, ["build", input, "--target", "vm", "--profile", "release", "--out-dir", out],
    { encoding: "utf8" });
  if (child.status !== 0) throw new Error(child.stderr || child.error || child.stdout);
  return performance.now() - start;
}

async function execute(binary, image) {
  const start = performance.now();
  const child = spawn(binary, ["run", "--target", "vm", "--vm-tier", "engine", "--native", "off", image, "--", "1"]);
  const lines = [];
  let readyMs;
  let error = "";
  createInterface({ input: child.stdout }).on("line", (line) => {
    if (line === "ready") readyMs = performance.now() - start;
    else lines.push(line);
  });
  child.stderr.on("data", (chunk) => { error += chunk; });
  await new Promise((done, fail) => {
    child.on("error", fail);
    child.on("close", (code) => code === 0 ? done() : fail(new Error(`exit ${code}\n${error}`)));
  });
  return { lines, readyMs, wallMs: performance.now() - start };
}

function distribution(samples) {
  const ordered = [...samples].sort((a, b) => a - b);
  const quantile = (p) => {
    const index = (ordered.length - 1) * p;
    const lower = Math.floor(index);
    return ordered[lower] + (ordered[Math.ceil(index)] - ordered[lower]) * (index - lower);
  };
  return { median: quantile(0.5), iqr: quantile(0.75) - quantile(0.25) };
}

try {
  const micro = join(dir, "Fields.fl");
  writeFileSync(micro, microSource());
  const sites = join(dir, "Sites.fl");
  const original = readFileSync(join(root, "tools/bench/projection_sites.fl"), "utf8");
  const entry = "(List.range 0 1000)) 200 0";
  assert.ok(original.includes(entry), "check benchmark inputs and checksum against projection_sites.fl");
  writeFileSync(sites, original.replace(entry, `(List.range 0 1000)) ${rounds} 0`));
  const expectedSites = String(projectionChecksum());
  const data = binaries.map((binary, i) => {
    const microDir = join(dir, `fields-${i}`);
    const sitesDir = join(dir, `sites-${i}`);
    return { binary, microImage: join(microDir, "main.fvm"), sitesImage: join(sitesDir, "main.fvm"),
      buildMs: { fields: build(binary, micro, microDir), sites: build(binary, sites, sitesDir) }, samples: [] };
  });
  let counters;
  if (values.control) {
    const candidate = data[1];
    const convert = (image, name) => {
      const path = join(dir, name + "-named.fvm");
      const child = spawnSync(resolve(values.control), [image, path], { encoding: "utf8" });
      if (child.status !== 0) throw new Error(child.stderr || child.error || child.stdout);
      const counts = JSON.parse(child.stdout);
      const { slots, names } = counts.preparationNs;
      assert.equal(slots.length, 7);
      assert.equal(slots.length, names.length);
      assert.ok([...slots, ...names].every((ns) => ns > 0));
      counts.preparationSummary = { slotNs: distribution(slots), nameNs: distribution(names),
        pairedChangePct: distribution(slots.map((ns, i) => (ns / names[i] - 1) * 100)) };
      assert.equal(counts.slots.dispatches, counts.names.dispatches);
      assert.equal(counts.slots.frames, counts.names.frames);
      return { path, counts };
    };
    const fields = convert(candidate.microImage, "fields");
    const sites = convert(candidate.sitesImage, "sites");
    assert.equal(fields.counts.converted, cases.length * readsPerIteration);
    assert.equal(fields.counts.slots.slotReads, cases.length * (reads + 1024));
    assert.equal(fields.counts.slots.fallbacks, 0);
    assert.equal(fields.counts.slots.nameReads, 0);
    assert.equal(fields.counts.names.nameReads, fields.counts.slots.slotReads);
    counters = { fields: fields.counts, sites: sites.counts };
    data.push({ binary: candidate.binary, microImage: fields.path, sitesImage: sites.path,
      buildMs: null, samples: [] });
  }
  const orders = data.length === 3
    ? [[0, 1, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0], [1, 0, 2], [0, 2, 1]]
    : data.length === 2 ? [[0, 1], [1, 0]] : [[0]];
  console.error("Images prepared; starting timed samples.");
  const initialLoad = loadavg();
  for (let run = 0; run <= samples; run++) {
    for (const index of orders[run % orders.length]) {
      const item = data[index];
      const fields = await execute(item.binary, item.microImage);
      assert.ok(Number.isFinite(fields.readyMs));
      const constructionNs = Number(fields.lines.shift()?.replace(/n$/, ""));
      assert.ok(constructionNs > 0);
      assert.equal(fields.lines.length, cases.length * 3);
      const nsPerRead = cases.map(({ slot }, i) => {
        assert.equal(Number(fields.lines[i * 3]), 1024 * (slot + 1.5));
        assert.equal(Number(fields.lines[i * 3 + 1]), reads * (slot + 1.5));
        const nanos = Number(fields.lines[i * 3 + 2].replace(/n$/, ""));
        assert.ok(nanos > 0);
        return nanos / reads;
      });
      const projection = await execute(item.binary, item.sitesImage);
      assert.deepEqual(projection.lines, [expectedSites]);
      if (run) item.samples.push({ startToReadyMs: fields.readyMs, constructionNs, nsPerRead,
        fieldsWallMs: fields.wallMs, sitesWallMs: projection.wallMs });
    }
  }
  const results = data.map(({ binary, buildMs, samples }, i) => ({
    variant: ["baseline", "candidate", "candidateByName"][i], binary, buildMs, samples,
    summary: {
      nsPerRead: cases.map((_, i) => distribution(samples.map((s) => s.nsPerRead[i]))),
      startToReadyMs: distribution(samples.map((s) => s.startToReadyMs)),
      constructionNs: distribution(samples.map((s) => s.constructionNs)),
      fieldsWallMs: distribution(samples.map((s) => s.fieldsWallMs)),
      sitesWallMs: distribution(samples.map((s) => s.sitesWallMs)),
    },
  }));
  function pairedChange(baseline, candidate) {
    const change = (value) => distribution(baseline.samples.map((before, i) =>
      (value(candidate.samples[i]) / value(before) - 1) * 100));
    return {
      nsPerRead: cases.map((_, i) => change((s) => s.nsPerRead[i])),
      startToReadyMs: change((s) => s.startToReadyMs),
      constructionNs: change((s) => s.constructionNs),
      fieldsWallMs: change((s) => s.fieldsWallMs),
      sitesWallMs: change((s) => s.sitesWallMs),
    };
  }
  const pairedChangePct = data.length >= 2 ? pairedChange(data[0], data[1]) : undefined;
  const sameBinaryChangePct = values.control ? pairedChange(data[2], data[1]) : undefined;
  console.log(JSON.stringify({ cpu: cpus()[0].model, node: process.version, reads, rounds,
    readsPerIteration, initialLoad, finalLoad: loadavg(), excludedWarmupRuns: 1, expectedSites, cases, results, counters, pairedChangePct, sameBinaryChangePct }, null, 2));
} finally {
  rmSync(dir, { recursive: true, force: true });
}
