// Compare the pinned JS guest at a pre-composition revision with this checkout.
// node tools/bench/gather.mjs target/debug/flick <baseline-ref>
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { cpus, loadavg } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { classifyDelta, median } from "./opt_measure_stats.mjs";

const root = resolve(import.meta.dirname, "../..");
const seed = 7, passes = 32, warm = 10, pairs = 31;
let state = seed;
function draw(bound) {
  state ^= state << 13;
  state ^= state >>> 17;
  state ^= state << 5;
  return (state >>> 0) % bound;
}
const q = Array.from({ length: 1024 }, () => draw(4096));
const p = Array.from({ length: 128 }, () => draw(q.length));
const source = `module Main exposing (main, run_batch, sample, select)
import List
import Option

gather : List Int -> List Int -> List Int
let gather xs indices = List.map (fun i -> Option.with_default (-1) (List.at i xs)) indices

select : List Int -> List Int
let select xs = gather (gather xs [${q}]) [${p}]

sample : Int -> List Int
let sample seed = select (List.map (fun i -> (17 * i + seed) % 1009) (List.range 0 4096))

run_batch : Int -> Int -> Int
let run_batch seed iters =
  let mut i = 0
  let mut acc = 0
  while i < iters do
    acc = acc + List.fold_left (+) 0 (sample (seed + i))
    i = i + 1
  acc

main : Unit -> Unit
let main () = ()
`;
const expected = xs => p.map(i => xs[q[i]] ?? -1);
const inputs = Array.from({ length: passes }, (_, t) => Array.from({ length: 4096 }, (_, i) => (17 * i + seed + t) % 1009));
const checksum = inputs.flatMap(expected).reduce((a, b) => a + b, 0);
assert.equal(checksum, 2045781);

async function measure(dir, start) {
  const versions = await Promise.all(["before", "after"].map(name => import(pathToFileURL(join(dir, name, "Main.js")))));
  for (const mod of versions) {
    for (const xs of [[], [13], inputs[0].slice(0, 1700), inputs[0].map((_, i) => i), ...inputs]) {
      assert.deepEqual(mod.select(xs), expected(xs));
    }
    inputs.forEach((xs, i) => assert.deepEqual(mod.sample(seed + i), expected(xs)));
  }
  const ms = [[], []];
  for (let i = -warm; i < pairs; i++) {
    for (const index of ((i + start) & 1) ? [1, 0] : [0, 1]) {
      const run = versions[index].run_batch$2;
      const t = process.hrtime.bigint();
      const sum = run(seed, passes);
      const duration = Number(process.hrtime.bigint() - t) / 1e6;
      assert.equal(sum, checksum);
      if (i >= 0) ms[index].push(duration);
    }
  }
  // Instrument reads only after timing to keep proxy accesses out of V8's hot paths.
  const reads = versions.map(mod => {
    let count = 0;
    const xs = new Proxy(inputs[0], { get(list, prop) {
      if (typeof prop === "string" && /^\d+$/.test(prop)) count++;
      return list[prop];
    } });
    assert.deepEqual(mod.select(xs), expected(inputs[0]));
    return count;
  });
  assert.deepEqual(reads, [1024, 128]);
  return { reads, ms, medians: ms.map(median), load: loadavg() };
}

function compare(binary, revision) {
  const git = (...args) => execFileSync("git", args, { cwd: root, maxBuffer: 1 << 26 });
  const sha = git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").toString().trim();
  mkdirSync(join(root, "target/bench"), { recursive: true });
  const dir = mkdtempSync(join(root, "target/bench/gather-"));
  const file = join(dir, "Main.fl");
  writeFileSync(file, source);
  const old = join(dir, "backends");
  mkdirSync(join(old, "js/package"), { recursive: true });
  for (const name of ["backend.json", "component.wasm"]) {
    writeFileSync(join(old, "js/package", name), git("show", sha + ":backends/js/package/" + name));
  }
  const pins = [];
  for (const [label, backends, lists] of [["before", old, [q, p]], ["after", join(root, "backends"), [p.map(i => q[i])]]]) {
    const out = join(dir, label);
    pins.push(JSON.parse(readFileSync(join(backends, "js/package/backend.json"), "utf8")).sha256);
    execFileSync(binary, ["build", file, "--target", "js", "--runtime", "rt", "--profile", "release", "--out-dir", out], {
      cwd: root, stdio: "inherit", env: { ...process.env, FLICK_STD_PATH: join(root, "packages/std"),
        FLICK_BACKENDS_PATH: backends, FLICK_BACKENDS_INDEX: "" },
    });
    const js = readFileSync(join(out, "Main.js"), "utf8");
    const select = js.slice(js.indexOf("export const select ="), js.indexOf("export const sample ="));
    assert.deepEqual([...select.matchAll(/\[([\d,\s]+)\]/g)].map(m => m[1].split(",").map(Number)), lists);
    assert.ok(js.includes("return select(") && js.includes("= sample("));
  }
  assert.notEqual(pins[0], pins[1], "the two builds need different components");
  const runs = Array.from({ length: 5 }, (_, i) =>
    JSON.parse(execFileSync(process.execPath, [import.meta.filename, "--sample", dir, String(i % 2)], { encoding: "utf8" })));
  const summary = classifyDelta(runs.map(r => r.medians[0]), runs.map(r => r.medians[1]));
  const report = { sha, pins, cpu: cpus()[0].model, node: process.version, seed, passes, warm, pairs, checksum, runs, summary };
  writeFileSync(join(dir, "results.json"), JSON.stringify(report, null, 2) + "\n");
  console.log({ dir, checksum, reads: runs[0].reads, summary });
}

const [binary, revision, start] = process.argv.slice(2);
if (!revision) throw new Error("Usage: node tools/bench/gather.mjs <flick> <baseline-ref>");
if (binary === "--sample") console.log(JSON.stringify(await measure(revision, Number(start))));
else compare(resolve(binary), revision);
