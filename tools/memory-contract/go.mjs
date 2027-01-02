// What a Go build takes from the heap, case by case of Allocations.fl: the
// objects the Go runtime counted in a round, and beside them the values the
// Go compiler says escape. Neither follows from the other: the compiler also
// names paths a run never takes, and not what the Flick runtime allocates.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { appendFileSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";

// Whether a round of the case takes memory, and the functions each round runs.
const cases = {
  direct: [false, "direct", "step"],
  indirect: [true, "through", "step", "back"],
  captured: [true, "captured", "reader", "step"],
  boxed: [true, "boxed", "opened", "next", "step"],
  growth: [true, "growth", "grown", "step"],
  "small array": [true, "array", "filled", "step"],
  "large array": [true, "array", "filled", "step"],
  foreign: [false, "outside"],
  ok: [false, "halves", "half", "step"],
  error: [true, "halves", "half", "step"],
  reserved: [false, "written", "step"],
  lent: [true, "lent", "reserved", "written", "step"],
  "short view": [false, "kept", "step"],
};
const rounds = 1000;
// The area of 16 numbers of 4 bytes, with the records of its pool and slot.
const reserved = 16 * 4 + 2 * 16;

// `build` compiles `app` and `run` starts a file; `reports` has what the
// compiler said about the memory of each file.
export function goHeap(profile, { app, env, build, run, reports }) {
  const executable = process.platform === "win32" ? "flick-main.exe" : "flick-main";
  const target = kind => build(app, kind, "go", ["--target", "go"], executable);
  const file = target(profile);
  const cold = reports.get(file);
  assert.deepEqual(reports.get(target(profile)), cold, "a cached build has the same report");
  const log = join(app, "run.json");
  const measure = (name, count) => {
    run(file, [name, `${count}`], { env: { ...env, FLICK_MEMORY: log } });
    return JSON.parse(readFileSync(log, "utf8")).allocations;
  };
  const escapes = compilerSays(app, env,
    build(app, profile, "go-sources", ["--target", "go", "--sources-only"], "go/main/main.go"));
  const results = Object.entries(cases).map(([name, [allocates, ...functions]]) => {
    // the start and the end of a run cancel out; the collector's own objects do not
    const perRound = Math.round((measure(name, 2 * rounds) - measure(name, rounds)) / rounds * 10) / 10;
    assert.equal(perRound > 0, allocates, `${name} on Go ${profile}: ${perRound} allocations in a round`);
    return { name, perRound, escapes: Object.fromEntries(functions.map(it => [it, escapes[it] ?? 0])) };
  });

  // The report shows a run of this very file, and of no other.
  const count = measure("reserved", rounds);
  const config = join(app, "flick.toml");
  const plain = readFileSync(config, "utf8");
  appendFileSync(config, `[target.go.memory]\nversion = 1\nmeasured = "run.json"\n`);
  const own = reports.get(target(profile));
  const other = reports.get(target(profile === "debug" ? "release" : "debug"));
  writeFileSync(config, plain);
  const bytes = name => own.figures.find(it => it.name === name).bytes;
  assert.deepEqual([bytes("static"), bytes("static at most")], [reserved, reserved]);
  assert.deepEqual(own.allocations, { count, basis: "measured", source: "`run.json`" });
  assert.deepEqual(other.allocations,
    { count: null, basis: "unknown", source: "`run.json` was measured with another artifact" });
  return { profile, toolchain: own.artifact.toolchain, cases: results };
}

// How many values escape to the heap in each function, from a build of the
// emitted sources by Go alone.
function compilerSays(app, env, main) {
  const { status, stderr } = spawnSync("go", ["build", "-gcflags=-m", "-o", join(app, "from-sources"), "."],
    { cwd: dirname(main), env: { ...env, GOFLAGS: "-mod=mod", GOTOOLCHAIN: "local" }, encoding: "utf8" });
  assert.equal(status, 0, stderr);
  const lines = readFileSync(join(app, "src/Allocations.fl"), "utf8").split("\n");
  const counts = {};
  for (const [, line] of stderr.matchAll(/Allocations\.fl:(\d+)[^\n]* (?:escapes|moved) to heap/g)) {
    const [, name] = lines.slice(0, Number(line)).findLast(it => it.startsWith("let ")).split(" ");
    counts[name] = (counts[name] ?? 0) + 1;
  }
  assert.ok(counts.reader > 0, "the Go compiler no longer says what escapes");
  return counts;
}
