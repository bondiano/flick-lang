// JavaScript programs on Node: runs that share a process, and what a run takes.
import assert from "node:assert/strict";
import { once } from "node:events";
import { appendFileSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { Worker } from "node:worker_threads";

// Two runs of one program in one process, each in a worker. Both hold the
// static area of Instances.fl at once, so neither sees what the other wrote; a
// run that is stopped with the area in its hands leaves nothing to the next.

async function start(file) {
  const worker = new Worker(file, { stdout: true });
  const run = { worker, ended: false };
  const exit = once(worker, "exit").then(() => { run.ended = true; });
  const [line] = await Promise.race([once(worker.stdout.setEncoding("utf8"), "data"), exit.then(() => ["ended"])]);
  return Object.assign(run, { line: line.trim() });
}

/** The first line of each run: the first, one beside it, and a restart of the first. */
export async function instances(file) {
  const first = await start(file);
  const second = await start(file);
  assert.deepEqual([first.ended, second.ended], [false, false], "both runs hold the area at once");
  await first.worker.terminate();
  const again = await start(file);
  assert.equal(second.ended, false);
  await Promise.all([second, again].map(it => it.worker.terminate()));
  return [first, second, again].map(it => it.line);
}

// Whether a round of the case takes memory from the engine's heap in a release
// build, and how many rounds show it without a collection.
const cases = {
  direct: [false, 20000],
  indirect: [true, 20000],
  captured: [true, 20000],
  boxed: [true, 20000],
  growth: [true, 200],
  "small array": [true, 20000],
  "large array": [true, 20],
  foreign: [true, 20000],
  ok: [true, 20000],
  error: [true, 20000],
  reserved: [true, 20000],
  lent: [true, 20000],
  "short view": [false, 20000],
};
// The area of 16 numbers of 4 bytes, with the records of its pool and slot.
const reserved = 16 * 4 + 2 * 16;
const block = 2 ** 20;

// Prints what the heap holds at the end of a run that collects nothing.
const probe = `data:text/javascript,process.on("exit",()=>{const m=process.memoryUsage();console.log(m.heapUsed+m.arrayBuffers)})`;
const uncollected = ["--min-semi-space-size=256", "--max-semi-space-size=256", "--import", probe];

/**
 * What the runtime counts in a round of each case of Allocations.fl, and beside
 * it the bytes the engine takes. The counters see leases, views and blocks:
 * a case where they stand still may still allocate with every round.
 */
export function jsHeap(profile, runtime, { app, env, build, run, reports }) {
  const target = kind => build(app, kind, `js-${runtime}`, ["--target", "js", "--runtime", runtime], "flick-main.js");
  const file = target(profile);
  const log = join(app, "run.json");
  const logged = (name, count) => {
    run(process.execPath, ["--import", "@flick-lang/runtime/rt/runner/memory", file, name, `${count}`],
      { cwd: app, env: { ...env, FLICK_MEMORY: log } });
    return JSON.parse(readFileSync(log, "utf8"));
  };
  const heap = (name, count) =>
    Number(run(process.execPath, [...uncollected, file, name, `${count}`]).split("\n").at(-1));
  const results = Object.entries(cases).map(([name, [allocates, rounds]]) => {
    // the start and the end of a run cancel out
    const [once, twice] = [logged(name, rounds), logged(name, 2 * rounds)];
    const made = Object.fromEntries(Object.entries(twice.made).map(([kind, n]) => [kind, (n - once.made[kind]) / rounds]));
    const leases = name === "lent" ? 1 : 0;
    assert.deepEqual(made, { blocks: 0, views: 0, leases, copies: 0 }, `${name} on ${runtime} ${profile}`);
    assert.deepEqual([twice.peaks, twice.used], [once.peaks, once.used], "more rounds reserve nothing more");
    assert.deepEqual(twice.peaks, { static: reserved, buffers: 0 });
    // four bytes in sight keep the whole block
    assert.ok(twice.backing >= block && twice.backing < 2 * block, `${twice.backing} bytes of backing`);
    const bytes = Math.round((heap(name, 2 * rounds) - heap(name, rounds)) / rounds);
    if (profile === "release" && runtime === "rt") {
      assert.equal(bytes > 8, allocates, `${name}: ${bytes} bytes in a round`);
    }
    return { name, bytes, leases };
  });

  // The report shows a run of these very modules, and of no other.
  const { made, engine } = logged("reserved", 1);
  const config = join(app, "flick.toml");
  const plain = readFileSync(config, "utf8");
  appendFileSync(config, `[target.js.memory]\nversion = 1\nmeasured = "run.json"\n`);
  const own = reports.get(target(profile));
  const other = reports.get(target(profile === "debug" ? "release" : "debug"));
  writeFileSync(config, plain);
  const figure = name => own.figures.find(it => it.name === name);
  assert.deepEqual([figure("static").bytes, figure("static").basis], [reserved, "limit"]);
  assert.deepEqual([figure("static at most").bytes, figure("static at most").source], [reserved, `\`run.json\`, ${engine}`]);
  assert.deepEqual([own.allocations.count, own.allocations.made], [null, made]);
  assert.deepEqual(other.allocations,
    { count: null, basis: "unknown", source: "`run.json` was measured with another artifact" });
  return { profile, runtime, engine, cases: results };
}
