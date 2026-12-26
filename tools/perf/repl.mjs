// The time a fresh `flick repl` takes to start, define a function and call
// it: spawn to exit of `flick repl --eval 'let twice x = x * 2' --eval
// 'twice 21'` outside a project, the median of five processes. A warm run
// reads the built-in modules from a cache an earlier run filled; a cold one
// starts on an empty cache, as the first run after rebuilding flick does; a
// seeded one too, beside the files a release brings, as the first run after
// installing it does. Run alone, it prints all three and fails when the warm
// or the seeded one takes longer than LIMIT.
//
//   node tools/perf/repl.mjs <flick binary>
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { seedBuiltins } from "../release/seed.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const RUNS = 5;
/** The most a warm or a seeded first phrase may take, in ms. */
export const LIMIT = 500;

const median = (xs) => [...xs].sort((a, b) => a - b)[Math.floor(xs.length / 2)];

const once = (flick, cwd, cache, seed) => {
  const started = performance.now();
  const { status, stdout, stderr } = spawnSync(
    flick,
    ["repl", "--color", "never", "--eval", "let twice x = x * 2", "--eval", "twice 21"],
    // this checkout's std, so an empty cache never fetches one
    { cwd, encoding: "utf8", env: { ...process.env, XDG_CACHE_HOME: cache, FLICK_STD_PATH: path.join(root, "packages/std"), FLICK_SEED_DIR: seed } },
  );
  const elapsed = performance.now() - started;
  if (status !== 0 || !stdout.includes("42")) throw new Error(`flick repl exited with ${status}: ${stdout}${stderr}`);
  return elapsed;
};

/** The median ms of a fresh REPL's first function call, on a warm cache or on an empty one each run, `seeded` or not. */
export const replFirstEval = (flick, { cold = false, seeded = false } = {}) => {
  const dir = mkdtempSync(path.join(tmpdir(), "flick-repl-"));
  try {
    const empty = cold || seeded;
    const cache = (run) => path.join(dir, empty ? `cache-${run}` : "cache");
    const seed = path.join(dir, "seed");
    if (seeded) seedBuiltins({ flick, seedDir: seed, std: path.join(root, "packages/std") });
    if (!empty) once(flick, dir, cache(0), seed);
    return Math.round(median(Array.from({ length: RUNS }, (_, run) => once(flick, dir, cache(run), seed))));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const flick = path.resolve(process.argv[2] ?? "target/release/flick");
  const warm = replFirstEval(flick);
  const seeded = replFirstEval(flick, { seeded: true });
  const cold = replFirstEval(flick, { cold: true });
  console.log(`repl first eval: warm ${warm} ms, seeded ${seeded} ms (limit ${LIMIT} ms), cold ${cold} ms`);
  for (const [name, ms] of Object.entries({ warm, seeded })) {
    if (ms <= LIMIT) continue;
    console.error(`error: a ${name} first phrase takes ${ms} ms, past ${LIMIT} ms`);
    process.exitCode = 1;
  }
}
