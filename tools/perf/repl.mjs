// The time a fresh `flick repl` takes to start, define a function and call
// it: spawn to exit of `flick repl --eval 'let twice x = x * 2' --eval
// 'twice 21'` outside a project, the median of five processes. A warm run
// reads the built-in modules from a cache an earlier run filled; a cold one
// starts on an empty cache, as the first run after installing or rebuilding
// flick does. Run alone, it prints both and fails when the warm one takes
// longer than WARM_LIMIT.
//
//   node tools/perf/repl.mjs <flick binary>
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const RUNS = 5;
/** The most a warm first phrase may take, in ms. */
export const WARM_LIMIT = 500;

const median = (xs) => [...xs].sort((a, b) => a - b)[Math.floor(xs.length / 2)];

const once = (flick, cwd, cache) => {
  const started = performance.now();
  const { status, stdout, stderr } = spawnSync(
    flick,
    ["repl", "--color", "never", "--eval", "let twice x = x * 2", "--eval", "twice 21"],
    // this checkout's std, so an empty cache never fetches one
    { cwd, encoding: "utf8", env: { ...process.env, XDG_CACHE_HOME: cache, FLICK_STD_PATH: path.join(root, "packages/std") } },
  );
  const elapsed = performance.now() - started;
  if (status !== 0 || !stdout.includes("42")) throw new Error(`flick repl exited with ${status}: ${stdout}${stderr}`);
  return elapsed;
};

/** The median ms of a fresh REPL's first function call, on a warm cache or on an empty one each run. */
export const replFirstEval = (flick, { cold = false } = {}) => {
  const dir = mkdtempSync(path.join(tmpdir(), "flick-repl-"));
  try {
    const cache = (run) => path.join(dir, cold ? `cache-${run}` : "cache");
    if (!cold) once(flick, dir, cache(0));
    return Math.round(median(Array.from({ length: RUNS }, (_, run) => once(flick, dir, cache(run)))));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const flick = path.resolve(process.argv[2] ?? "target/release/flick");
  const warm = replFirstEval(flick);
  const cold = replFirstEval(flick, { cold: true });
  console.log(`repl first eval: warm ${warm} ms (limit ${WARM_LIMIT} ms), cold ${cold} ms`);
  if (warm > WARM_LIMIT) {
    console.error(`error: a warm first phrase takes ${warm} ms, past ${WARM_LIMIT} ms`);
    process.exitCode = 1;
  }
}
