// Request preparation and emission of `flick build --target js` against the
// width of an import graph (wide-graph.mjs): a module of a project whose
// request preparation is linear costs the same at every width, while
// quadratic work shows as a per-module cost that grows with it.
//
//   node tools/perf/build-scaling.mjs <flick binary> [--widths 10,100,1000] [--runs 3]
import { appendFileSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { writeWideGraph } from "./wide-graph.mjs";

/** The `timings` event of a `--diagnostics json` stderr, or undefined. */
export const timingsEvent = (stderr) =>
  stderr
    .split("\n")
    .filter((line) => line.startsWith("{"))
    .map((line) => {
      try {
        return JSON.parse(line);
      } catch {
        return undefined;
      }
    })
    .findLast((event) => event?.type === "timings");

/** Milliseconds of the stage `label` of a timings event, NaN when it did not run. */
export const stageMillis = (event, label) => {
  const stage = event?.stages?.find((s) => s.label === label);
  return stage === undefined ? NaN : stage.micros / 1000;
};

/** Milliseconds of the phases named `label` of a timings event together, NaN when none ran. */
export const phaseMillis = (event, label) => {
  const found = (event?.phases ?? []).filter((p) => p.label === label);
  return found.length === 0 ? NaN : found.reduce((sum, p) => sum + p.micros, 0) / 1000;
};

/**
 * Request preparation per own module of the widest graph over that of the
 * narrowest, rounded to hundredths: linear preparation, whose fixed part the
 * built-in modules make large, gives less than 1, while preparation quadratic
 * in the modules gives about the ratio of the widths.
 */
export const perModuleRatio = (rows) => {
  const [narrow, wide] = [rows[0], rows.at(-1)];
  return Math.round((wide.perModule / narrow.perModule) * 100) / 100;
};

/** The phase that times the whole request preparation, nested inside "Emitting backend output". */
export const PREPARE = "backend prepare request";

const median = (xs) => [...xs].sort((a, b) => a - b)[Math.floor(xs.length / 2)];

/** The message of the first error diagnostic of a `--diagnostics json` stderr. */
const firstError = (stderr) =>
  stderr
    .split("\n")
    .filter((line) => line.startsWith("{"))
    .map((line) => {
      try {
        return JSON.parse(line);
      } catch {
        return undefined;
      }
    })
    .find((event) => event?.type === "diagnostic" && event.severity === "error")?.message;

/**
 * For each width, the medians of `runs` rebuilds after an edit of `Bench.Main`:
 * request preparation and the emission stage in ms, and preparation per own module.
 */
export const scaling = (flick, widths, runs = 3) => {
  const directory = mkdtempSync(path.join(tmpdir(), "flick-build-scaling-"));
  try {
    return widths.map((width) => {
      const project = path.join(directory, String(width));
      const { file } = writeWideGraph(project, width);
      const modules = width + 1;
      const build = () => {
        const args = ["build", "--target", "js", "--timings", "--diagnostics", "json", "--color", "never"];
        const { status, stderr } = spawnSync(flick, args, { cwd: project, encoding: "utf8", maxBuffer: 1 << 28 });
        if (status !== 0) throw new Error(firstError(stderr) ?? `exited with ${status}`);
        return timingsEvent(stderr);
      };
      try {
        build();
        const events = Array.from({ length: runs }, (_, i) => {
          appendFileSync(file, `// edit ${i}\n`);
          return build();
        });
        const prepare = median(events.map((e) => phaseMillis(e, PREPARE)));
        const emit = median(events.map((e) => stageMillis(e, "Emitting backend output")));
        return { width, modules, prepare, emit, perModule: prepare / modules };
      } catch (error) {
        return { width, modules, error: error.message };
      }
    });
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
};

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const { values, positionals } = parseArgs({
    options: { widths: { type: "string", default: "10,100,1000" }, runs: { type: "string", default: "3" } },
    allowPositionals: true,
  });
  const flick = path.resolve(positionals[0] ?? "target/release/flick");
  const rows = scaling(flick, values.widths.split(",").map(Number), Number(values.runs));
  console.log("| leaves | own modules | request preparation, ms | per own module, ms | emitting, ms |");
  console.log("|---:|---:|---:|---:|---:|");
  for (const r of rows) {
    console.log(
      r.error === undefined
        ? `| ${r.width} | ${r.modules} | ${r.prepare.toFixed(1)} | ${r.perModule.toFixed(3)} | ${r.emit.toFixed(1)} |`
        : `| ${r.width} | ${r.modules} | failed: ${r.error.split("\n")[0]} | | |`,
    );
  }
  if (rows.some((r) => r.error !== undefined)) process.exitCode = 1;
}
