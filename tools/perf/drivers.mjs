// Low-level measurement drivers for tools/perf/index.mjs: corpus check/fmt,
// incremental MTL build, LSP hover/soak, VM plugin calls, process timing,
// HTTP cold start/throughput, and Go/VM binary resolution.
import { execFileSync, spawnSync } from "node:child_process";
import { appendFileSync, cpSync, readdirSync, readFileSync, rmSync } from "node:fs";
import { availableParallelism } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { startServer, startupTimes, stopServer } from "../load/server-start.mjs";
import { stageMillis, timingsEvent } from "./build-scaling.mjs";

export const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");

export const RUNS = 5;
/** The widths of the import graph whose request preparation must grow linearly. */
export const SCALING_WIDTHS = [100, 1000];
const HOVERS = 50;
/** Calls of the VM plugin in vm.plugin.call: enough that they, not the process, dominate its time. */
export const PLUGIN_CALLS = 200000;

/** The peak in MiB that tools/load and tools/lsp-bench print. */
export const peakRss = (out) => Number(/^RSS, MiB: .*\bpeak ([\d.]+)/m.exec(out)?.[1]);

const median = (xs) => [...xs].sort((a, b) => a - b)[Math.floor(xs.length / 2)];

/**
 * Checking the corpus: `flick check` of each area of tests/check/pass, then each
 * project of tests/check/projects, whose expected diagnostics are part of it.
 * With `["fmt", "--check"]` it times formatting them instead, which exits 1
 * where a file would be laid out anew.
 */
export const checkCorpus = (flick, command = ["check"]) => {
  const laid = command[0] === "fmt" ? [1] : [];
  const dirs = (dir) =>
    readdirSync(path.join(root, dir), { withFileTypes: true })
      .filter((entry) => entry.isDirectory())
      .map((entry) => entry.name)
      .sort();
  const runs = [
    ...dirs("tests/check/pass").map((d) => ({ args: ["--project", "tests/check/pass/flick.toml", ...command, `tests/check/pass/${d}`], ok: [0, ...laid] })),
    ...dirs("tests/check/projects").map((p) => ({ args: ["--project", `tests/check/projects/${p}`, ...command], ok: [0, 1, 2] })),
  ];
  const once = () => {
    const started = performance.now();
    for (const { args, ok } of runs) {
      const { status } = spawnSync(flick, ["--color", "never", ...args], { cwd: root, stdio: "ignore" });
      if (!ok.includes(status)) throw new Error(`flick ${args.join(" ")} exited with ${status}`);
    }
    return performance.now() - started;
  };
  once();
  return median(Array.from({ length: RUNS }, once));
};

/**
 * Building a copy of examples/mtl for js: the wall time of a fresh process after a
 * comment line is appended to one module, its "Emitting backend output" stage, and
 * the wall time of a fresh process that hits the build cache.
 */
export const buildMtl = (flick) => {
  const dir = path.join(root, "target/perf/build-mtl");
  rmSync(dir, { recursive: true, force: true });
  cpSync(path.join(root, "examples/mtl"), dir, {
    recursive: true,
    filter: (source) => !/[\\/](\.flick|dist|node_modules)$/.test(source),
  });
  const edited = path.join(dir, "src/App/Capabilities.fl");
  const once = () => {
    const started = performance.now();
    const args = ["build", "--target", "js", "--timings", "--diagnostics", "json", "--color", "never"];
    const { status, stderr } = spawnSync(flick, args, { cwd: dir, encoding: "utf8" });
    const wall = performance.now() - started;
    if (status !== 0) throw new Error(`flick build of examples/mtl exited with ${status}:\n${stderr}`);
    return { wall, emit: stageMillis(timingsEvent(stderr), "Emitting backend output") };
  };
  once();
  const misses = Array.from({ length: RUNS }, (_, i) => {
    appendFileSync(edited, `// perf ${i}\n`);
    return once();
  });
  const hits = Array.from({ length: RUNS }, once);
  return {
    miss: Math.round(median(misses.map((r) => r.wall))),
    emit: Math.round(median(misses.map((r) => r.emit))),
    hit: Math.round(median(hits.map((r) => r.wall))),
  };
};

/** The p95 of the hovers and of the hovers after an edit, from `lsp-bench --repeat`. */
export const hovers = (flick) => {
  const out = execFileSync(
    "node",
    ["tools/lsp-bench/index.mjs", "--repeat", String(HOVERS), flick, "examples/mtl/src/Mtl/StateT.fl", "22:5"],
    { cwd: root, encoding: "utf8" },
  );
  process.stdout.write(out);
  const p95 = (label) => Number(new RegExp(`^${label}, \\d+ samples +p50 +[\\d.]+ ms +p95 +([\\d.]+) ms`, "m").exec(out)[1]);
  return {
    hover: p95("hover"),
    afterEdit: p95("hover after edit"),
    afterDot: p95("completion after a dot"),
    afterInterfaceEdit: p95("hover after an interface edit"),
    rss: peakRss(out),
  };
};

/** How much the server's memory grew over the documents `lsp-bench/soak` opened and closed once each. */
export const soak = (flick) => {
  const out = execFileSync("node", ["tools/lsp-bench/soak.mjs", flick, "examples/mtl/src/Mtl/StateT.fl"], { cwd: root, encoding: "utf8" });
  process.stdout.write(out);
  return Number(/^RSS, MiB: growth ([\d.]+)/m.exec(out)?.[1]);
};

/** The median wall time in ms of `3 * RUNS` fresh processes of `command`, its stdout discarded, after a warm-up. */
export const processTime = (command, args = [], options = {}) => {
  const once = () => {
    const started = performance.now();
    const { status } = spawnSync(command, args, { cwd: root, stdio: "ignore", ...options });
    if (status !== 0) throw new Error(`${command} ${args.join(" ")} exited with ${status}`);
    return performance.now() - started;
  };
  once();
  return Math.round(median(Array.from({ length: RUNS * 3 }, once)) * 10) / 10;
};

/**
 * The time in µs of a call into a VM plugin from a program on the Engine:
 * `flick run` of a copy of the bytes sample of vm/tests/plugin-bytes, mixing
 * 1 KiB `PLUGIN_CALLS` times, less the same run with no call, per call.
 */
export const pluginCall = (flick) => {
  const dir = path.join(root, "target/perf/plugin-bytes");
  rmSync(dir, { recursive: true, force: true });
  cpSync(path.join(root, "vm/tests/plugin-bytes"), dir, {
    recursive: true,
    filter: (source) => !/[\\/](\.flick|dist|target)$/.test(source),
  });
  const env = { ...process.env, FLICK_STD_PATH: process.env.FLICK_STD_PATH ?? path.join(root, "packages/std") };
  const run = (calls) => processTime(
    flick,
    ["run", "--target", "vm", "--vm-tier", "engine", "--native", "off", "--", "mix", "1024", String(calls)],
    { cwd: dir, env },
  );
  const none = run(0);
  return Math.round(((run(PLUGIN_CALLS) - none) * 1000 / PLUGIN_CALLS) * 100) / 100;
};

/** Spawn to the first successful HTTP response; fresh processes, no warm-up. */
export const coldStart = async (command, { port, path: route, env = {} }, runs = RUNS) =>
  Math.round(median(await startupTimes(command, {
    url: `http://127.0.0.1:${port}${route.replace("{id}", "cold")}`, env, cwd: root, pollMs: 10,
  }, runs)));

/** Requests per second at 16 clients, the median of tools/load's runs, of the server `command` starts. */
export const throughput = async (command, { port, path: route, expect, env = {}, client = "fetch" }) => {
  const { child: server } = await startServer(command, {
    url: `http://127.0.0.1:${port}${route.replace("{id}", "warm")}`, env, cwd: root, pollMs: 10,
  });
  try {
    const workers = String(Math.max(1, Math.min(8, availableParallelism() >> 1)));
    const out = execFileSync(
      "node",
      [
        "tools/load/index.mjs",
        ...["--url", `http://127.0.0.1:${port}${route}`, "--expect", expect, "--levels", "16"],
        ...["--warmup", "5", "--run", "5", "--runs", "3", "--soak", "1", "--idle", "0", "--client", client, "--workers", workers, "--pid", String(server.pid)],
      ],
      { cwd: root, encoding: "utf8" },
    );
    process.stdout.write(out);
    return { rps: Number(/^\| median \| 16 \| (\d+) \|/m.exec(out)[1]), rss: peakRss(out) };
  } finally {
    await stopServer(server);
  }
};

// The binary's budget is that of the Go in runtime-go/go.mod, which CI sets up: a newer
// Go builds a bigger one, so a local run builds with that version, which Go fetches once.
export const resolveGoEnv = () => {
  const version = /^go (\S+)$/m.exec(readFileSync(path.join(root, "runtime-go/go.mod"), "utf8"))[1];
  const goroot = execFileSync("go", ["env", "GOROOT"], {
    env: { ...process.env, GOTOOLCHAIN: `go${version}` },
    encoding: "utf8",
  }).trim();
  return { ...process.env, PATH: `${path.join(goroot, "bin")}${path.delimiter}${process.env.PATH}` };
};
