// What sections cost, and what changed since the last compiler before them,
// on the section-heavy sources of the repository. Each source is measured in
// its section form and in its explicit form, every section written as the
// `fun` it stands for by the editor's own expansion (expand.mjs):
//
//   1. this checkout's compiler on both forms: `flick check`, `flick fmt
//      --check`, the language server and the run cases built for js (rt)
//      and go, with the lint `short-functions` off and on;
//   2. the baseline compiler, which cannot parse a section, against this
//      one on the explicit form.
//
// Every compiler has its own caches, Flick's and Wasmtime's, prewarmed by a
// first run, so other builds on the machine cannot evict what it cached.
// Process rows alternate all their commands in one tools/bench/rusage group
// and keep the least user+sys CPU time; language-server rows keep the least
// p50 and p95 of alternated tools/lsp-bench processes. Writes a JSON report
// and prints its tables.
//
//   node tools/perf/sections/run.mjs <flick> --base <baseline checkout> [--base-revision REV]
//     [--rounds 15] [--lsp-rounds 5] [--lsp-repeat 20] [--out FILE]
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { cpSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { arch, cpus, loadavg, release, totalmem, type } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

import { buildRusage, measureGroup } from "../../bench/index.mjs";
import { expandFiles } from "./expand.mjs";
import { lspRows, runtimeRows } from "./phases.mjs";
import { tables } from "./report.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../../..");

/** The section-heavy sources measured, from the repository root. */
export const SOURCES = [
  "tests/run/codegen/sections.fl",
  "tests/run/codegen/section_owners.fl",
  "tests/check/pass/types/sections.fl",
  "tests/check/pass/types/section_effects.fl",
  "tests/language/test/Language/Lists.fl",
  "tests/language/test/Language/Schemas.fl",
];

/** The file name of `source` in the generated projects. */
export const nameOf = (source) => source.replace(/^tests\//, "").replaceAll("/", "-");

/**
 * A manifest that checks the files named on the command line, against `std`
 * when given (the baseline's std is no dependency), with `short-functions`
 * at `policy`, or at its default without one.
 */
export const manifest = (std, policy) =>
  [
    "schema-version = 1",
    "",
    "[project]",
    'kind = "lib"',
    'source-dir = ".empty"',
    'test-dir = ".empty"',
    'proof-dir = ".empty"',
    "",
    ...(policy ? ["[lint]", `short-functions = "${policy}"`, ""] : []),
    "[tools]",
    '"flick/go" = ["go"]',
    "",
    ...(std ? ["[dependencies]", `std = { path = ${JSON.stringify(std)} }`, ""] : []),
  ].join("\n");

/** `compiler`'s command for `args`, its environment set by `env` so one rusage group can alternate compilers. */
export const command = (compiler, args) => [
  "env",
  ...Object.entries(compiler.env).map(([k, v]) => `${k}=${v}`),
  compiler.binary,
  "--color",
  "never",
  ...args,
];

/** `args` of a configuration for its project, if it has one. */
export const withProject = (config, args) => (config.project ? ["--project", config.project, ...args] : args);

const sha256 = (file) => createHash("sha256").update(readFileSync(file)).digest("hex");
const git = (...args) => execFileSync("git", args, { cwd: root, encoding: "utf8" }).trim();
const version = (cmd, args) => {
  const r = spawnSync(cmd, args, { cwd: root, encoding: "utf8" });
  return r.status === 0 ? r.stdout.trim() : null;
};
const load = () => loadavg().map((l) => Math.round(l * 100) / 100);

/** The least CPU, least wall and median wall ms of each command of `cmds`, alternated over `runs` runs. */
const group = (rusage, runs, cmds) =>
  measureGroup(rusage, { runs, cmds }).map((s) => ({ cpuMinMs: s.cpuMinMs, wallMinMs: s.wallMinMs, wallMedianMs: s.wallMedianMs }));

const main = async () => {
  const { values: o, positionals } = parseArgs({
    allowPositionals: true,
    options: {
      base: { type: "string" },
      "base-revision": { type: "string" },
      rounds: { type: "string", default: "15" },
      "lsp-rounds": { type: "string", default: "5" },
      "lsp-repeat": { type: "string", default: "20" },
      out: { type: "string", default: "tools/perf/sections/results/sections.json" },
    },
  });
  if (positionals.length !== 1 || !o.base) {
    console.error("usage: run.mjs <flick> --base <baseline checkout> [--base-revision REV] [--rounds N] [--lsp-rounds N] [--lsp-repeat N] [--out FILE]");
    process.exit(2);
  }
  const rounds = Number(o.rounds);
  const work = path.join(root, "target/perf/sections/run");
  rmSync(work, { recursive: true, force: true });
  mkdirSync(work, { recursive: true });
  const rusage = buildRusage(path.join(work, "bin"));

  // the caches of a compiler, the compiled backend components among them
  // (the justfile exports one shared FLICK_WASMTIME_CACHE_DIR)
  const caches = (dir) => ({ XDG_CACHE_HOME: dir, FLICK_WASMTIME_CACHE_DIR: path.join(dir, "wasmtime") });
  const compiler = (name, binary, checkout) => ({
    name,
    binary: path.resolve(binary),
    checkout,
    env: {
      FLICK_STD_PATH: path.join(checkout, "packages/std"),
      FLICK_BACKENDS_PATH: path.join(checkout, "backends"),
      ...caches(path.join(work, "cache", name)),
    },
  });
  const baseCheckout = path.resolve(o.base);
  const main = compiler("main", positionals[0], root);
  const base = compiler("base", path.join(baseCheckout, "target/release/flick"), baseCheckout);
  const envOf = (c) => ({ ...process.env, ...c.env });
  const run = (c, args, ok = [0]) => {
    const r = spawnSync(c.binary, ["--color", "never", ...args], { cwd: root, env: envOf(c), encoding: "utf8" });
    if (!ok.includes(r.status)) throw new Error(`${c.name}: flick ${args.join(" ")} exited with ${r.status}\n${r.stderr}`);
    return r;
  };

  // the corpus: each source in section form and in explicit form, the
  // latter written out by this checkout's editor action
  const dir = (form) => path.join(work, form);
  const files = (form) => SOURCES.map((s) => path.join(dir(form), nameOf(s)));
  for (const form of ["section", "explicit"]) {
    mkdirSync(path.join(dir(form), ".empty"), { recursive: true });
    for (const s of SOURCES) cpSync(path.join(root, s), path.join(dir(form), nameOf(s)));
  }
  const counts = await expandFiles(main.binary, files("explicit"), envOf(main));
  writeFileSync(path.join(dir("section"), "flick.toml"), manifest(main.env.FLICK_STD_PATH, null));
  writeFileSync(path.join(dir("explicit"), "flick.toml"), manifest(main.env.FLICK_STD_PATH, "off"));
  // each compiler lays out the copies it measures, so `fmt --check` passes
  const laid = (c, config, form) => {
    const before = files(form).map(sha256);
    run(c, withProject(config, ["fmt", ...files(form)]));
    return files(form).map((f, i) => sha256(f) !== before[i]);
  };
  // a configuration: a compiler, the copy it reads and that copy's project;
  // a project loads its backend components, which a file on its own does not
  const project = (form) => path.join(dir(form), "flick.toml");
  const configs = {
    section: { compiler: main, form: "section", project: project("section"), label: "main, section form" },
    sectionOff: { compiler: main, form: "section-off", project: project("section-off"), label: "main, section form, lint off" },
    explicit: { compiler: main, form: "explicit", project: project("explicit"), label: "main, explicit form" },
    explicitWarn: { compiler: main, form: "explicit-warn", project: project("explicit-warn"), label: "main, explicit form, lint warn" },
    base: { compiler: base, form: "base", label: "baseline, explicit form, no project" },
    baseProject: { compiler: base, form: "base-project", project: project("base-project"), label: "baseline, explicit form" },
  };
  const relaid = { section: laid(main, configs.section, "section"), explicit: laid(main, configs.explicit, "explicit") };
  const copy = (from, form, text) => {
    cpSync(dir(from), dir(form), { recursive: true });
    if (text) writeFileSync(project(form), text);
    else rmSync(project(form));
  };
  copy("section", "section-off", manifest(main.env.FLICK_STD_PATH, "off"));
  copy("explicit", "explicit-warn", manifest(main.env.FLICK_STD_PATH, "warn"));
  copy("explicit", "base", null);
  relaid.base = laid(base, configs.base, "base");
  copy("base", "base-project", manifest(null, null));
  const file = (config, source) => path.join(dir(config.form), nameOf(source));
  const corpus = SOURCES.map((source, i) => ({
    source,
    sections: counts[i],
    sha256: Object.fromEntries(["section", "explicit", "base"].map((f) => [f, sha256(path.join(dir(f), nameOf(source)))])),
    relaid: { section: relaid.section[i], explicit: relaid.explicit[i], base: relaid.base[i] },
  }));

  const phases = [];
  const phase = (name, work) => {
    const before = load();
    const started = Date.now();
    const rows = work();
    phases.push({ phase: name, loadBefore: before, loadAfter: load(), seconds: Math.round((Date.now() - started) / 100) / 10 });
    console.log(`${name}: ${phases.at(-1).seconds} s, load ${before.join(" ")} -> ${phases.at(-1).loadAfter.join(" ")}`);
    return rows;
  };
  // one rusage group per source: every configuration of `cfgs` alternated
  const rowsOf = (cfgs, argsOf) => SOURCES.flatMap((source) => {
    const stats = group(rusage, rounds, cfgs.map((c) => command(c.compiler, withProject(c, argsOf(c, source)))));
    return cfgs.map((c, i) => ({ source, config: c.label, ...stats[i] }));
  });

  const checkConfigs = [configs.section, configs.sectionOff, configs.explicit, configs.explicitWarn, configs.baseProject, configs.base];
  const check = phase("check, warm", () => rowsOf(checkConfigs, (c, s) => ["check", file(c, s)]));

  const layoutOnly = { ...configs.explicit, label: "main, explicit form, layout only", layoutOnly: true };
  const sectionLayout = { ...configs.section, label: "main, section form, layout only", layoutOnly: true };
  const fmtConfigs = [configs.section, sectionLayout, configs.explicit, layoutOnly, configs.base];
  const fmt = phase("fmt --check, warm", () =>
    rowsOf(fmtConfigs, (c, s) => ["fmt", "--check", ...(c.layoutOnly ? ["--layout-only"] : []), file(c, s)]));

  // cold: an empty cache for every run of every command; `sh` removes the
  // cache the last run of the command left, which its CPU time includes
  const cold = (c, cache) => ({ ...c, compiler: { ...c.compiler, env: { ...c.compiler.env, ...caches(cache) } } });
  const coldSource = SOURCES[0];
  const standalone = { compiler: main, form: "section", label: "main, section form, no project" };
  const coldConfigs = [configs.section, standalone, configs.explicit, configs.baseProject, configs.base].map((c, i) => cold(c, path.join(work, "cache", `cold-${i}`)));
  const coldRows = phase("check, cold", () => {
    const cmds = coldConfigs.map((c) => [
      "sh", "-c", 'rm -rf "$0" && exec "$@"', c.compiler.env.XDG_CACHE_HOME,
      ...command(c.compiler, withProject(c, ["check", file(c, coldSource)])),
    ]);
    const stats = group(rusage, rounds, cmds);
    return coldConfigs.map((c, i) => {
      rmSync(c.compiler.env.XDG_CACHE_HOME, { recursive: true, force: true });
      // where the time of one more cold run goes
      const out = run(c.compiler, withProject(c, ["check", "--timings", file(c, coldSource)])).stderr;
      const stages = Object.fromEntries([...out.matchAll(/^ +([\d.]+) ms {2}(.+)$/gm)].map((m) => [m[2].trim(), Number(m[1])]));
      return { source: coldSource, config: c.label, ...stats[i], stages };
    });
  });

  const lsp = phase("language server", () =>
    lspRows({ root, sources: SOURCES, configs: [configs.section, configs.explicit, configs.baseProject, configs.base], file, envOf, rounds: Number(o["lsp-rounds"]), repeat: Number(o["lsp-repeat"]) }));
  const runtime = phase("runtime", () =>
    runtimeRows({ root, work, rusage, rounds, sources: SOURCES.filter((s) => s.startsWith("tests/run/")), configs: [configs.section, configs.explicit, configs.base], file, run, group, withProject }));

  const binaryOf = (c) => ({ binary: path.relative(root, c.binary), sha256: sha256(c.binary), stdPath: path.relative(root, c.env.FLICK_STD_PATH), cache: path.relative(root, c.env.XDG_CACHE_HOME) });
  const report = {
    date: new Date().toISOString(),
    command: ["node", ...process.argv.slice(1).map((a) => (path.isAbsolute(a) ? path.relative(root, a) : a))].join(" "),
    revision: git("rev-parse", "HEAD"),
    dirty: git("status", "--porcelain", "--untracked-files=no") !== "",
    baseRevision: o["base-revision"] ?? null,
    compilers: { main: binaryOf(main), base: binaryOf(base) },
    host: {
      cpu: cpus()[0]?.model,
      logicalCpus: cpus().length,
      memoryGiB: Math.round((totalmem() / 2 ** 30) * 10) / 10,
      os: `${type()} ${release()} ${arch()}`,
    },
    toolchains: { rustc: version("rustc", ["-V"]), node: process.version, go: version("go", ["version"]), git: version("git", ["--version"]) },
    protocol: { rounds, lspRounds: Number(o["lsp-rounds"]), lspRepeat: Number(o["lsp-repeat"]), process: "least user+sys CPU of alternated runs after one warm-up each (tools/bench/rusage)" },
    phases,
    corpus,
    check,
    fmt,
    cold: coldRows,
    lsp,
    runtime,
  };
  const out = path.resolve(root, o.out);
  mkdirSync(path.dirname(out), { recursive: true });
  writeFileSync(out, `${JSON.stringify(report, null, 2)}\n`);
  console.log(`\n${tables(report)}`);
  console.log(`\nwrote ${path.relative(root, out)}`);
};

if (process.argv[1] === fileURLToPath(import.meta.url)) await main();
