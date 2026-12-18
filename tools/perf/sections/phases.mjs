// The language-server and runtime rows of run.mjs.
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import path from "node:path";

/** Typed at the end of a file before the completion: a section being written, or the `fun` it stands for. */
export const PROBES = {
  section: "\nlet bench_probe = List.map (_.",
  explicit: "\nlet bench_probe = List.map (fun x -> x.",
};

/** The latencies tools/lsp-bench prints. */
export const parseLsp = (out) => {
  const p = (label) => {
    const m = new RegExp(`^${label}, \\d+ samples +p50 +([\\d.]+) ms +p95 +([\\d.]+) ms`, "m").exec(out);
    return m ? { p50: Number(m[1]), p95: Number(m[2]) } : null;
  };
  return {
    firstOpenMs: Number(/^first open +(\d+) ms/m.exec(out)?.[1]),
    hover: p("hover"),
    hoverAfterEdit: p("hover after edit"),
    completion: p("completion after a dot"),
    interfaceEdit: p("hover after an interface edit"),
    rssPeakMiB: Number(/^RSS, MiB: .*\bpeak ([\d.]+)/m.exec(out)?.[1]),
  };
};

const LATENCIES = ["hover", "hoverAfterEdit", "completion", "interfaceEdit"];

/** The least first open, p50 and p95 of each latency, and the highest peak RSS, of the samples of one configuration. */
export const leastOf = (samples) => ({
  firstOpenMs: Math.min(...samples.map((s) => s.firstOpenMs)),
  ...Object.fromEntries(
    LATENCIES.map((k) => {
      const kept = samples.map((s) => s[k]).filter(Boolean);
      return [k, kept.length ? { p50: Math.min(...kept.map((l) => l.p50)), p95: Math.min(...kept.map((l) => l.p95)) } : null];
    }),
  ),
  rssPeakMiB: Math.max(...samples.map((s) => s.rssPeakMiB)),
});

/**
 * tools/lsp-bench with `--repeat repeat` on each source in each configuration,
 * hovering the first declaration, `rounds` times with the order of the
 * configurations rotated each round.
 */
export const lspRows = ({ root, sources, configs, file, envOf, rounds, repeat }) => {
  const samples = new Map();
  for (let r = 0; r < rounds; r++) {
    for (const source of sources) {
      for (let k = 0; k < configs.length; k++) {
        const c = configs[(r + k) % configs.length];
        const f = file(c, source);
        const line = readFileSync(f, "utf8").split("\n").findIndex((l) => /^let \w/.test(l));
        const probe = c.form === "section" ? PROBES.section : PROBES.explicit;
        const args = ["tools/lsp-bench/index.mjs", "--repeat", String(repeat), "--probe", probe, c.compiler.binary, f, `${line}:4`];
        const out = execFileSync("node", args, { cwd: root, env: envOf(c.compiler), encoding: "utf8" });
        const key = `${source}\0${c.label}`;
        samples.set(key, [...(samples.get(key) ?? []), parseLsp(out)]);
      }
    }
  }
  return sources.flatMap((source) =>
    configs.map((c) => ({ source, config: c.label, ...leastOf(samples.get(`${source}\0${c.label}`)) })));
};

// a project allows go in its `[tools]`; a file on its own is granted it
const TARGETS = [
  { target: "js (rt)", args: () => ["--target", "js", "--runtime", "rt"], exec: (out) => ["node", path.join(out, "flick-main.js")], user: "App/Main.js" },
  { target: "go", args: (c) => ["--target", "go", ...(c.project ? [] : ["--allow-tool", "go"])], exec: (out) => [path.join(out, "flick-main")], user: null },
];

const bytes = (p) => {
  const s = statSync(p);
  return s.isDirectory() ? readdirSync(p).reduce((n, e) => n + bytes(path.join(p, e)), 0) : s.size;
};

/**
 * Each run case built in release for each target in each configuration,
 * its stdout checked against the case's `.stdout`, then run alternated:
 * the least CPU time, the output's size and, on js, its user module's.
 */
export const runtimeRows = ({ root, work, rusage, rounds, sources, configs, file, run, group, withProject }) =>
  sources.flatMap((source) => {
    const expected = readFileSync(path.join(root, source.replace(/\.fl$/, ".stdout")), "utf8");
    return TARGETS.flatMap((t) => {
      const built = configs.map((c) => {
        const out = path.join(work, "out", path.basename(source, ".fl"), t.target.split(" ")[0], c.form);
        run(c.compiler, withProject(c, ["build", file(c, source), ...t.args(c), "--profile", "release", "--out-dir", out, "--quiet"]));
        const [cmd, ...args] = t.exec(out);
        const got = spawnSync(cmd, args, { cwd: root, encoding: "utf8" }).stdout;
        if (got !== expected) throw new Error(`${source} on ${t.target}, ${c.label}: stdout differs from its .stdout:\n${got}`);
        const user = t.user && path.join(out, t.user);
        return {
          cmd: t.exec(out),
          outputBytes: t.target === "go" ? statSync(path.join(out, "flick-main")).size : bytes(out),
          ...(user && existsSync(user) ? { userBytes: statSync(user).size, userSha256: createHash("sha256").update(readFileSync(user)).digest("hex") } : {}),
        };
      });
      const stats = group(rusage, rounds, built.map((b) => b.cmd));
      return configs.map((c, i) => ({ source, target: t.target, config: c.label, ...stats[i], ...built[i], cmd: undefined }));
    });
  });
