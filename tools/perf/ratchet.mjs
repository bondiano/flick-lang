// Budgets go down: compares the budgets of the checkout, those of `justfile`
// (`wasm`), tools/perf/budgets.json, tools/bench/budgets.json and
// tools/bundle-size/programs.mjs, with those of a base ref and prints each
// change. Tightening a budget needs nothing. Loosening one, that is raising
// it (lowering it for a throughput), widening its tolerance or setting it
// back to null, needs a `reason` beside it that the base did not have;
// without one the ratchet fails. A budget added or removed is only printed,
// except a runner's own budget, which is held to the budget of its metric
// the base had.
//
//   node tools/perf/ratchet.mjs <base ref>
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { CHUNKS, PROGRAMS } from "../bundle-size/programs.mjs";
import { METRICS } from "./index.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const PERF = "tools/perf/budgets.json";
const BENCH = "tools/bench/budgets.json";
const BUNDLE = "tools/bundle-size/programs.mjs";

const size = (p) => ({ better: "lower", unit: "KB gzip", budget: p.budget, tolerance: 0, reason: p.reason });

/** The Go / native and JS (rt / native) CPU-time ratio budgets in `tools/bench/budgets.json`. */
const parseBenchTarget = (val) => {
  if (typeof val === "number" || val === null) return { budget: val };
  if (val && typeof val === "object" && ("budget" in val)) {
    return { budget: val.budget, ...(val.reason ? { reason: val.reason } : {}) };
  }
  return undefined;
};

export const benchBudgets = (bench = {}) =>
  Object.fromEntries(
    Object.entries(bench).flatMap(([name, entry]) => {
      if (typeof entry === "number" || entry === null) {
        return [[`bench.${name}`, { better: "lower", unit: "x", tolerance: 0, budget: entry }]];
      }
      if (!entry || typeof entry !== "object") return [];
      if ("go" in entry || "js" in entry) {
        const out = [];
        const go = parseBenchTarget(entry.go);
        if (go) {
          out.push([
            `bench.${name}`,
            {
              better: "lower",
              unit: "x",
              tolerance: 0,
              budget: go.budget,
              ...(go.reason ?? entry.goReason ? { reason: go.reason ?? entry.goReason } : {}),
            },
          ]);
        }
        const js = parseBenchTarget(entry.js);
        if (js) {
          out.push([
            `bench.js.${name}`,
            {
              better: "lower",
              unit: "x",
              tolerance: 0,
              budget: js.budget,
              ...(js.reason ?? entry.jsReason ? { reason: js.reason ?? entry.jsReason } : {}),
            },
          ]);
        }
        return out;
      }
      return [
        [
          `bench.${name}`,
          {
            better: "lower",
            unit: "x",
            tolerance: 0,
            budget: entry.budget,
            ...(entry.reason ? { reason: entry.reason } : {}),
          },
        ],
      ];
    }),
  );

const WASM_GATES = [
  {
    name: "wasm.compiler.raw",
    label: "compiler WASM",
    pattern: /test \$\(wc -c < "?\$wasm"?\) -le (\d+)(?:[ \t]*# reason: ([^\n]+))?/,
  },
  {
    name: "wasm.compiler.gzip",
    label: "compiler gzipped WASM",
    pattern: /test \$\(gzip -6c "?\$wasm"? \| wc -c\) -le (\d+)(?:[ \t]*# reason: ([^\n]+))?/,
  },
  {
    name: "wasm.vm.raw",
    label: "VM raw WASM",
    pattern: /test \$\(wc -c < "?\$vm_wasm"?\) -le (\d+)(?:[ \t]*# reason: ([^\n]+))?/,
  },
  {
    name: "wasm.vm.gzip",
    label: "VM gzipped WASM",
    pattern: /test (?:"\$vm_gz"|\$\(gzip -6c "?\$vm_wasm"? \| wc -c\)) -le (\d+)(?:[ \t]*# reason: ([^\n]+))?/,
  },
];

/** The compiler raw WASM byte budget in `justfile`, and an optional `# reason:` beside it. */
export const wasmBudget = (text) => {
  const match = WASM_GATES[0].pattern.exec(text);
  if (!match) throw new Error("missing compiler WASM budget in justfile");
  return { budget: Number(match[1]), reason: match[2]?.trim() };
};

/**
 * Raw and gzipped byte budgets for `flick_wasm.wasm` and `flick_vm_wasm.wasm` in `justfile`.
 * When `strict` is true (default, used for HEAD), every gate must be present; when `strict`
 * is false (used for historical base refs), `wasm.compiler.raw` is required and newer gates
 * are included when present.
 */
export const wasmBudgets = (text, { strict = true } = {}) => {
  const entries = [];
  for (const gate of WASM_GATES) {
    const match = gate.pattern.exec(text);
    if (!match) {
      if (strict || gate.name === "wasm.compiler.raw") {
        throw new Error(`missing ${gate.label} budget in justfile`);
      }
      continue;
    }
    const reason = match[2]?.trim();
    entries.push([
      gate.name,
      {
        better: "lower",
        unit: "bytes",
        budget: Number(match[1]),
        tolerance: 0,
        ...(reason ? { reason } : {}),
      },
    ]);
  }
  return Object.fromEntries(entries);
};

const budgets = (perf, programs, chunks = [], wasm = {}, bench = {}) => ({
  ...wasm,
  ...Object.fromEntries(
    Object.entries(perf).flatMap(([metric, { runners = {}, ...b }]) => {
      const entry = { better: "lower", unit: "", tolerance: 0, ...METRICS[metric], ...b };
      const own = Object.entries(runners).map(([cpu, r]) => [`${metric} on ${cpu}`, { ...entry, reason: undefined, ...r }]);
      return [[metric, entry], ...own];
    }),
  ),
  ...benchBudgets(bench),
  ...Object.fromEntries(programs.map((p) => [`bundle.${p.name}`, size(p)])),
  ...Object.fromEntries(chunks.map((c) => [`chunk.${c.name}`, size(c)])),
});

/** The worst measurement a budget lets pass, or null when it lets anything pass. */
const limit = ({ better, budget, tolerance }) => (budget === null ? null : budget * (better === "lower" ? 1 + tolerance : 1 - tolerance));

const show = ({ budget, unit, tolerance }) => `${budget === null ? "null" : `${budget} ${unit}`}${tolerance ? ` ±${tolerance * 100}%` : ""}`;

/** Each change from the budgets `base` to `head`: a line and, for a looser budget without a new reason, an error. */
export const compare = (base, head) =>
  [...new Set([...Object.keys(base), ...Object.keys(head)])].sort().flatMap((name) => {
    // a runner's first own budget is held to its metric's
    const [was, now] = [base[name] ?? base[name.split(" on ")[0]], head[name]];
    if (now === undefined) return [{ line: `${name}: removed` }];
    if (was === undefined) return [{ line: `${name}: new, ${show(now)}` }];
    if (was.budget === now.budget && was.tolerance === now.tolerance) return [];
    const [from, to] = [limit(was), limit(now)];
    const line = `${name}: ${show(was)} -> ${show(now)}`;
    const looser = from !== null && (to === null || (now.better === "lower" ? to > from : to < from));
    if (!looser) return [{ line: to === from ? line : `${line}, tighter` }];
    const trimmed = (b) => (typeof b.reason === "string" ? b.reason.trim() : "");
    const reason = trimmed(now);
    if (reason !== "" && reason !== trimmed(was)) return [{ line: `${line}, looser: ${reason}` }];
    return [{ line: `${line}, looser`, error: `${name} has a looser budget without a new \`reason\` beside it` }];
  });

const git = (...args) => execFileSync("git", args, { cwd: root, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });

/** The text of `file` at `ref`, or null when the ref has no such file. */
const at = (ref, file) => {
  try {
    return git("show", `${ref}:${file}`);
  } catch {
    return null;
  }
};

const main = async () => {
  const ref = process.argv[2];
  if (!ref) {
    console.error("usage: ratchet.mjs <base ref>");
    process.exit(2);
  }
  // an unknown ref fails here rather than reading as a base without budgets
  try {
    git("rev-parse", "--verify", "--quiet", `${ref}^{commit}`);
  } catch {
    console.error(`error: ${ref} is not a commit; fetch it first`);
    process.exit(2);
  }
  const perf = at(ref, PERF);
  const bench = at(ref, BENCH);
  const programs = at(ref, BUNDLE);
  // the module only defines the programs and the chunks
  const bundle = programs === null ? {} : await import(`data:text/javascript;base64,${Buffer.from(programs).toString("base64")}`);
  const baseJustfile = at(ref, "justfile");
  const base = budgets(
    perf === null ? {} : JSON.parse(perf),
    bundle.PROGRAMS ?? [],
    bundle.CHUNKS,
    baseJustfile === null ? {} : wasmBudgets(baseJustfile, { strict: false }),
    bench === null ? {} : JSON.parse(bench),
  );
  const head = budgets(
    JSON.parse(readFileSync(path.join(root, PERF), "utf8")),
    PROGRAMS,
    CHUNKS,
    wasmBudgets(readFileSync(path.join(root, "justfile"), "utf8"), { strict: true }),
    JSON.parse(readFileSync(path.join(root, BENCH), "utf8")),
  );
  const changes = compare(base, head);
  if (changes.length === 0) console.log(`no budget changed since ${ref}`);
  for (const { line } of changes) console.log(line);
  for (const { error } of changes) if (error) console.error(`error: ${error}`);
  if (changes.some((c) => c.error)) process.exitCode = 1;
};

if (process.argv[1] === fileURLToPath(import.meta.url)) await main();
