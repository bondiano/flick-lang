// Markdown tables of a run.mjs report.
//
//   node tools/perf/sections/report.mjs [report.json]
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

const short = (source) => source.split("/").slice(-2).join("/");
const ms = (n) => (n === undefined || n === null || Number.isNaN(n) ? "—" : n.toFixed(1));

/** A table of `rows` with a line per source and a column per configuration, each cell `cell(row)`, and a sum line when `sum`. */
export const pivot = (rows, cell, sum) => {
  const configs = [...new Set(rows.map((r) => r.config))];
  const sources = [...new Set(rows.map((r) => r.source))];
  const at = (s, c) => rows.find((r) => r.source === s && r.config === c);
  const lines = [`| Source | ${configs.join(" | ")} |`, `| --- |${" ---: |".repeat(configs.length)}`];
  for (const s of sources) lines.push(`| ${short(s)} | ${configs.map((c) => cell(at(s, c))).join(" | ")} |`);
  if (sum) lines.push(`| **Sum** | ${configs.map((c) => `**${ms(sources.reduce((n, s) => n + sum(at(s, c)), 0))}**`).join(" | ")} |`);
  return lines.join("\n");
};

const latency = (k) => (r) => (r[k] ? `${ms(r[k].p50)} / ${ms(r[k].p95)}` : "—");

/** Every table of `report`. */
export const tables = (report) => {
  const out = [];
  out.push("Corpus: sections written as functions, and whether a compiler's `fmt` laid the copy out anew (section / explicit / baseline)");
  out.push(["| Source | Sections | Laid out anew |", "| --- | ---: | --- |",
    ...report.corpus.map((c) => `| ${short(c.source)} | ${c.sections} | ${["section", "explicit", "base"].map((f) => (c.relaid[f] ? "yes" : "no")).join(" / ")} |`)].join("\n"));
  out.push("`flick check`, warm cache: least CPU ms");
  out.push(pivot(report.check, (r) => ms(r.cpuMinMs), (r) => r.cpuMinMs));
  out.push("`flick fmt --check`, warm cache: least CPU ms");
  out.push(pivot(report.fmt, (r) => ms(r.cpuMinMs), (r) => r.cpuMinMs));
  out.push(`\`flick check\` of ${short(report.cold[0].source)}, empty cache each run: least CPU ms, least and median wall ms, and the stages of one more cold run`);
  out.push(["| Configuration | CPU | Wall min | Wall median | Preparing compiler | Built-in modules checked | Checking Flick modules |", "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ...report.cold.map((r) => `| ${r.config} | ${ms(r.cpuMinMs)} | ${ms(r.wallMinMs)} | ${ms(r.wallMedianMs)} | ${ms(r.stages["Preparing compiler"])} | ${ms(r.stages["built-in modules checked"])} | ${ms(r.stages["Checking Flick modules"])} |`)].join("\n"));
  for (const [k, title] of [["hover", "hover"], ["hoverAfterEdit", "hover after an edit"], ["completion", "completion after a dot typed in a section or its `fun`"], ["interfaceEdit", "hover after an interface edit"]]) {
    out.push(`Language server, ${title}: least p50 / p95 ms`);
    out.push(pivot(report.lsp, latency(k)));
  }
  out.push("Language server: least first open ms, highest peak RSS MiB");
  out.push(pivot(report.lsp, (r) => `${ms(r.firstOpenMs)} ms, ${ms(r.rssPeakMiB)} MiB`));
  out.push("Run cases built in release: least CPU ms, output bytes (js: user module bytes)");
  const targets = [...new Set(report.runtime.map((r) => r.target))];
  for (const t of targets) {
    out.push(`Target ${t}`);
    out.push(pivot(report.runtime.filter((r) => r.target === t), (r) => `${ms(r.cpuMinMs)} (${r.outputBytes}${r.userBytes ? `; ${r.userBytes}` : ""})`));
  }
  return out.join("\n\n");
};

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  console.log(tables(JSON.parse(readFileSync(process.argv[2] ?? "tools/perf/sections/results/sections.json", "utf8"))));
}
