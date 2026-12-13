// Human-readable Markdown summary and before/after comparison formatter for
// quantified constraint benchmark JSON reports (#1982).
//
// Usage:
//   node tools/perf/quantified/report.mjs <samples.json>
//   node tools/perf/quantified/report.mjs --compare <baseline.json> <candidate.json>
import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

import { VARIANTS, VARIANT_LABELS } from "./generate.mjs";

const fmtMs = (val) => (typeof val === "number" && Number.isFinite(val) ? val.toFixed(2) : "—");
const oneLine = (text) => String(text ?? "").replace(/\s+/g, " ").trim();
const fmtInt = (val) => (typeof val === "number" && Number.isFinite(val) ? String(Math.round(val)) : "—");
const fmtBytes = (val) => (typeof val === "number" && Number.isFinite(val) ? val.toLocaleString("en-US") : "—");
const fmtRatio = (a, b) => {
  if (typeof a !== "number" || typeof b !== "number" || !Number.isFinite(a) || !Number.isFinite(b) || a === 0) {
    return "—";
  }
  return `${(b / a).toFixed(2)}×`;
};

/** Formats a single benchmark JSON report as a Markdown summary. */
export function formatMarkdownReport(report) {
  const m = report.meta;
  const p = m.policy;
  const lines = [
    `# Quantified constraint benchmark report (\`${report.config}\`)`,
    "",
    "## Environment and protocol",
    "",
    `- **Revision**: \`${m.revision}\`${m.git_dirty ? " (dirty working tree)" : ""}`,
    `- **Date**: ${m.date}`,
    `- **Hardware / OS**: ${m.cpu} (${m.logical_cpus} logical CPUs, ${m.total_ram_gib} GiB RAM) · ${m.os}`,
    `- **Toolchains**: ${m.rustc} · Node ${m.node} · ${m.go} · \`GOGC=${m.gogc}\``,
    `- **Binaries**: \`${m.flick_binary}\` (sha256 \`${m.flick_sha256?.slice(0, 12) ?? "unknown"}\`) · \`${m.vm_binary}\` (sha256 \`${m.vm_sha256?.slice(0, 12) ?? "unknown"}\`)`,
    `- **Host load average**: \`${m.load_before}\` before, \`${m.load_after}\` after`,
    `- **Workload & oracle**: subtotal \`${p.oracle_subtotal}\`, dynamic bias witness \`${p.oracle_dyn_bias}\`, base loop iterations \`${p.base_iterations}\`, compile runs \`${p.compile_runs}\`, alternated runtime runs \`${p.runtime_runs}\`, warmups \`${p.warmup}\``,
    `- **Peak RSS**: ${p.peak_rss_method}`,
    "",
    "### Metric classification",
    "",
    "- **Direct timing / direct size / direct counter**: measured wall/CPU time, exact emitted bytes, compiler `--timings` solver counters, `flick-vm --stats-json`, and Wasm `flick_heap_*` counters.",
    "- **Structural proxy**: static counts over `program.ir.json`, emitted JS, inspected Go source, or Wasm binary sections (never presented as dynamic runtime call counts).",
    "- **Unavailable / unsupported**: target instrumentation not emitted by the binary or backend diagnostics rejecting a variant (never marked passing).",
    "",
  ];

  // 1. Compile-time cold / warm / module edits
  lines.push("## Compile-time phases: cold, warm, and module edits", "");
  lines.push(
    "| Variant | Phase | Wall median (ms) | IQR (ms) | Parse (ms) | Check (ms) | Entail (ms) | Peak RSS (MiB) | Solver steps | Cache hit / miss / quant-bypass |",
  );
  lines.push("| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |");
  for (const v of VARIANTS) {
    const entry = report.compile_phases?.[v];
    if (!entry) continue;
    const rows = [
      ["cold", entry.cold],
      ["warm", entry.warm],
      ["edit consumer", entry.edit_consumer],
      ["edit upstream", entry.edit_upstream],
    ];
    for (const [phaseName, data] of rows) {
      if (!data) continue;
      const sc = data.solver_counters;
      const cacheStr = sc
        ? `${sc.cache_hits} / ${sc.cache_misses} / ${sc.cache_bypassed_quant}`
        : "—";
      lines.push(
        `| ${v} (${entry.label}) | ${phaseName} | ${fmtMs(data.wall_ms?.median)} | ${fmtMs(data.wall_ms?.iqr)} | ${fmtMs(data.parse_ms?.median)} | ${fmtMs(data.check_ms?.median)} | ${fmtMs(data.entail_ms?.median)} | ${fmtMs(data.peak_rss_mib?.median)} | ${sc ? fmtInt(sc.steps) : "—"} | ${cacheStr} |`,
      );
    }
  }
  lines.push("");

  // 2. Depth scaling
  lines.push("## Compile-time & IR depth scaling (warm stdlib)", "");
  lines.push(
    "| Depth | Variant | Status | Check (ms) | Entail (ms) | Steps | Closures (quant) | Cache bypass (quant) | Max depth | IR `Dict::Lambda` / `Dict::Apply` / `max_dict_depth` (proxy) |",
  );
  lines.push("| ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |");
  for (const row of report.depth_scaling ?? []) {
    const sc = row.solver_counters;
    const ir = row.ir_proxies;
    const irStr = ir ? `${ir.dict_lambda} / ${ir.dict_apply} / ${ir.max_dict_depth}` : "—";
    const statusStr = row.status === "ok" ? "ok" : `${row.status} (${row.error_codes.join(",")})`;
    lines.push(
      `| ${row.depth} | ${row.variant} (${row.label}) | ${statusStr} | ${fmtMs(row.check_ms?.median)} | ${fmtMs(row.entail_ms?.median)} | ${fmtInt(sc?.steps)} | ${sc ? `${sc.closure_calls} (${sc.quant_closures})` : "—"} | ${fmtInt(sc?.cache_bypassed_quant)} | ${fmtInt(sc?.max_depth)} | ${irStr} |`,
    );
  }
  lines.push("");

  // 3. Repeated evidence uses & imported classes
  lines.push("## Repeated evidence uses & imported vs single-module classes", "");
  lines.push(
    "| Imported classes | Repeats | Variant | Check (ms) | Entail (ms) | Steps | Closures (quant) | Quant applies | Cache hit / miss / quant-bypass |",
  );
  lines.push("| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |");
  for (const row of report.repeated_and_imports ?? []) {
    const sc = row.solver_counters;
    lines.push(
      `| ${row.imported_classes ? "cross-module" : "single-module"} | ${row.repeats} | ${row.variant} (${row.label}) | ${fmtMs(row.check_ms?.median)} | ${fmtMs(row.entail_ms?.median)} | ${fmtInt(sc?.steps)} | ${sc ? `${sc.closure_calls} (${sc.quant_closures})` : "—"} | ${fmtInt(sc?.quant_applications)} | ${sc ? `${sc.cache_hits} / ${sc.cache_misses} / ${sc.cache_bypassed_quant}` : "—"} |`,
    );
  }
  lines.push("");

  // 4. Solver pass / missing / overlap cases
  lines.push("## Solver pass, missing, and overlap scaling", "");
  lines.push(
    "| Depth | Case | Expected | Observed | Check (ms) | Entail (ms) | Steps | Closures (quant) | Max depth |",
  );
  lines.push("| ---: | --- | --- | --- | ---: | ---: | ---: | ---: | ---: |");
  for (const row of report.solver_cases ?? []) {
    const sc = row.solver_counters;
    lines.push(
      `| ${row.depth} | ${row.kind} | ${row.expected_error ?? "pass"} | ${row.observed_errors.length ? row.observed_errors.join(",") : "pass"} | ${fmtMs(row.check_ms?.median)} | ${fmtMs(row.entail_ms?.median)} | ${fmtInt(sc?.steps)} | ${sc ? `${sc.closure_calls} (${sc.quant_closures})` : "—"} | ${fmtInt(sc?.max_depth)} |`,
    );
  }
  lines.push("");

  // 5. Runtime, output bytes & codegen proxies
  lines.push("## Multi-backend runtime, output bytes, and structural proxies", "");
  for (const entry of report.runtime_matrix ?? []) {
    lines.push(`### Depth ${entry.depth} · \`${entry.profile}\` · ${entry.iterations} iterations`, "");
    lines.push(
      "**Portable IR structural proxies (`program.ir.json`, user modules):**",
      "",
      "| Variant | `Dict::Lambda` | `Dict::Apply` | `Dict::Super` | `Dict::Instance` (args / const) | `Dict::Field` | `Expr::Dicts` | `Expr::Method` | `Expr::Lambda` | Max dict depth |",
      "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    );
    for (const v of VARIANTS) {
      const ir = entry.ir_proxies?.[v];
      if (!ir) continue;
      lines.push(
        `| ${v} (${VARIANT_LABELS[v]}) | ${ir.dict_lambda} | ${ir.dict_apply} | ${ir.dict_super} | ${ir.dict_instance_with_args} / ${ir.dict_instance_const} | ${ir.dict_field} | ${ir.expr_dicts_sites} | ${ir.expr_method_sites} | ${ir.expr_lambda_sites} | ${ir.max_dict_depth} |`,
      );
    }
    lines.push("");

    lines.push(
      "**Targets (direct timings, exact output bytes, direct counters, and labeled codegen proxies):**",
      "",
      "| Target | Variant | Status | Build (ms) | Emit / guest (ms) | Runtime CPU or Wall (ms) | ns / iter | Output bytes | Direct runtime counters | Codegen structural proxies |",
      "| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |",
    );
    for (const [target, perVariant] of Object.entries(entry.targets ?? {})) {
      for (const v of VARIANTS) {
        const data = perVariant[v];
        if (!data) continue;
        if (data.status !== "ok") {
          lines.push(
            `| ${target} | ${v} (${VARIANT_LABELS[v]}) | **${data.status}** (${(data.error_codes ?? []).join(",")}) | ${fmtMs(data.build?.wall_ms)} | — | — | — | — | unavailable (${oneLine(data.reason ?? "rejected")}) | — |`,
          );
          continue;
        }
        const emitMs =
          target === "vm"
            ? data.build?.stages_ms?.emitting_backend
            : data.build?.backend_ms?.generate_guest ?? data.build?.stages_ms?.emitting_backend;
        const rtMs =
          target === "wasm"
            ? `${fmtMs(data.runtime?.wall_median_ms)} wall`
            : target === "vm" && typeof data.runtime?.interp_cpu_min_ms === "number"
              ? `${fmtMs(data.runtime?.cpu_min_ms)} native / ${fmtMs(data.runtime?.interp_cpu_min_ms)} interp cpu`
              : `${fmtMs(data.runtime?.cpu_min_ms)} cpu / ${fmtMs(data.runtime?.wall_median_ms)} wall`;
        const nsIter =
          target === "wasm" ? data.runtime?.ns_per_iter : data.runtime?.cpu_ns_per_iter;
        let bytesStr = "—";
        if (target === "vm") bytesStr = `${fmtBytes(data.output_bytes?.fvm_bytes)} (.fvm)`;
        else if (target.startsWith("js")) {
          bytesStr = `${fmtBytes(data.output_bytes?.user_js_bytes)} user / ${fmtBytes(data.output_bytes?.total_js_bytes)} total`;
        } else if (target === "go") {
          bytesStr = `${fmtBytes(data.output_bytes?.go_binary_bytes)} bin`;
        } else if (target === "wasm") {
          bytesStr = `${fmtBytes(data.output_bytes?.wasm_bytes)} (.wasm)`;
        }

        let countersStr = "unavailable";
        const dc = data.direct_counters;
        if (dc?.metric_kind === "direct_counter") {
          if (target === "vm") {
            const natRegions = dc.engine_native
              ? dc.engine_native.native_calls + dc.engine_native.region_calls
              : dc.native_calls + dc.region_calls;
            countersStr = `interp: dispatches=${fmtInt(dc.instructions_dispatched)}, allocs=${fmtInt(dc.allocations)}, frames=${fmtInt(dc.frames)}; native regions=${fmtInt(natRegions)}`;
          } else if (target === "wasm") {
            countersStr = `allocs=${fmtInt(dc.delta_allocations)}, reuses=${fmtInt(dc.delta_pool_reuses)}+${fmtInt(dc.delta_in_place_reuses)}, peakLive=${fmtBytes(dc.peak_live_bytes)}B`;
          }
        } else if (dc?.metric_kind === "unavailable") {
          countersStr = "unavailable";
        }

        let proxyStr = "—";
        const cp = data.codegen_proxies;
        if (cp) {
          if (target.startsWith("js")) {
            proxyStr = `hoist($dc=${cp.hoisted_dict_consts},$dm=${cp.hoisted_direct_methods}), super=${cp.super_projections}, instCalls=${cp.instance_dict_calls}, =>=${cp.arrow_closures}`;
          } else if (target === "go") {
            proxyStr = `Inst=${cp.flickrt_inst_calls}, Super=${cp.flickrt_super_calls}, Call=${cp.flickrt_call_sites}, func=${cp.closure_literals}`;
          } else if (target === "wasm") {
            proxyStr = `funcs=${cp.wasm_function_count}, code=${fmtBytes(cp.wasm_code_section_bytes)}B`;
          }
        }

        lines.push(
          `| ${target} | ${v} (${VARIANT_LABELS[v]}) | ok | ${fmtMs(data.build?.wall_ms)} | ${fmtMs(emitMs)} | ${rtMs} | ${fmtInt(nsIter)} | ${bytesStr} | ${countersStr} | ${proxyStr} |`,
        );
      }
    }
    lines.push("");
  }

  // 6. Linkage to follow-up optimization issues
  lines.push("## Linkage to follow-up optimizations (#1977, #1978, #1979)", "");
  lines.push(
    "- **#1977 (normalize & specialize `Dict::Lambda`/`Dict::Apply`)**: Tracked by Variant B vs Variant A/C on IR `dict_apply` / `dict_lambda`, JS `super_projections` / `hoisted_dict_consts`, Go `flickrt_inst_calls` / `flickrt_super_calls`, VM `allocations` / `instructions_dispatched`, and Wasm `FLICK-P012` support (currently blocked when `CanonicalDict::from_static` returns `None` for `Dict::Lambda`/`Dict::Apply`).",
    "- **#1978 (share & hoist repeated dictionary evidence)**: Tracked by repeated-use `ir_proxies`, JS `$dc_*`/`$dm_*` hoisting proxies, Go `flickrt.Inst`/`flickrt.Super` counts, VM allocations per iteration, and output byte growth with depth.",
    "- **#1979 (canonical scoped solver cache for quantified givens)**: Tracked directly by `solver.cache_bypassed_quant`, `solver.steps`, `solver.closure_calls`, and `frontend entail` ms across depth scaling and repeated-use sweeps.",
    "- **Variant D invariant**: Must retain dynamic dictionary dispatch (verified by the `TallyT` `+1` bias oracle) even after #1977/#1978/#1979 land.",
  );

  return lines.join("\n");
}

/** Compares two raw JSON reports (e.g. baseline vs normalization/hoisting/cache candidate). */
export function compareReports(baseline, candidate) {
  const lines = [
    `# Quantified benchmark comparison: \`${baseline.config}\` → \`${candidate.config}\``,
    "",
    `- **Baseline**: \`${baseline.meta?.revision ?? "unknown"}\` (${baseline.meta?.date ?? "unknown"})`,
    `- **Candidate**: \`${candidate.meta?.revision ?? "unknown"}\` (${candidate.meta?.date ?? "unknown"})`,
    "",
    "## Depth scaling deltas (Variant B quantified)",
    "",
    "| Depth | Entail ms (base → cand) | Ratio | Solver steps | Cache bypass (quant) | IR `Dict::Apply` |",
    "| ---: | ---: | ---: | ---: | ---: | ---: |",
  ];
  const baseScale = new Map(
    (baseline.depth_scaling ?? []).map((r) => [`${r.depth}:${r.variant}`, r]),
  );
  for (const row of candidate.depth_scaling ?? []) {
    if (row.variant !== "B") continue;
    const prev = baseScale.get(`${row.depth}:${row.variant}`);
    if (!prev) continue;
    const bEnt = prev.entail_ms?.median;
    const cEnt = row.entail_ms?.median;
    lines.push(
      `| ${row.depth} | ${fmtMs(bEnt)} → ${fmtMs(cEnt)} | ${fmtRatio(bEnt, cEnt)} | ${fmtInt(prev.solver_counters?.steps)} → ${fmtInt(row.solver_counters?.steps)} | ${fmtInt(prev.solver_counters?.cache_bypassed_quant)} → ${fmtInt(row.solver_counters?.cache_bypassed_quant)} | ${fmtInt(prev.ir_proxies?.dict_apply)} → ${fmtInt(row.ir_proxies?.dict_apply)} |`,
    );
  }
  lines.push("");

  lines.push("## Runtime deltas (release)", "");
  lines.push(
    "| Depth | Target | Variant | Runtime ms (base → cand) | Ratio | Output bytes (base → cand) | VM/Wasm allocs (base → cand) |",
  );
  lines.push("| ---: | --- | --- | ---: | ---: | ---: | ---: |");

  const baseRt = new Map(
    (baseline.runtime_matrix ?? []).map((e) => [`${e.depth}:${e.profile}`, e]),
  );
  for (const entry of candidate.runtime_matrix ?? []) {
    if (entry.profile !== "release") continue;
    const prevEntry = baseRt.get(`${entry.depth}:${entry.profile}`);
    if (!prevEntry) continue;
    for (const [target, perVariant] of Object.entries(entry.targets ?? {})) {
      for (const v of VARIANTS) {
        const cur = perVariant[v];
        const prev = prevEntry.targets?.[target]?.[v];
        if (!cur || !prev) continue;
        if (cur.status !== "ok" || prev.status !== "ok") {
          lines.push(
            `| ${entry.depth} | ${target} | ${v} | ${prev.status} → ${cur.status} | — | — | — |`,
          );
          continue;
        }
        const prevMs = target === "wasm" ? prev.runtime?.wall_median_ms : prev.runtime?.cpu_min_ms;
        const curMs = target === "wasm" ? cur.runtime?.wall_median_ms : cur.runtime?.cpu_min_ms;
        const getBytes = (d) =>
          target === "vm"
            ? d.output_bytes?.fvm_bytes
            : target === "go"
              ? d.output_bytes?.go_binary_bytes
              : target === "wasm"
                ? d.output_bytes?.wasm_bytes
                : d.output_bytes?.user_js_bytes;
        const getAllocs = (d) =>
          target === "vm"
            ? d.direct_counters?.allocations
            : target === "wasm"
              ? d.direct_counters?.delta_allocations
              : null;
        const pA = getAllocs(prev);
        const cA = getAllocs(cur);
        const allocStr = pA !== null && cA !== null ? `${fmtInt(pA)} → ${fmtInt(cA)}` : "unavailable";
        lines.push(
          `| ${entry.depth} | ${target} | ${v} | ${fmtMs(prevMs)} → ${fmtMs(curMs)} | ${fmtRatio(prevMs, curMs)} | ${fmtBytes(getBytes(prev))} → ${fmtBytes(getBytes(cur))} | ${allocStr} |`,
        );
      }
    }
  }
  return lines.join("\n");
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const { values, positionals } = parseArgs({
    options: {
      compare: { type: "boolean", default: false },
    },
    allowPositionals: true,
  });
  if (values.compare) {
    if (positionals.length < 2) {
      console.error("usage: report.mjs --compare <baseline.json> <candidate.json>");
      process.exit(2);
    }
    const base = JSON.parse(readFileSync(path.resolve(positionals[0]), "utf8"));
    const cand = JSON.parse(readFileSync(path.resolve(positionals[1]), "utf8"));
    console.log(compareReports(base, cand));
  } else {
    if (positionals.length < 1) {
      console.error("usage: report.mjs <samples.json>");
      process.exit(2);
    }
    const doc = JSON.parse(readFileSync(path.resolve(positionals[0]), "utf8"));
    console.log(formatMarkdownReport(doc));
  }
}
