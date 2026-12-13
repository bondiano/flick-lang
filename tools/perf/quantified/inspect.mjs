// IR, backend codegen, Wasm section, and compiler `--timings` inspection
// helpers for the quantified constraint benchmark suite (#1982).
//
// Every metric is explicitly tagged as either a direct measurement/counter
// (`direct_timing`, `direct_counter`, `direct_size`) or a static structural
// proxy (`structural_proxy`). Unavailable runtime instrumentation is never
// fabricated.
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import path from "node:path";

/** Walks a serialized `flick_ir::Dict` JSON node and accumulates counts and max depth. */
function walkDict(node, stats, depth = 1) {
  if (!node || typeof node !== "object") {
    if (node === "Error") stats.dict_other += 1;
    return;
  }
  if (depth > stats.max_dict_depth) stats.max_dict_depth = depth;

  if ("Lambda" in node) {
    stats.dict_lambda += 1;
    walkDict(node.Lambda.body, stats, depth + 1);
  } else if ("Apply" in node) {
    stats.dict_apply += 1;
    walkDict(node.Apply.func, stats, depth + 1);
    for (const arg of node.Apply.args ?? []) walkDict(arg, stats, depth + 1);
  } else if ("Super" in node) {
    stats.dict_super += 1;
    walkDict(node.Super.dict, stats, depth + 1);
  } else if ("Instance" in node) {
    const args = node.Instance.args ?? [];
    if (args.length > 0) stats.dict_instance_with_args += 1;
    else stats.dict_instance_const += 1;
    for (const arg of args) walkDict(arg, stats, depth + 1);
  } else if ("Given" in node) {
    stats.dict_given += 1;
  } else if ("Field" in node) {
    stats.dict_field += 1;
  } else if ("Structural" in node) {
    stats.dict_other += 1;
    for (const field of node.Structural.fields ?? []) walkDict(field, stats, depth + 1);
  } else {
    stats.dict_other += 1;
  }
}

/** Walks a serialized `flick_ir::Expr` JSON tree, counting expression and dictionary nodes. */
function walkExpr(expr, stats) {
  if (!expr || typeof expr !== "object") return;
  const kind = expr.kind;
  if (!kind || typeof kind !== "object") return;

  if ("Method" in kind) {
    stats.expr_method_sites += 1;
    walkDict(kind.Method.dict, stats, 1);
    return;
  }
  if ("Dicts" in kind) {
    stats.expr_dicts_sites += 1;
    const [inner, dicts] = kind.Dicts;
    walkExpr(inner, stats);
    for (const d of dicts ?? []) walkDict(d, stats, 1);
    return;
  }
  if ("Abstract" in kind) {
    const [, inner] = kind.Abstract;
    walkExpr(inner, stats);
    return;
  }
  if ("Lambda" in kind) {
    stats.expr_lambda_sites += 1;
    walkExpr(kind.Lambda.body, stats);
    return;
  }
  if ("Dictionary" in kind) {
    stats.expr_dictionary_literals += 1;
    for (const [, val] of kind.Dictionary ?? []) walkExpr(val, stats);
    return;
  }
  if ("App" in kind) {
    walkExpr(kind.App.func, stats);
    walkExpr(kind.App.arg, stats);
    return;
  }
  if ("Block" in kind) {
    const [stmts, tail] = kind.Block;
    for (const stmt of stmts ?? []) walkStmt(stmt, stats);
    walkExpr(tail, stats);
    return;
  }
  if ("If" in kind) {
    for (const part of kind.If) walkExpr(part, stats);
    return;
  }
  if ("Match" in kind) {
    const [scrutinee, arms] = kind.Match;
    walkExpr(scrutinee, stats);
    for (const arm of arms ?? []) {
      if (arm.guard) walkExpr(arm.guard, stats);
      walkExpr(arm.body, stats);
    }
    return;
  }
  if ("Tuple" in kind) {
    for (const item of kind.Tuple) walkExpr(item, stats);
    return;
  }
  if ("List" in kind) {
    for (const item of kind.List) walkExpr(item, stats);
    return;
  }
  if ("Record" in kind) {
    for (const [, val] of kind.Record) walkExpr(val, stats);
    return;
  }
  if ("Update" in kind) {
    const [base, fields] = kind.Update;
    walkExpr(base, stats);
    for (const [, val] of fields ?? []) walkExpr(val, stats);
    return;
  }
  if ("RecordOverlay" in kind) {
    for (const part of kind.RecordOverlay) walkExpr(part, stats);
    return;
  }
  if ("Field" in kind) {
    walkExpr(kind.Field[0], stats);
    return;
  }
  if ("Binary" in kind) {
    walkExpr(kind.Binary[1], stats);
    walkExpr(kind.Binary[2], stats);
    return;
  }
  if ("Not" in kind) {
    walkExpr(kind.Not, stats);
    return;
  }
  if ("Unwrap" in kind) {
    walkExpr(kind.Unwrap, stats);
    return;
  }
  if ("Neg" in kind) {
    walkExpr(kind.Neg, stats);
    return;
  }
  if ("Lift" in kind) {
    walkExpr(kind.Lift[0], stats);
    return;
  }
  if ("Task" in kind) {
    walkExpr(kind.Task, stats);
    return;
  }
  if ("Lazy" in kind) {
    walkExpr(kind.Lazy.body ?? kind.Lazy, stats);
    return;
  }
  if ("Loop" in kind) {
    walkExpr(kind.Loop.condition, stats);
    walkExpr(kind.Loop.body, stats);
    return;
  }
  if ("ControlLoop" in kind) {
    if (kind.ControlLoop.condition) walkExpr(kind.ControlLoop.condition, stats);
    walkExpr(kind.ControlLoop.body, stats);
    return;
  }
  if ("Generate" in kind) {
    walkExpr(kind.Generate.body, stats);
    if (kind.Generate.limit) walkExpr(kind.Generate.limit, stats);
    return;
  }
  if ("Each" in kind) {
    if (kind.Each.stop) walkExpr(kind.Each.stop, stats);
    walkExpr(kind.Each.source, stats);
    walkExpr(kind.Each.body, stats);
    return;
  }
  if ("Yield" in kind) {
    walkExpr(kind.Yield, stats);
    return;
  }
  // Generic fallback for any remaining nested Expr variants (Handle, Try, Scope, etc.).
  for (const val of Object.values(kind)) {
    walkUnknown(val, stats);
  }
}

function walkStmt(stmt, stats) {
  if (!stmt || typeof stmt !== "object") return;
  for (const val of Object.values(stmt)) {
    walkUnknown(val, stats);
  }
}

function walkUnknown(val, stats) {
  if (!val || typeof val !== "object") return;
  if (Array.isArray(val)) {
    for (const item of val) walkUnknown(item, stats);
    return;
  }
  if ("kind" in val && "span" in val) {
    walkExpr(val, stats);
    return;
  }
  for (const child of Object.values(val)) {
    walkUnknown(child, stats);
  }
}

/**
 * Inspects a parsed `program.ir.json` object and returns deterministic IR
 * structural counts over user modules (`!mod.builtin`).
 */
export function inspectIrProgram(program) {
  const stats = {
    metric_kind: "structural_proxy",
    user_modules: 0,
    dict_lambda: 0,
    dict_apply: 0,
    dict_super: 0,
    dict_instance_with_args: 0,
    dict_instance_const: 0,
    dict_given: 0,
    dict_field: 0,
    dict_other: 0,
    max_dict_depth: 0,
    expr_dicts_sites: 0,
    expr_method_sites: 0,
    expr_lambda_sites: 0,
    expr_dictionary_literals: 0,
    value_dict_params: 0,
  };

  for (const mod of program?.modules ?? []) {
    if (mod.builtin) continue;
    stats.user_modules += 1;
    for (const item of mod.items ?? []) {
      const k = item?.kind;
      if (!k || typeof k !== "object") continue;
      if ("Value" in k) {
        stats.value_dict_params += (k.Value.dicts ?? []).length;
        walkExpr(k.Value.body, stats);
      } else if ("Destructure" in k) {
        walkExpr(k.Destructure.body, stats);
      } else if ("Instance" in k) {
        for (const [, supDict] of k.Instance.info?.supers ?? []) {
          walkDict(supDict, stats, 1);
        }
        for (const [, methodExpr] of k.Instance.methods ?? []) {
          walkExpr(methodExpr, stats);
        }
      } else if ("Foreign" in k && k.Foreign.catch) {
        walkExpr(k.Foreign.catch, stats);
      }
    }
  }
  return stats;
}

function countMatches(text, regex) {
  const matches = text.match(regex);
  return matches ? matches.length : 0;
}

function listFilesRecursive(dir, relative = "") {
  if (!existsSync(dir)) return [];
  const out = [];
  for (const entry of readdirSync(path.join(dir, relative), { withFileTypes: true })) {
    const rel = relative ? `${relative}/${entry.name}` : entry.name;
    if (entry.isDirectory()) out.push(...listFilesRecursive(dir, rel));
    else if (entry.isFile()) out.push(rel);
  }
  return out.sort();
}

/**
 * Inspects a JS `dist/` directory for exact output bytes and static JS codegen proxies.
 */
export function inspectJsOutput(distDir) {
  const files = listFilesRecursive(distDir);
  let userJsBytes = 0;
  let totalJsBytes = 0;
  let sourcemapBytes = 0;
  let userCode = "";

  for (const rel of files) {
    const full = path.join(distDir, rel);
    const size = statSync(full).size;
    if (rel.endsWith(".js.map")) {
      sourcemapBytes += size;
    } else if (rel.endsWith(".js")) {
      totalJsBytes += size;
      if (!rel.startsWith("_flick/") && !rel.startsWith("flick-")) {
        userJsBytes += size;
        userCode += `${readFileSync(full, "utf8")}\n`;
      }
    }
  }

  return {
    output_bytes: {
      metric_kind: "direct_size",
      user_js_bytes: userJsBytes,
      total_js_bytes: totalJsBytes,
      sourcemap_bytes: sourcemapBytes,
      js_file_count: files.filter((f) => f.endsWith(".js")).length,
    },
    codegen_proxies: {
      metric_kind: "structural_proxy",
      hoisted_dict_consts: countMatches(userCode, /\b(?:const|let)\s+\$dc_\d+\b/g),
      hoisted_direct_methods: countMatches(userCode, /\b(?:const|let)\s+\$dm_\d+\b/g),
      super_projections: countMatches(
        userCode,
        /\.\$(?:Monad|Applicative|Functor|QuantTrans|ExplicitTrans)\b/g,
      ),
      instance_dict_calls: countMatches(userCode, /\$i_[A-Za-z0-9_$]+\(/g),
      direct_method_refs: countMatches(userCode, /\$i_[A-Za-z0-9_]+\$[A-Za-z0-9_]+/g),
      arrow_closures: countMatches(userCode, /=>/g),
    },
  };
}

/**
 * Inspects Go binary bytes and optional inspected Go source text (`flick inspect --target go --emit output`).
 */
export function inspectGoOutput(binaryPath, inspectedGoSource = null) {
  const binaryBytes = binaryPath && existsSync(binaryPath) ? statSync(binaryPath).size : null;
  if (inspectedGoSource === null) {
    return {
      output_bytes: {
        metric_kind: "direct_size",
        go_binary_bytes: binaryBytes,
      },
      codegen_proxies: null,
    };
  }
  return {
    output_bytes: {
      metric_kind: "direct_size",
      go_binary_bytes: binaryBytes,
      go_source_bytes: Buffer.byteLength(inspectedGoSource, "utf8"),
    },
    codegen_proxies: {
      metric_kind: "structural_proxy",
      flickrt_inst_calls: countMatches(inspectedGoSource, /\bflickrt\.Inst\(/g),
      flickrt_super_calls: countMatches(inspectedGoSource, /\bflickrt\.Super\(/g),
      flickrt_call_sites: countMatches(inspectedGoSource, /\bflickrt\.Call\(/g),
      flickrt_poly_closures: countMatches(inspectedGoSource, /\bflickrt\.Poly\(/g),
      closure_literals: countMatches(inspectedGoSource, /\bfunc\(/g),
    },
  };
}

/** Reads an unsigned LEB128 integer from `buf` at `offset`, returning `[value, nextOffset]`. */
function readUleb128(buf, offset) {
  let result = 0;
  let shift = 0;
  let pos = offset;
  while (pos < buf.length) {
    const byte = buf[pos++];
    result |= (byte & 0x7f) << shift;
    if ((byte & 0x80) === 0) return [result >>> 0, pos];
    shift += 7;
  }
  throw new Error("truncated LEB128 in wasm binary");
}

/**
 * Parses a WebAssembly core module binary header and section directory to report
 * exact artifact bytes and section sizes (`code_section_bytes`, `function_count`, etc.).
 */
export function inspectWasmBinary(wasmPath, loaderPath = null) {
  const buf = readFileSync(wasmPath);
  if (buf.length < 8 || buf[0] !== 0x00 || buf[1] !== 0x61 || buf[2] !== 0x73 || buf[3] !== 0x6d) {
    throw new Error(`not a core wasm module: ${wasmPath}`);
  }
  let pos = 8;
  let functionCount = 0;
  let codeSectionBytes = 0;
  let tableSectionBytes = 0;
  let elementSectionBytes = 0;
  let dataSectionBytes = 0;
  while (pos < buf.length) {
    const sectionId = buf[pos++];
    const [sectionSize, payloadStart] = readUleb128(buf, pos);
    const payloadEnd = payloadStart + sectionSize;
    if (sectionId === 3) {
      const [count] = readUleb128(buf, payloadStart);
      functionCount = count;
    } else if (sectionId === 4) {
      tableSectionBytes += sectionSize;
    } else if (sectionId === 9) {
      elementSectionBytes += sectionSize;
    } else if (sectionId === 10) {
      codeSectionBytes += sectionSize;
    } else if (sectionId === 11) {
      dataSectionBytes += sectionSize;
    }
    pos = payloadEnd;
  }
  return {
    output_bytes: {
      metric_kind: "direct_size",
      wasm_bytes: buf.length,
      loader_js_bytes: loaderPath && existsSync(loaderPath) ? statSync(loaderPath).size : null,
    },
    codegen_proxies: {
      metric_kind: "structural_proxy",
      wasm_function_count: functionCount,
      wasm_code_section_bytes: codeSectionBytes,
      wasm_table_section_bytes: tableSectionBytes,
      wasm_element_section_bytes: elementSectionBytes,
      wasm_data_section_bytes: dataSectionBytes,
    },
  };
}

/**
 * Extracts normalized frontend/backend timings and solver counters from a
 * `--timings --diagnostics json` stderr stream.
 */
export function parseTimingsStderr(stderr) {
  const events = stderr
    .split("\n")
    .filter((line) => line.startsWith("{"))
    .map((line) => {
      try {
        return JSON.parse(line);
      } catch {
        return null;
      }
    })
    .filter(Boolean);

  const diagnostics = events.filter((e) => e.type === "diagnostic");
  const timings = events.findLast((e) => e.type === "timings") ?? null;

  const sumMicros = (list) => {
    const map = {};
    for (const item of list ?? []) {
      map[item.label] = (map[item.label] ?? 0) + item.micros;
    }
    return map;
  };
  const stagesUs = sumMicros(timings?.stages);
  const phasesUs = sumMicros(timings?.phases);
  const counters = {};
  for (const item of timings?.counters ?? []) {
    counters[item.label] = item.count;
  }
  const metricsBytes = {};
  for (const item of timings?.metrics ?? []) {
    metricsBytes[item.label] = (metricsBytes[item.label] ?? 0) + item.bytes;
  }
  const decisions = timings?.["module-cache"] ?? [];
  const moduleCache = {
    reused: decisions.filter((d) => d.reason === "reused").length,
    restored: decisions.filter((d) => d.reason === "taken from the store").length,
    checked: decisions.filter((d) => d.reason !== "reused" && d.reason !== "taken from the store").length,
    total: decisions.length,
  };
  const specs = timings?.specializations ?? [];
  const specializations =
    specs.length > 0
      ? {
          built: specs.reduce((s, e) => s + (e.built ?? 0), 0),
          reused: specs.reduce((s, e) => s + (e.reused ?? 0), 0),
        }
      : null;

  const toMs = (us) => (typeof us === "number" ? Number((us / 1000).toFixed(3)) : null);

  return {
    diagnostics,
    errorCodes: diagnostics
      .filter((d) => d.severity === "error" || d.severity === 1)
      .map((d) => d.code)
      .sort(),
    hasTimings: timings !== null,
    stagesMs: {
      resolving_project: toMs(stagesUs["Resolving project"]),
      preparing_compiler: toMs(stagesUs["Preparing compiler"]),
      checking_modules: toMs(stagesUs["Checking Flick modules"]),
      compiling_modules: toMs(stagesUs["Compiling Flick modules"]),
      emitting_backend: toMs(stagesUs["Emitting backend output"]),
      saving_cache: toMs(stagesUs["Saving build cache"]),
    },
    frontendMs: {
      parse: toMs(phasesUs["frontend parse"]),
      check: toMs(phasesUs["frontend check"]),
      entail: toMs(phasesUs["frontend entail"]),
      builtins_cache_read: toMs(phasesUs["built-in modules read from their cache"]),
      builtins_checked: toMs(phasesUs["built-in modules checked"]),
    },
    backendMs: {
      prepare_request: toMs(phasesUs["backend prepare request"]),
      generate_guest: toMs(phasesUs["backend generate #1: guest call"]),
      external_tools: toMs(phasesUs["backend external tool steps"]),
      outputs: toMs(phasesUs["backend outputs"]),
      vm_lower_specialize: toMs(phasesUs["vm lower & specialize"]),
      vm_image_encode: toMs(phasesUs["vm image encode"]),
    },
    solverCounters: {
      metric_kind: "direct_counter",
      steps: counters["solver.steps"] ?? 0,
      entail_calls: counters["solver.entail_calls"] ?? 0,
      closure_calls: counters["solver.closure_calls"] ?? 0,
      quant_closures: counters["solver.quant_closures"] ?? 0,
      cache_hits: counters["solver.cache_hits"] ?? 0,
      cache_misses: counters["solver.cache_misses"] ?? 0,
      cache_bypassed_quant: counters["solver.cache_bypassed_quant"] ?? 0,
      cache_inserts: counters["solver.cache_inserts"] ?? 0,
      quant_applications: counters["solver.quant_applications"] ?? 0,
      instance_resolutions: counters["solver.instance_resolutions"] ?? 0,
      max_depth: counters["solver.max_depth"] ?? 0,
    },
    metricsBytes,
    moduleCache,
    specializations,
  };
}
