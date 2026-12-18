// Deterministic fixture generator for quantified constraint benchmarks (#1982).
//
// Generates reproducible Flick projects separating quantified superclass
// evidence overhead from intrinsic transformer-stack cost across four
// equivalent implementations:
//   A (explicit):   explicit intermediate Monad constraints, same stack
//   B (quantified): quantified superclass constraints, same work & representation
//   C (concrete):   concrete stack with statically known evidence
//   D (dynamic):    existential GADT stack receiving dynamic evidence at runtime
//
// Also re-exports solver pass, missing (FLICK-C001), and overlap (FLICK-C003)
// stress fixtures parameterized by depth (1, 2, 4, 8, 16, 32), repeated evidence
// uses, and cross-module vs single-module class imports.
import { mkdirSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

import {
  CHECKSUM_MOD,
  DEFAULT_FEE,
  DEFAULT_SUBTOTAL,
  VARIANT_LABELS,
  checkoutBody,
  checkoutModuleSource,
  mainModuleSource,
  wasmEntryModuleSource,
} from "./checkout-templates.mjs";
import { generateSolverProject } from "./solver-fixtures.mjs";
import {
  classesSource,
  concreteLayers,
  nestCall,
  nestType,
  transDecls,
  transModuleSource,
} from "./templates.mjs";

export {
  CHECKSUM_MOD,
  DEFAULT_FEE,
  DEFAULT_SUBTOTAL,
  VARIANT_LABELS,
  concreteLayers,
  generateSolverProject,
  nestCall,
  nestType,
};

export const VARIANTS = ["A", "B", "C", "D"];

/** Independent oracle for the single subtotal transformation (`2500 + 200 = 2700`). */
export function expectedSubtotal(base = DEFAULT_SUBTOTAL, fee = DEFAULT_FEE) {
  return base + fee;
}

/** Independent oracle for the Variant D dynamic-evidence witness (`TallyT` adds +1 in `quant_lift`). */
export function expectedDynBias(base = DEFAULT_SUBTOTAL, fee = DEFAULT_FEE) {
  return base + fee + 1;
}

/**
 * Independent oracle for the hot-loop aggregate checksum.
 * Uses only non-negative 32-bit safe arithmetic: `acc <= 1_000_002`,
 * `acc * 31 + out <= 31_002_782 < 2^31 - 1`, matching Flick's wrapping `Int` (Int32).
 */
export function expectedLoopChecksum(iterations, base = DEFAULT_SUBTOTAL, fee = DEFAULT_FEE) {
  let acc = 0;
  for (let i = 0; i < iterations; i++) {
    const out = base + (i % 17) + fee + (i % 5);
    acc = (acc * 31 + out) % CHECKSUM_MOD;
  }
  return acc;
}

/** Independent oracle for the exact stdout line printed by `App.Main` across A, B, C, and D. */
export function expectedStdout({ iterations, base = DEFAULT_SUBTOTAL, fee = DEFAULT_FEE, repeats = 1 }) {
  const single = expectedSubtotal(base, fee);
  const mapped = expectedSubtotal(base, fee);
  const repeatedSum = single * repeats;
  const checksum = expectedLoopChecksum(iterations, base, fee);
  return `${single} ${mapped} ${repeatedSum} ${checksum}`;
}

/**
 * Generates all files (relative path -> UTF-8 source) for a benchmark project.
 */
export function generateRuntimeProject({
  variant,
  depth = 2,
  iterations = 20_000,
  repeats = 1,
  importedClasses = true,
  wasm = false,
} = {}) {
  if (!VARIANTS.includes(variant)) {
    throw new Error(`variant must be one of ${VARIANTS.join(", ")}, got ${variant}`);
  }
  if (!Number.isInteger(depth) || depth < 1) {
    throw new Error(`depth must be a positive integer, got ${depth}`);
  }
  if (!Number.isInteger(repeats) || repeats < 1) {
    throw new Error(`repeats must be a positive integer, got ${repeats}`);
  }
  if (!Number.isInteger(iterations) || iterations < 1) {
    throw new Error(`iterations must be a positive integer, got ${iterations}`);
  }

  const entryModule = wasm ? "App.WasmEntry" : "App.Main";
  const manifest = wasm
    ? `schema-version = 1

[project]
kind = "app"
entry = "${entryModule}"
source-dir = "src"

[build]
out-dir = "dist"
environment = "wasm/node"

[dependencies]
std = "0.4.0"
`
    : `schema-version = 1

[project]
kind = "app"
entry = "${entryModule}"
source-dir = "src"

[build]
out-dir = "dist"

[tools]
"flick/go" = ["go"]

[dependencies]
std = "0.4.0"
`;

  const includeExplicit = variant === "A" || variant === "C";
  const includeQuant = variant === "B" || variant === "D";
  const includeDynamic = variant === "D";

  if (importedClasses) {
    const files = {
      "flick.toml": manifest,
      "src/Bench/Classes.fl": classesSource({ includeExplicit, includeQuant }),
      "src/Bench/Trans.fl": transModuleSource({ includeExplicit, includeQuant, includeDynamic }),
      "src/Bench/Checkout.fl": checkoutModuleSource({ variant, depth, repeats }),
    };
    if (wasm) {
      files["src/App/WasmEntry.fl"] = wasmEntryModuleSource({ variant, importedClasses: true });
    } else {
      files["src/App/Main.fl"] = mainModuleSource({ variant, iterations, importedClasses: true });
    }
    return files;
  }

  // Single-module variant (`importedClasses = false`): classes, transformers,
  // checkout helpers, and entry point live in one module to contrast with
  // cross-module `.iface` quantified superclass resolution.
  const body = checkoutBody({ variant, depth, repeats });
  const inlineClassDecls = [];
  if (includeExplicit) {
    inlineClassDecls.push(`class ExplicitTrans (t : (Type -> Type) -> Type -> Type) =
  explicit_lift : forall c m a. Monad m => (m a)^c -> (t m a)^c`);
  }
  if (includeQuant) {
    inlineClassDecls.push(`class (forall m. Monad m => Monad (t m)) => QuantTrans (t : (Type -> Type) -> Type -> Type) =
  quant_lift : forall c m a. Monad m => (m a)^c -> (t m a)^c`);
  }
  const inlineClasses = inlineClassDecls.join("\n\n");
  const inlineTrans = transDecls({ includeExplicit, includeQuant, includeDynamic });

  if (wasm) {
    const extraExport =
      variant === "D"
        ? `\n@export "run_dyn_bias"\nexport_dyn_bias : Int -> Int -> Int\nlet export_dyn_bias base fee = run_dyn_bias base fee\n`
        : "";
    return {
      "flick.toml": manifest,
      "src/App/WasmEntry.fl": `module App.WasmEntry exposing (main, export_subtotal, export_mapped, export_repeats, export_loop${variant === "D" ? ", export_dyn_bias" : ""})

${inlineClasses}

${inlineTrans}

${body}

@export "run_subtotal"
export_subtotal : Int -> Int -> Int
let export_subtotal base fee = run_subtotal base fee

@export "run_mapped"
export_mapped : Int -> Int -> Int
let export_mapped base fee = run_mapped base fee

@export "run_repeats"
export_repeats : Int -> Int -> Int
let export_repeats base fee = run_repeats base fee

@export "run_loop"
export_loop : Int -> Int -> Int -> Int
let export_loop iterations base fee = run_loop iterations base fee
${extraExport}
main : Unit -> Unit
let main () = ()
`,
    };
  }

  const biasCheck =
    variant === "D"
      ? `  let bias = run_dyn_bias base fee\n  if bias != base + fee + 1 then\n    Platform.stdout_line ("BIAS_MISMATCH " ++ show bias)\n  else\n    Platform.stdout_line (show single ++ " " ++ show mapped ++ " " ++ show repeated ++ " " ++ show checksum)`
      : `  Platform.stdout_line (show single ++ " " ++ show mapped ++ " " ++ show repeated ++ " " ++ show checksum)`;
  return {
    "flick.toml": manifest,
    "src/App/Main.fl": `module App.Main exposing (main)

import Host
import Int
import List
import Option
import Platform

${inlineClasses}

${inlineTrans}

${body}

arg_int : List String -> Int -> Int -> Int
let arg_int args index fallback =
  Option.with_default fallback (Option.bind Int.parse (List.get index args))

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let args = Platform.args ()
  let iterations = arg_int args 0 ${iterations}
  let base = arg_int args 1 ${DEFAULT_SUBTOTAL}
  let fee = arg_int args 2 ${DEFAULT_FEE}
  let single = run_subtotal base fee
  let mapped = run_mapped base fee
  let repeated = run_repeats base fee
  let checksum = run_loop iterations base fee
${biasCheck}
`,
  };
}

/** Materializes a `{ relativePath: content }` map into a clean directory. */
export function writeProjectFiles(dir, files) {
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  for (const [rel, content] of Object.entries(files)) {
    const full = path.join(dir, rel);
    mkdirSync(path.dirname(full), { recursive: true });
    writeFileSync(full, content);
  }
  return dir;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const { values } = parseArgs({
    options: {
      out: { type: "string" },
      variant: { type: "string", default: "B" },
      depth: { type: "string", default: "2" },
      iterations: { type: "string", default: "20000" },
      repeats: { type: "string", default: "1" },
      "single-module": { type: "boolean", default: false },
      wasm: { type: "boolean", default: false },
      "solver-case": { type: "string" },
    },
  });
  if (!values.out) {
    console.error(
      "usage: generate.mjs --out <dir> [--variant A|B|C|D] [--depth N] [--iterations N] [--repeats N] [--single-module] [--wasm] [--solver-case pass|missing|overlap_quant|overlap_global]",
    );
    process.exit(2);
  }
  const depth = Number(values.depth);
  const repeats = Number(values.repeats);
  const importedClasses = !values["single-module"];
  const files = values["solver-case"]
    ? generateSolverProject({ kind: values["solver-case"], depth, repeats, importedClasses }).files
    : generateRuntimeProject({
        variant: values.variant,
        depth,
        iterations: Number(values.iterations),
        repeats,
        importedClasses,
        wasm: values.wasm,
      });
  writeProjectFiles(path.resolve(values.out), files);
  console.log(`wrote ${Object.keys(files).length} files to ${path.resolve(values.out)}`);
}
