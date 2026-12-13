// Checkout workload and entrypoint Flick templates for Variants A, B, C, and D (#1982).
import { concreteLayers, nestCall, nestType, unwrapExpr } from "./templates.mjs";

export const VARIANT_LABELS = {
  A: "explicit",
  B: "quantified",
  C: "concrete",
  D: "dynamic",
};
export const DEFAULT_SUBTOTAL = 2500;
export const DEFAULT_FEE = 200;
export const CHECKSUM_MOD = 1_000_003;

function explicitConstraints(tVars) {
  const parts = [];
  for (const t of tVars) parts.push(`ExplicitTrans ${t}`);
  parts.push("Monad m");
  for (let i = tVars.length - 1; i >= 0; i--) {
    const suffix = tVars.slice(i);
    parts.push(`Monad (${nestType(suffix, "m")})`);
  }
  return parts.join(", ");
}

function quantConstraints(tVars) {
  return [...tVars.map((t) => `QuantTrans ${t}`), "Monad m"].join(", ");
}

export function checkoutBody({ variant, depth, repeats }) {
  const tVars = Array.from({ length: depth }, (_, i) => `t${i}`);
  const genericStack = nestType(tVars, "m");
  const primaryStack = nestType(concreteLayers(depth, "primary"), "Identity");
  const lines = [];

  lines.push(`unwrap_primary : ${primaryStack} Int -> Int`);
  lines.push(`let unwrap_primary action =`);
  lines.push(unwrapExpr("action", depth, "primary"));
  lines.push("");

  if (variant === "A") {
    const ctx = explicitConstraints(tVars);
    const lifted = nestCall("explicit_lift", depth, "action");
    for (let r = 0; r < repeats; r++) {
      const suffix = r === 0 ? "" : `_${r}`;
      lines.push(`add_shipping${suffix} : (${ctx}) => Int -> (m Int)^c -> (${genericStack} Int)^c`);
      lines.push(`let add_shipping${suffix} fee action = do {`);
      lines.push(`  subtotal <- ${lifted}`);
      lines.push(`  pure (subtotal + fee)`);
      lines.push(`}`);
      lines.push("");
      lines.push(`add_shipping_mapped${suffix} : (${ctx}) => Int -> (m Int)^c -> (${genericStack} Int)^c`);
      lines.push(`let add_shipping_mapped${suffix} fee action = map (+ fee) (${lifted})`);
      lines.push("");
    }
    lines.push(`run_subtotal : Int -> Int -> Int`);
    lines.push(`let run_subtotal base fee =`);
    lines.push(`  let action : ${primaryStack} Int = add_shipping fee (pure base)`);
    lines.push(`  unwrap_primary action`);
    lines.push("");
    lines.push(`run_mapped : Int -> Int -> Int`);
    lines.push(`let run_mapped base fee =`);
    lines.push(`  let action : ${primaryStack} Int = add_shipping_mapped fee (pure base)`);
    lines.push(`  unwrap_primary action`);
    lines.push("");
    const repeatTerms = Array.from({ length: repeats }, (_, r) => {
      const suffix = r === 0 ? "" : `_${r}`;
      return `  let v${r} : ${primaryStack} Int = add_shipping${suffix} fee (pure base)`;
    });
    const repeatSum = Array.from({ length: repeats }, (_, r) => `unwrap_primary v${r}`).join(" + ");
    lines.push(`run_repeats : Int -> Int -> Int`);
    lines.push(`let run_repeats base fee =`);
    lines.push(...repeatTerms);
    lines.push(`  ${repeatSum}`);
    lines.push("");
    lines.push(`run_loop : Int -> Int -> Int -> Int`);
    lines.push(`let run_loop iterations base fee =`);
    lines.push(`  go : Int -> Int -> Int`);
    lines.push(`  let rec go i acc =`);
    lines.push(`    if i >= iterations then`);
    lines.push(`      acc`);
    lines.push(`    else`);
    lines.push(`      let out = run_subtotal (base + i % 17) (fee + i % 5)`);
    lines.push(`      go (i + 1) ((acc * 31 + out) % ${CHECKSUM_MOD})`);
    lines.push(`  go 0 0`);
  } else if (variant === "B") {
    const ctx = quantConstraints(tVars);
    const lifted = nestCall("quant_lift", depth, "action");
    for (let r = 0; r < repeats; r++) {
      const suffix = r === 0 ? "" : `_${r}`;
      lines.push(`add_shipping${suffix} : (${ctx}) => Int -> (m Int)^c -> (${genericStack} Int)^c`);
      lines.push(`let add_shipping${suffix} fee action = do {`);
      lines.push(`  subtotal <- ${lifted}`);
      lines.push(`  pure (subtotal + fee)`);
      lines.push(`}`);
      lines.push("");
      lines.push(`add_shipping_mapped${suffix} : (${ctx}) => Int -> (m Int)^c -> (${genericStack} Int)^c`);
      lines.push(`let add_shipping_mapped${suffix} fee action = map (+ fee) (${lifted})`);
      lines.push("");
    }
    lines.push(`run_subtotal : Int -> Int -> Int`);
    lines.push(`let run_subtotal base fee =`);
    lines.push(`  let action : ${primaryStack} Int = add_shipping fee (pure base)`);
    lines.push(`  unwrap_primary action`);
    lines.push("");
    lines.push(`run_mapped : Int -> Int -> Int`);
    lines.push(`let run_mapped base fee =`);
    lines.push(`  let action : ${primaryStack} Int = add_shipping_mapped fee (pure base)`);
    lines.push(`  unwrap_primary action`);
    lines.push("");
    const repeatTerms = Array.from({ length: repeats }, (_, r) => {
      const suffix = r === 0 ? "" : `_${r}`;
      return `  let v${r} : ${primaryStack} Int = add_shipping${suffix} fee (pure base)`;
    });
    const repeatSum = Array.from({ length: repeats }, (_, r) => `unwrap_primary v${r}`).join(" + ");
    lines.push(`run_repeats : Int -> Int -> Int`);
    lines.push(`let run_repeats base fee =`);
    lines.push(...repeatTerms);
    lines.push(`  ${repeatSum}`);
    lines.push("");
    lines.push(`run_loop : Int -> Int -> Int -> Int`);
    lines.push(`let run_loop iterations base fee =`);
    lines.push(`  go : Int -> Int -> Int`);
    lines.push(`  let rec go i acc =`);
    lines.push(`    if i >= iterations then`);
    lines.push(`      acc`);
    lines.push(`    else`);
    lines.push(`      let out = run_subtotal (base + i % 17) (fee + i % 5)`);
    lines.push(`      go (i + 1) ((acc * 31 + out) % ${CHECKSUM_MOD})`);
    lines.push(`  go 0 0`);
  } else if (variant === "C") {
    const lifted = nestCall("explicit_lift", depth, "action");
    for (let r = 0; r < repeats; r++) {
      const suffix = r === 0 ? "" : `_${r}`;
      lines.push(`add_shipping${suffix} : Int -> Identity Int -> ${primaryStack} Int`);
      lines.push(`let add_shipping${suffix} fee action = do {`);
      lines.push(`  subtotal <- ${lifted}`);
      lines.push(`  pure (subtotal + fee)`);
      lines.push(`}`);
      lines.push("");
      lines.push(`add_shipping_mapped${suffix} : Int -> Identity Int -> ${primaryStack} Int`);
      lines.push(`let add_shipping_mapped${suffix} fee action = map (+ fee) (${lifted})`);
      lines.push("");
    }
    lines.push(`run_subtotal : Int -> Int -> Int`);
    lines.push(`let run_subtotal base fee = unwrap_primary (add_shipping fee (pure base))`);
    lines.push("");
    lines.push(`run_mapped : Int -> Int -> Int`);
    lines.push(`let run_mapped base fee = unwrap_primary (add_shipping_mapped fee (pure base))`);
    lines.push("");
    const repeatSum = Array.from({ length: repeats }, (_, r) => {
      const suffix = r === 0 ? "" : `_${r}`;
      return `unwrap_primary (add_shipping${suffix} fee (pure base))`;
    }).join(" + ");
    lines.push(`run_repeats : Int -> Int -> Int`);
    lines.push(`let run_repeats base fee = ${repeatSum}`);
    lines.push("");
    lines.push(`run_loop : Int -> Int -> Int -> Int`);
    lines.push(`let run_loop iterations base fee =`);
    lines.push(`  go : Int -> Int -> Int`);
    lines.push(`  let rec go i acc =`);
    lines.push(`    if i >= iterations then`);
    lines.push(`      acc`);
    lines.push(`    else`);
    lines.push(`      let out = run_subtotal (base + i % 17) (fee + i % 5)`);
    lines.push(`      go (i + 1) ((acc * 31 + out) % ${CHECKSUM_MOD})`);
    lines.push(`  go 0 0`);
  } else if (variant === "D") {
    const altStack = nestType(concreteLayers(depth, "alt"), "Identity");
    const biasStack = nestType(concreteLayers(depth, "bias"), "Identity");
    const ctx = quantConstraints(tVars);
    const quantOnly = tVars.map((t) => `QuantTrans ${t}`).join(", ");
    const genericIdStack = nestType(tVars, "Identity");
    const lifted = nestCall("quant_lift", depth, "action");

    lines.push(`unwrap_alt : ${altStack} Int -> Int`);
    lines.push(`let unwrap_alt action =`);
    lines.push(unwrapExpr("action", depth, "alt"));
    lines.push("");
    lines.push(`unwrap_bias : ${biasStack} Int -> Int`);
    lines.push(`let unwrap_bias action =`);
    lines.push(unwrapExpr("action", depth, "bias"));
    lines.push("");
    lines.push(`type DynStack =`);
    lines.push(`  | (${quantOnly}) => DynStack (${genericIdStack} Int -> Int) : DynStack`);
    lines.push("");
    for (let r = 0; r < repeats; r++) {
      const suffix = r === 0 ? "" : `_${r}`;
      lines.push(`add_shipping${suffix} : (${ctx}) => Int -> (m Int)^c -> (${genericStack} Int)^c`);
      lines.push(`let add_shipping${suffix} fee action = do {`);
      lines.push(`  subtotal <- ${lifted}`);
      lines.push(`  pure (subtotal + fee)`);
      lines.push(`}`);
      lines.push("");
      lines.push(`add_shipping_mapped${suffix} : (${ctx}) => Int -> (m Int)^c -> (${genericStack} Int)^c`);
      lines.push(`let add_shipping_mapped${suffix} fee action = map (+ fee) (${lifted})`);
      lines.push("");
    }
    lines.push(`stack_primary : DynStack`);
    lines.push(`let stack_primary = DynStack unwrap_primary`);
    lines.push("");
    lines.push(`stack_alt : DynStack`);
    lines.push(`let stack_alt = DynStack unwrap_alt`);
    lines.push("");
    lines.push(`stack_bias : DynStack`);
    lines.push(`let stack_bias = DynStack unwrap_bias`);
    lines.push("");
    lines.push(`run_dyn_subtotal : DynStack -> Int -> Int -> Int`);
    lines.push(`let run_dyn_subtotal stack base fee =`);
    lines.push(`  match stack with`);
    lines.push(`  | DynStack unwrap -> unwrap (add_shipping fee (pure base))`);
    lines.push("");
    lines.push(`run_dyn_mapped : DynStack -> Int -> Int -> Int`);
    lines.push(`let run_dyn_mapped stack base fee =`);
    lines.push(`  match stack with`);
    lines.push(`  | DynStack unwrap -> unwrap (add_shipping_mapped fee (pure base))`);
    lines.push("");
    lines.push(`run_subtotal : Int -> Int -> Int`);
    lines.push(`let run_subtotal base fee = run_dyn_subtotal stack_primary base fee`);
    lines.push("");
    lines.push(`run_mapped : Int -> Int -> Int`);
    lines.push(`let run_mapped base fee = run_dyn_mapped stack_primary base fee`);
    lines.push("");
    lines.push(`run_dyn_bias : Int -> Int -> Int`);
    lines.push(`let run_dyn_bias base fee = run_dyn_subtotal stack_bias base fee`);
    lines.push("");
    const repeatSum = Array.from({ length: repeats }, (_, r) => {
      const suffix = r === 0 ? "" : `_${r}`;
      return `unwrap (add_shipping${suffix} fee (pure base))`;
    }).join(" + ");
    lines.push(`run_repeats : Int -> Int -> Int`);
    lines.push(`let run_repeats base fee =`);
    lines.push(`  match stack_primary with`);
    lines.push(`  | DynStack unwrap -> ${repeatSum}`);
    lines.push("");
    lines.push(`run_loop : Int -> Int -> Int -> Int`);
    lines.push(`let run_loop iterations base fee =`);
    lines.push(`  go : Int -> Int -> Int`);
    lines.push(`  let rec go i acc =`);
    lines.push(`    if i >= iterations then`);
    lines.push(`      acc`);
    lines.push(`    else`);
    lines.push(`      let chosen = if i % 2 == 0 then stack_primary else stack_alt`);
    lines.push(`      let out = run_dyn_subtotal chosen (base + i % 17) (fee + i % 5)`);
    lines.push(`      go (i + 1) ((acc * 31 + out) % ${CHECKSUM_MOD})`);
    lines.push(`  go 0 0`);
  } else {
    throw new Error(`unknown variant: ${variant}`);
  }

  return lines.join("\n");
}

export function checkoutModuleSource({ variant, depth, repeats }) {
  const extraExport = variant === "D" ? ", run_dyn_bias" : "";
  const classImport =
    variant === "A" || variant === "C" ? "ExplicitTrans(..)" : "QuantTrans(..)";
  const extraTrans =
    variant === "D"
      ? ",\n  TagReaderT(..),\n  run_tag_reader,\n  TagExceptT(..),\n  run_tag_except,\n  TallyT(..),\n  run_tally,"
      : ",";
  return `// Variant ${variant} (${VARIANT_LABELS[variant]}) checkout workload at depth ${depth} (repeats=${repeats}).
module Bench.Checkout exposing (run_subtotal, run_mapped, run_repeats, run_loop${extraExport})

import Bench.Classes exposing (${classImport})
import Bench.Trans exposing (
  Identity(..),
  run_id,
  ReaderT(..),
  run_reader,
  ExceptT(..),
  run_except${extraTrans}
)

${checkoutBody({ variant, depth, repeats })}
`;
}

export function mainModuleSource({ variant, iterations, importedClasses }) {
  const imports = importedClasses
    ? `import Bench.Checkout exposing (run_subtotal, run_mapped, run_repeats, run_loop${variant === "D" ? ", run_dyn_bias" : ""})`
    : "";
  const biasCheck =
    variant === "D"
      ? `  let bias = run_dyn_bias base fee\n  if bias != base + fee + 1 then\n    Platform.stdout_line ("BIAS_MISMATCH " ++ show bias)\n  else\n    Platform.stdout_line (show single ++ " " ++ show mapped ++ " " ++ show repeated ++ " " ++ show checksum)`
      : `  Platform.stdout_line (show single ++ " " ++ show mapped ++ " " ++ show repeated ++ " " ++ show checksum)`;
  return `module App.Main exposing (main)

import Host
import Int
import List
import Option
import Platform
${imports}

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
`;
}

export function wasmEntryModuleSource({ variant, importedClasses }) {
  const imports = importedClasses
    ? `import Bench.Checkout exposing (run_subtotal, run_mapped, run_repeats, run_loop${variant === "D" ? ", run_dyn_bias" : ""})`
    : "";
  const extraExport =
    variant === "D"
      ? `\n@export "run_dyn_bias"\nexport_dyn_bias : Int -> Int -> Int\nlet export_dyn_bias base fee = run_dyn_bias base fee\n`
      : "";
  return `module App.WasmEntry exposing (main, export_subtotal, export_mapped, export_repeats, export_loop${variant === "D" ? ", export_dyn_bias" : ""})
${imports}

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
`;
}
