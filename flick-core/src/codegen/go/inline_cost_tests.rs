//! Release boundary-cost inlining and code-size budget tests for Go and JS.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::iter;
use std::path::{Path, PathBuf};

use flick_backend_support::EffectBridge;
use flick_backend_support::opt::eval::{EvalConfig, ReviewedPrimitives};
use flick_backend_support::opt::{InlineCost, ModuleInlineStats, NoInlineCost, optimize_with_eval};
use flick_ir::{Expr, ExprKind, ItemKind, Module};

use super::{GO_MODULE_GROWTH_BUDGET_BYTES, GoInlineCost, Input, ModuleSizeReport, Output, go};
use crate::build::builtin_modules;
use crate::build::go::bindings;
use crate::codegen::{self, Known, Labels, Options};
use crate::ir::lang_items;
use crate::ir::tests::check_text;
use crate::opt;
use crate::types;

fn fn_block<'a>(src: &'a str, header_prefix: &str) -> &'a str {
    let start = src
        .find(header_prefix)
        .unwrap_or_else(|| panic!("missing `{header_prefix}` in:\n{src}"));
    let rest = &src[start..];
    let end = rest
        .find("\n}\n")
        .map_or(rest.len(), |idx| idx + "\n}\n".len());
    &rest[..end]
}

fn builtin_generic(owner: &str, name: &str) -> Option<opt::Generic> {
    let ir = builtin_modules().iter().find(|m| m.name == owner)?;
    let iface = types::builtins().iter().find(|i| i.module == owner)?;
    opt::names_only(ir, name, &|n| iface.exports_value(n))
}

fn builtin_arity(owner: &str, name: &str) -> Option<usize> {
    let ir = builtin_modules().iter().find(|m| m.name == owner)?;
    (ir.items.iter().filter_map(opt::arity)).find_map(|(n, a)| (n == name).then_some(a))
}

struct CompiledGoRelease {
    ir: Module,
    stats: ModuleInlineStats,
    output: Output,
    size_report: ModuleSizeReport,
}

fn compile_go_with_cost(mod_name: &str, src: &str, use_go_cost: bool) -> CompiledGoRelease {
    let (raw_ir, iface) = check_text(mod_name, src).expect("module typechecks and lowers");
    let mut ir = raw_ir.clone();
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let table = lang_items();
    let lang = Known::of(&table);
    let go_bindings = bindings();
    let is_builtin = |owner: &str| owner != mod_name;
    let all_modules: Vec<Module> = iter::once(raw_ir.clone())
        .chain(builtins.iter().copied().cloned())
        .collect();
    let primitives = ReviewedPrimitives::build(
        &all_modules,
        &is_builtin,
        &lang,
        &|module, foreign, prim| go_bindings.allows_primitive(module, foreign, prim),
    );
    let go_cost = GoInlineCost::new(&lang, &[&raw_ir], &builtins, go_bindings);
    let cost_ref: &dyn InlineCost = if use_go_cost { &go_cost } else { &NoInlineCost };
    let exported = |name: &str| iface.exports_value(name);
    let report = opt::optimize_with_cost(
        &mut ir,
        &[],
        &exported,
        &builtin_generic,
        &builtin_generic,
        &builtin_arity,
        &primitives,
        cost_ref,
    );
    let own = [&ir];
    let output = go(&Input {
        own: &own,
        builtins: &builtins,
        entry: &ir.name,
        suites: &[],
        test: false,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: go_bindings,
        lang: &lang,
    });
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    let mut stats_map = BTreeMap::new();
    stats_map.insert(ir.name.clone(), report.inline);
    let size_report = ModuleSizeReport::from_output(&output, &own, &stats_map);
    CompiledGoRelease {
        ir,
        stats: report.inline,
        output,
        size_report,
    }
}

fn main_go_file<'a>(out: &'a Output, suffix: &str) -> &'a str {
    out.files
        .iter()
        .find_map(|(path, src)| path.ends_with(suffix).then_some(src.as_str()))
        .unwrap_or_else(|| panic!("missing `{suffix}`"))
}

fn emit_js_release(ir: &Module, lang: &Known<'_>) -> String {
    let builtins: Vec<&str> = types::builtin_sources().iter().map(|(n, _)| *n).collect();
    let packages = BTreeMap::new();
    let workers = HashMap::new();
    let direct = HashSet::new();
    codegen::js(
        ir,
        &Options {
            builtins: &builtins,
            paths: None,
            packages: &packages,
            resolved: &[],
            typescript: None,
            release: true,
            workers: &workers,
            direct: &direct,
            labels: Labels::None,
            rt: true,
            effect_bridge: EffectBridge::Absent,
            lang,
            adapter_stubs: None,
            types: None,
            sync_calls: None,
        },
    )
    .code
}

#[test]
fn variant_release_total_eliminates_box_opt_int_and_option_with_default() {
    let variant_src = include_str!("../../../../tools/bench/variant.fl");
    let built = compile_go_with_cost("App.Main", variant_src, true);
    let main_go = main_go_file(&built.output, "m_App_Main.go");
    let total_fn = fn_block(main_go, "func F_App_Main__total(");

    assert!(
        !total_fn.contains("flickrt.BoxOptInt"),
        "total still boxes Option Int:\n{total_fn}"
    );
    assert!(
        !total_fn.contains("F_Option__with_default"),
        "total still calls F_Option__with_default:\n{total_fn}"
    );
    assert!(
        !total_fn.contains("flickrt.WithDefaultOpt"),
        "total still calls runtime WithDefaultOpt helper:\n{total_fn}"
    );
    assert!(
        !total_fn.contains("flickrt.AsInt"),
        "total still unboxes an erased Int:\n{total_fn}"
    );
    assert!(built.stats.calls_inlined >= 1, "{:?}", built.stats);
    let report_str = built.size_report.to_string();
    assert!(
        report_str.contains("App.Main:") && report_str.contains("boundary units saved"),
        "unexpected module size report:\n{report_str}"
    );

    let tree_src = include_str!("../../../../tools/bench/tree.fl");
    let tree_built = compile_go_with_cost("App.Main", tree_src, true);
    let tree_total = fn_block(
        main_go_file(&tree_built.output, "m_App_Main.go"),
        "func F_App_Main__total(",
    );
    assert!(
        !tree_total.contains("flickrt.BoxOptInt") && !tree_total.contains("F_Option__with_default"),
        "tree.fl total still crosses an erased Option boundary:\n{tree_total}"
    );

    let scan_src = include_str!("../../../../tools/bench/scan.fl");
    let scan_built = compile_go_with_cost("App.Main", scan_src, true);
    let by_places = fn_block(
        main_go_file(&scan_built.output, "m_App_Main.go"),
        "func F_App_Main__by_places(",
    );
    assert!(
        !by_places.contains("flickrt.BoxOptInt") && !by_places.contains("F_Option__with_default"),
        "scan.fl by_places still crosses an erased Option boundary:\n{by_places}"
    );
}

fn collect_option_calls<'a>(e: &'a Expr, out: &mut Vec<(&'a str, &'a Expr)>) {
    if let ExprKind::App { .. } = &e.kind {
        let mut cur = e;
        while let ExprKind::App { func, .. } = &cur.kind {
            cur = func;
        }
        let opt_name = match &cur.kind {
            ExprKind::Global { module, name, .. } if module == "Option" => Some(name.as_str()),
            ExprKind::Dicts(inner, _) => match &inner.kind {
                ExprKind::Global { module, name, .. } if module == "Option" => Some(name.as_str()),
                _ => None,
            },
            _ => None,
        };
        if let Some(name) = opt_name {
            out.push((name, e));
        }
    }
    e.each_child(&mut |c| collect_option_calls(c, out));
}

#[test]
fn option_release_typed_paths_keep_no_cheaper_inlined_option_calls() {
    let option_src = include_str!("../../../../tools/bench/option.fl");
    let built = compile_go_with_cost("App.Main", option_src, true);
    let main_go = main_go_file(&built.output, "m_App_Main.go");
    let one_fn = fn_block(main_go, "func F_App_Main__one(");

    assert!(
        !one_fn.contains("F_Option__"),
        "typed Option chain `one` still calls F_Option__*:\n{one_fn}"
    );
    assert!(
        !one_fn.contains("flickrt.BoxOpt"),
        "typed Option chain `one` still boxes Option:\n{one_fn}"
    );
    assert_eq!(
        built.stats.calls_declined_budget, 0,
        "unexpected budget decline in option.fl: {:?}",
        built.stats
    );

    for item in &built.ir.items {
        let ItemKind::Value {
            name: item_name,
            body,
            ..
        } = &item.kind
        else {
            continue;
        };
        let mut calls = Vec::new();
        collect_option_calls(body, &mut calls);
        for (opt_fn, call_expr) in calls {
            // Only list-traversing recursive functions (`reduce_compact`, `first_some_of`, `all`)
            // may remain; non-recursive Option combinators on typed paths are all inlined.
            assert!(
                matches!(opt_fn, "reduce_compact" | "first_some_of" | "all"),
                "unexpected residual non-recursive `Option.{opt_fn}` call in `App.Main.{item_name}`:\n{call_expr:?}"
            );
        }
    }
}

#[test]
fn opaque_alias_and_same_module_polymorphic_helpers_inline_without_boxing() {
    let src = r"module App.Main exposing (compute, main)

import Option
import Host
import Platform

opaque type alias Score = Int

fallback_pair : a -> Option a -> Option a -> (a, a)
let fallback_pair def x y =
  let a = match x with
    | Some v -> v
    | None -> def
  let b = match y with
    | Some v -> v
    | None -> def
  (a, b)

pick_sum : Score -> Option Score -> Option Score -> Score
let pick_sum def x y =
  let a = Option.with_default def x
  let b = match y with
    | Some v -> v
    | None -> def
  a + b

compute : Int -> Int
let compute n =
  let s1 : Option Score = if n > 0 then Some (n + 1) else None
  let s2 : Option Score = if n > 10 then Some (n * 2) else None
  pick_sum 0 s1 s2

bench_loop : Int -> Int -> Int
let bench_loop left acc =
  if left == 0 then acc else bench_loop (left - 1) (acc + compute left)

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let (x, y) = fallback_pair 5 (Some 10) None
  Platform.stdout_line (show (bench_loop 2000 (x + y)))
";
    let built = compile_go_with_cost("App.Main", src, true);
    let main_go = main_go_file(&built.output, "m_App_Main.go");
    let compute_fn = fn_block(main_go, "func F_App_Main__compute(");
    assert!(
        !compute_fn.contains("flickrt.BoxOptInt"),
        "opaque alias `Score = Int` still boxed Option:\n{compute_fn}"
    );
    assert!(
        !compute_fn.contains("F_Option__with_default"),
        "opaque alias `Score = Int` kept F_Option__with_default:\n{compute_fn}"
    );
    assert!(
        !compute_fn.contains("flickrt.Value"),
        "compute still mentions flickrt.Value:\n{compute_fn}"
    );
}

/// A callee that is small enough for the cost of a call, and saves none, is
/// still expanded where the call names its case.
#[test]
fn a_known_case_is_expanded_whatever_the_call_costs() {
    let src = "module App exposing (Cmd(..), main, mid, use_mid)

import Host
import Platform

type Cmd = | Add Int | Sub Int | Stop

mid : Int -> Cmd -> Int
let mid n cmd =
  match cmd with
  | Add k -> n + k * 2 + k
  | Sub k -> n - k * 3
  | Stop -> n

use_mid : Int -> Int -> Int
let use_mid a b = mid (a * b) (Add b)

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (use_mid 2 3))
";
    let built = compile_go_with_cost("App", src, true);
    let code = main_go_file(&built.output, "m_App.go");
    let used = fn_block(code, "func V_App__use_mid(");
    assert!(!used.contains("V_App__mid"), "{used}");
}

fn sorted_fl_paths(rel_dir: &str) -> Vec<PathBuf> {
    fn visit(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        for entry in entries.filter_map(Result::ok) {
            let p = entry.path();
            if p.is_dir() {
                // programs that the compiler has to refuse
                if !p.ends_with("negative") {
                    visit(&p, out);
                }
            } else if p.extension().is_some_and(|ext| ext == "fl") {
                out.push(p);
            }
        }
    }
    let mut paths = Vec::new();
    visit(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join(rel_dir),
        &mut paths,
    );
    paths.sort();
    paths
}

#[test]
fn js_release_output_is_byte_identical_across_corpus() {
    let benches: &[(&str, &str)] = &[
        (
            "variant",
            include_str!("../../../../tools/bench/variant.fl"),
        ),
        ("option", include_str!("../../../../tools/bench/option.fl")),
        ("scan", include_str!("../../../../tools/bench/scan.fl")),
        ("tree", include_str!("../../../../tools/bench/tree.fl")),
    ];
    let table = lang_items();
    let lang = Known::of(&table);
    let is_builtin = |owner: &str| types::builtin_sources().iter().any(|(n, _)| *n == owner);
    let eval_cfg = EvalConfig::default();
    let js_prims = ReviewedPrimitives::for_js(
        builtin_modules(),
        &is_builtin,
        &lang,
        false,
        EffectBridge::Absent,
        &|_, _| None,
    );
    let assert_same_js = |mod_name: &str, src: &str, label: &str| -> bool {
        let Ok((mut ir_legacy, iface)) = check_text(mod_name, src) else {
            return false;
        };
        let mut ir_cost = ir_legacy.clone();
        let exported = |name: &str| iface.exports_value(name);
        let _ = optimize_with_eval(
            &mut ir_legacy,
            &exported,
            &builtin_generic,
            &builtin_arity,
            &lang,
            &is_builtin,
            &eval_cfg,
            &js_prims,
        );
        let _ = opt::optimize_with_cost(
            &mut ir_cost,
            &[],
            &exported,
            &builtin_generic,
            &builtin_generic,
            &builtin_arity,
            &js_prims,
            &NoInlineCost,
        );
        assert_eq!(
            emit_js_release(&ir_legacy, &lang),
            emit_js_release(&ir_cost, &lang),
            "JS release output changed for `{label}`"
        );
        true
    };

    let mut checked = 0usize;
    for &(label, src) in benches {
        assert!(assert_same_js("App.Main", src, label));
        checked += 1;
    }
    for path in sorted_fl_paths("../tests/run").into_iter().take(60) {
        let src = fs::read_to_string(&path).expect("read test source");
        if assert_same_js("App.Main", &src, &path.display().to_string()) {
            checked += 1;
        }
    }
    assert!(checked >= 25, "checked={checked}");
}

#[test]
fn go_release_module_growth_stays_within_reported_budget_across_corpus() {
    let mut max_byte_growth = 0usize;
    let mut max_node_growth = 0u32;
    let mut modules_checked = 0usize;

    for path in sorted_fl_paths("../tools/bench") {
        let src = fs::read_to_string(&path).expect("read bench");
        let base = compile_go_with_cost("App.Main", &src, false);
        let with_cost = compile_go_with_cost("App.Main", &src, true);
        let before_bytes = base.size_report.modules[0].go_bytes;
        let entry = &with_cost.size_report.modules[0];
        let byte_growth = entry.go_bytes.saturating_sub(before_bytes);
        let stats = entry.inline_stats.expect("inline stats recorded");

        assert!(stats.inline_node_growth <= stats.max_module_growth);
        assert!(byte_growth <= with_cost.size_report.max_module_growth_bytes);
        max_byte_growth = max_byte_growth.max(byte_growth);
        max_node_growth = max_node_growth.max(stats.inline_node_growth);
        modules_checked += 1;
    }

    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let table = lang_items();
    let lang = Known::of(&table);
    for path in sorted_fl_paths("../tests/run").into_iter().take(60) {
        let src = fs::read_to_string(&path).expect("read run test");
        let Ok((ir_probe, _)) = check_text("App.Main", &src) else {
            continue;
        };
        let probe = go(&Input {
            own: &[&ir_probe],
            builtins: &builtins,
            entry: "App.Main",
            suites: &[],
            test: false,
            paths: &BTreeMap::new(),
            lines: &[],
            sources: &[],
            foreign: &BTreeMap::new(),
            bindings: bindings(),
            lang: &lang,
        });
        if !probe.diagnostics.is_empty() {
            continue;
        }
        let base = compile_go_with_cost("App.Main", &src, false);
        let with_cost = compile_go_with_cost("App.Main", &src, true);
        let entry = &with_cost.size_report.modules[0];
        let byte_growth = entry
            .go_bytes
            .saturating_sub(base.size_report.modules[0].go_bytes);
        let stats = entry.inline_stats.expect("inline stats recorded");
        assert!(stats.inline_node_growth <= stats.max_module_growth);
        assert!(byte_growth <= GO_MODULE_GROWTH_BUDGET_BYTES);
        max_byte_growth = max_byte_growth.max(byte_growth);
        max_node_growth = max_node_growth.max(stats.inline_node_growth);
        modules_checked += 1;
    }

    assert!(modules_checked >= 30, "checked={modules_checked}");
    assert!(max_node_growth <= 1_024);
    assert!(max_byte_growth <= GO_MODULE_GROWTH_BUDGET_BYTES);
}
