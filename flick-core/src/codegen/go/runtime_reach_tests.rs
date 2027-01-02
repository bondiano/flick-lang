use std::collections::BTreeMap;

use super::specialize_tests::{build_go_program, run_emitted_go};
use super::{Input, PACKAGES, RUNTIME, go_release, reachable_runtime};
use crate::build::{Artifact, builtin_modules, go::bindings};
use crate::codegen::Known;
use crate::ir::tests::lower_text;
use crate::ir::{Module, lang_items};

fn names_of(files: &[(&'static str, &'static str)]) -> Vec<&'static str> {
    files.iter().map(|&(name, _)| name).collect()
}

fn flickrt_names(artifacts: &[Artifact]) -> Vec<&str> {
    artifacts
        .iter()
        .filter_map(|a| a.path.split("/flickrt/").nth(1))
        .collect()
}

fn artifact_contents<'a>(artifacts: &'a [Artifact], suffix: &str) -> &'a str {
    artifacts
        .iter()
        .find_map(|a| a.path.ends_with(suffix).then_some(a.contents.as_str()))
        .unwrap_or_else(|| {
            let paths: Vec<_> = artifacts.iter().map(|a| a.path.as_str()).collect();
            panic!("missing `{suffix}` in {paths:?}")
        })
}

fn assert_no_heavy_runtime_files(label: &str, reached: &[&str], forbid_bigint: bool) {
    for &file in reached {
        let forbidden = (forbid_bigint && file.starts_with("bigint"))
            || file == "decimal.go"
            || file == "regexp.go"
            || file.starts_with("datetime")
            || file.starts_with("graph")
            || file == "schema.go";
        assert!(
            !forbidden,
            "{label} unexpectedly reached {file} ({} files total): {reached:?}",
            reached.len()
        );
    }
}

#[test]
fn minimal_console_program_carries_only_core_runtime_files() {
    let code = vec![
        (
            "main.go".to_owned(),
            "package main\n\nimport \"flick.app/flickrt\"\n\nfunc main() {\n\tflickrt.Main(f_App_Main_main)\n}\n"
                .to_owned(),
        ),
        (
            "m_App_Main.go".to_owned(),
            concat!(
                "package main\n\nimport \"flick.app/flickrt\"\n\n",
                "var op_stdout = flickrt.NewOp(\"Host.Console\", \"stdout_line\")\n\n",
                "func f_App_Main_main(fb *flickrt.Fiber) flickrt.Value {\n",
                "\t_ = flickrt.Perform1(fb, op_stdout, \"ok\")\n",
                "\treturn flickrt.Unit\n",
                "}\n",
            )
            .to_owned(),
        ),
    ];
    let reached = names_of(&reachable_runtime(&code, &[]));
    assert!(
        reached.len() <= 25,
        "minimal console program reached {} of {} runtime files: {reached:?}",
        reached.len(),
        RUNTIME.len()
    );
    for required in [
        "value.go",
        "platform.go",
        "fiber.go",
        "service.go",
        "trace.go",
    ] {
        assert!(reached.contains(&required), "missing core file {required}");
    }
    for excluded in [
        "http.go",
        "http_client.go",
        "crypto.go",
        "regexp.go",
        "sql.go",
        "datetime.go",
        "datetime_intl.go",
        "json.go",
        "bigint_ops.go",
        "clock.go",
        "random.go",
        "process_run.go",
        "testing.go",
        "testclock.go",
        "metric.go",
        "tracer.go",
        "arena.go",
        "arena_placed.go",
        "buffer_pool.go",
    ] {
        assert!(
            !reached.contains(&excluded),
            "minimal console program unexpectedly included {excluded}: {reached:?}"
        );
    }
}

#[test]
fn host_services_and_bigint_imports_seed_their_runtime_providers() {
    let clock_code = vec![(
        "m_App.go".to_owned(),
        "package main\n\nimport \"flick.app/flickrt\"\n\nvar op = flickrt.NewOp(\"Host.Clock\", \"current_time_millis\")\n"
            .to_owned(),
    )];
    assert!(names_of(&reachable_runtime(&clock_code, &[])).contains(&"clock.go"));

    let random_code = vec![(
        "m_App.go".to_owned(),
        "package main\n\nimport \"flick.app/flickrt\"\n\nvar op = flickrt.NewOp(\"Host.Random\", \"next\")\n"
            .to_owned(),
    )];
    assert!(names_of(&reachable_runtime(&random_code, &[])).contains(&"random.go"));

    let process_code = vec![(
        "m_App.go".to_owned(),
        "package main\n\nimport \"flick.app/flickrt\"\n\nvar op = flickrt.NewOp(\"Host.Process\", \"spawn\")\n"
            .to_owned(),
    )];
    let proc_reached = names_of(&reachable_runtime(&process_code, &[]));
    assert!(proc_reached.contains(&"process_run.go"));
    assert!(proc_reached.contains(&"process_posix.go"));
    assert!(proc_reached.contains(&"process_windows.go"));

    let big_code = vec![(
        "ffi_big.go".to_owned(),
        "package main\n\nimport (\n\t\"flick.app/flickrt\"\n\t\"math/big\"\n)\n\nfunc makeBig() flickrt.Value { return big.NewInt(1) }\n"
            .to_owned(),
    )];
    assert!(names_of(&reachable_runtime(&big_code, &[])).contains(&"bigint_ops.go"));
}

#[test]
fn optional_packages_and_dot_imports_include_their_runtime_dependencies() {
    let pg = PACKAGES
        .iter()
        .find(|p| p.name == "flickpg")
        .expect("flickpg package");
    let reached = names_of(&reachable_runtime(&[], &[pg]));
    assert!(reached.contains(&"sql_db.go"));

    let dot_code = vec![(
        "ffi_dot.go".to_owned(),
        "package main\n\nimport . \"flick.app/flickrt\"\n\nvar _ Value = Unit\n".to_owned(),
    )];
    assert_eq!(reachable_runtime(&dot_code, &[]).len(), RUNTIME.len());
}

#[test]
fn scalar_int_and_float_helpers_do_not_reach_bigint_decimal_regexp_datetime_graph_or_schema() {
    let scalar_code = vec![(
        "m_App.go".to_owned(),
        concat!(
            "package main\n\nimport \"flick.app/flickrt\"\n\n",
            "func f(s string, n int32) float64 {\n",
            "\tp := flickrt.IntParse(s)\n",
            "\tif p.Ok { return flickrt.FloatFloor(flickrt.IntToFloat(p.Val)) }\n",
            "\treturn flickrt.FloatFloor(flickrt.IntToFloat(n))\n",
            "}\n",
        )
        .to_owned(),
    )];
    let reached = names_of(&reachable_runtime(&scalar_code, &[]));
    assert!(reached.contains(&"numbers.go"), "{reached:?}");
    assert_no_heavy_runtime_files("IntParse/IntToFloat/FloatFloor", &reached, true);

    let src = r#"module App.Main exposing (main)

import Float
import Host
import Int
import Option
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let parsed = Option.with_default 0 (Int.parse "  -42\u{00a0}")
  let f = Float.floor (Int.to_float parsed + 0.75)
  Platform.stdout_line (show (parsed, f))
"#;
    let (artifacts, diags) = build_go_program(src, true);
    assert!(diags.is_empty(), "{diags:?}");
    let reached = flickrt_names(&artifacts);
    assert!(reached.contains(&"numbers.go"), "{reached:?}");
    assert_no_heavy_runtime_files("release Int.parse/Int.to_float/Float.floor", &reached, true);
    let main_go = artifact_contents(&artifacts, "go/main/main.go");
    assert!(
        !main_go.contains("Init_Instances__item_"),
        "expected devirtualized primitive instances to omit init calls:\n{main_go}"
    );
}

#[test]
fn bigint_operations_do_not_reach_decimal_or_datetime() {
    let src = r#"module App.Main exposing (main)

import BigInt
import Host
import Option
import Platform
import Std.Base exposing (into)

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let a : BigInt = into 12345
  let b = Option.with_default 0n (BigInt.parse " 67890 ")
  let c = Option.with_default 0n (BigInt.from_number 42.0)
  let d = Option.with_default 0n (BigInt.from_string "0xff")
  let sum = (a * b + c + d) % 1000003n
  let q = match BigInt.divide sum 7n with | Ok v -> v | Err _ -> 0n
  Platform.stdout_line (BigInt.to_string q ++ " " ++ show (BigInt.to_number q))
"#;
    let (artifacts, diags) = build_go_program(src, true);
    assert!(diags.is_empty(), "{diags:?}");
    let reached = flickrt_names(&artifacts);
    assert!(reached.contains(&"bigint.go"), "{reached:?}");
    assert!(reached.contains(&"bigint_ops.go"), "{reached:?}");
    assert_no_heavy_runtime_files("release BigInt operations", &reached, false);
}

#[test]
fn calls_benchmark_omits_heavy_runtime_files_and_dead_instance_initializers() {
    let calls_src = include_str!("../../../../tools/bench/calls.fl");
    let (artifacts, diags) = build_go_program(calls_src, true);
    assert!(diags.is_empty(), "{diags:?}");

    let reached = flickrt_names(&artifacts);
    assert!(reached.contains(&"numbers.go"), "{reached:?}");
    assert_no_heavy_runtime_files("tools/bench/calls.fl", &reached, true);

    let main_go = artifact_contents(&artifacts, "go/main/main.go");
    assert!(
        !main_go.contains("Init_Instances__item_"),
        "tools/bench/calls.fl should emit zero dead Init_Instances__item_* calls:\n{main_go}"
    );
    let instances_go = artifact_contents(&artifacts, "go/main/m_Instances.go");
    assert!(
        !instances_go.contains("var I_Instances__Show_x20_Int")
            && !instances_go.contains("var I_Instances__Show_x20_Float")
            && !instances_go.contains("Init_Instances__item_"),
        "devirtualized Show Int/Float dictionaries should be omitted:\n{instances_go}"
    );
}

#[test]
fn list_option_and_string_scan_do_not_reach_heavy_runtime_files() {
    let src = r#"module App.Main exposing (main)

import Host
import List
import Option
import Platform
import String

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let xs = List.sort (List.map (fun i -> (i * 17) % 13) (List.range 0 20))
  let opt = List.find (> 5) xs
  let text = "12345" ++ show (Option.with_default 0 opt)
  let ok = List.all (_1 >= "0" && _1 <= "9") (String.chars text)
  Platform.stdout_line (show (List.length xs, ok))
"#;
    let (artifacts, diags) = build_go_program(src, true);
    assert!(diags.is_empty(), "{diags:?}");
    let reached = flickrt_names(&artifacts);
    assert_no_heavy_runtime_files("release list/option/string scan", &reached, true);
    let main_go = artifact_contents(&artifacts, "go/main/main.go");
    assert!(
        !main_go.contains("Init_Instances__item_"),
        "devirtualized list/option/string instances should omit init calls:\n{main_go}"
    );
}

#[test]
fn release_instance_pruning_keeps_referenced_dictionaries_and_computed_methods() {
    let src = r#"module App.Main exposing (main)

import Host
import Platform

fib : Int -> Int
let fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)

class Counter a =
  step : a -> Int

type Tick = Tick

instance Counter Tick =
  let step =
    let base = fib 12
    fun _ -> base

type Witness =
  | Ord a => Witness a a : Witness

cmp_witness : Witness -> Ordering
let cmp_witness w =
  match w with
  | Witness a b -> compare a b

eq_witness : Witness -> Bool
let eq_witness w =
  match w with
  | Witness a b -> a == b

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let w = Witness (fib 5) (fib 6)
  let ord_out = show (cmp_witness w)
  let eq_out = show (eq_witness w)
  let comp_out = show (step Tick)
  Platform.stdout_line (ord_out ++ " " ++ eq_out ++ " " ++ comp_out)
"#;
    let (artifacts, diags) = build_go_program(src, true);
    assert!(diags.is_empty(), "{diags:?}");

    let main_go = artifact_contents(&artifacts, "go/main/main.go");
    // `Ord Int` is packed in an existential `Witness` (and its superclass `Eq Int` is
    // read via `eq_witness`), and `Counter Tick` has a computed (non-lambda) method `step`
    // whose package variable is initialized by its instance initializer.
    assert!(
        main_go.contains("Init_Instances__item_"),
        "live Ord/Eq Int dictionaries must retain init calls:\n{main_go}"
    );
    let instances_go = artifact_contents(&artifacts, "go/main/m_Instances.go");
    assert!(
        instances_go.contains("var I_Instances__Ord_x20_Int")
            && instances_go.contains("var I_Instances__Eq_x20_Int"),
        "live Ord Int and its superclass Eq Int must both be emitted:\n{instances_go}"
    );
    let stdout = run_emitted_go(&artifacts);
    assert_eq!(stdout.trim(), "LT false 144");

    // Also verify `go_release` directly on lowered IR (before release optimizer method
    // lifting) never prunes a zero-context `ItemKind::Instance` whose method is computed.
    let direct_src = "module App exposing (main)

import Host
import Platform

fib : Int -> Int
let fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)

class Counter a =
  step : a -> Int

type Tick = Tick

instance Counter Tick =
  let step =
    let base = fib 12
    fun _ -> base

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show (step Tick))
";
    let ir = lower_text("App", direct_src).expect("lowers");
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let out = go_release(&Input {
        own: &[&ir],
        builtins: &builtins,
        entry: &ir.name,
        suites: &[],
        test: false,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: bindings(),
        lang: &Known::of(&lang_items()),
    });
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let app_go = out
        .files
        .iter()
        .find_map(|(name, go)| name.ends_with("m_App.go").then_some(go.as_str()))
        .expect("m_App.go");
    assert!(
        app_go.contains("var I_App__Counter_x20_Tick") && app_go.contains("Init_App__item_"),
        "computed-method instance initializer must not be pruned:\n{app_go}"
    );
    let direct_main_go = out
        .files
        .iter()
        .find_map(|(name, go)| (name == "main.go").then_some(go.as_str()))
        .expect("main.go");
    assert!(
        direct_main_go.contains("Init_App__item_"),
        "computed-method instance init call must remain in main.go:\n{direct_main_go}"
    );
    assert!(
        !direct_main_go.contains("Init_Instances__item_"),
        "devirtualized Show Int should still be pruned in main.go:\n{direct_main_go}"
    );
}
