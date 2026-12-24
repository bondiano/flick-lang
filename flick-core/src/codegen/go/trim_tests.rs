//! Regression tests for trimmed Go headers, conditional `flickrt` imports,
//! omitted empty `init_<Module>()` functions, deferred unused-local guards,
//! and direct statement-level discards.

use std::collections::BTreeMap;

use super::{Input, Known, Module, app, bindings, build, builtin_modules, lang_items, lower_text};
use crate::codegen::go::go_module;

#[test]
fn hello_world_omits_unused_unit_guard_and_empty_module_init() {
    let out = build(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         main : Unit ->{Host.Console} Unit\n\
         let main () =\n  Platform.stdout_line \"Hello from Flick\"\n",
    );
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let (_, app_go) = out
        .files
        .iter()
        .find(|(name, _)| name.ends_with("m_App.go"))
        .expect("m_App.go");
    let expected = "\
package main

import \"flick.app/flickrt\"

func F_App__main(fb *flickrt.Fiber) flickrt.Value {
\treturn F_Platform__stdout_line(fb, \"Hello from Flick\")
}
";
    assert_eq!(app_go, expected);
    let (_, main_go) = out
        .files
        .iter()
        .find(|(name, _)| name == "main.go")
        .expect("main.go");
    assert!(!main_go.contains("init_App()"), "{main_go}");
}

#[test]
fn flickrt_free_module_omits_runtime_import() {
    let ir = lower_text(
        "Pure",
        "module Pure exposing (Id)\n\ntype alias Id = String\n",
    )
    .expect("lowers");
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let out = go_module(
        &Input {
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
        },
        "Pure",
    );
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    assert_eq!(out.files[0].1, "package main\n");
}

#[test]
fn trims_unused_local_guards_and_lowers_statement_discards_directly() {
    let go = app(r#"module App exposing (main)

import Host
import Platform

service Log =
  info : String ->{} Unit

type Token = Token Unit

make_token : Unit -> Token
let make_token () = Token ()

step : Bool -> Option String -> List Int ->{Log} String
let step flag opt xs =
  let msg = "ok"
  let dead = Log.info "dead"
  let mut write_only = 0
  write_only = 1
  let tok = make_token ()
  let matched = match tok with | Token () -> 1
  if flag then Log.info msg else ()
  match opt with
  | Some s -> Log.info s
  | None -> ()
  let _ = [for _ <- xs yield matched]
  let _size = List.length xs
  msg

main : Unit ->{Host.Console} Unit
let main () =
  provide (Layer.succeed Log { info = fun _ -> () }) {
    let out = step true (Some "hi") [1, 2]
    Platform.stdout_line out
  }
"#);
    // Read locals (`l_msg`, `l_matched`, `l_s`, `l_out`) emit no `_ = l_*` guard.
    assert!(!go.contains("_ = l_msg"), "{go}");
    assert!(!go.contains("_ = l_matched"), "{go}");
    assert!(!go.contains("_ = l_s"), "{go}");
    assert!(!go.contains("_ = l_out"), "{go}");
    // Dead immutable `let dead = Log.info "dead"` declares no `l_dead` and emits a direct call statement.
    assert!(!go.contains("l_dead"), "{go}");
    assert!(!go.contains("_ = flickrt.Perform1("), "{go}");
    assert!(go.contains("\tflickrt.Perform1(fb, K_App__"), "{go}");
    // Discarded `if flag then Log.info msg else ()` omits `else {}` and temp result vars.
    assert!(!go.contains("else {}"), "{go}");
    // Write-only mutable variable and zero-read 1-variant unit ADT scrutinee retain `_ = ...` so Go compiles.
    assert!(go.contains("_ = l_write_only"), "{go}");
    assert!(go.contains("_ = l_tok"), "{go}");
    // A conversion is no statement in Go, so an unread length has a target.
    assert!(go.contains("_ = int32(len(l_xs))"), "{go}");
    // Wildcard comprehension loop uses `for range l_xs` with no unused loop element variable.
    assert!(go.contains("for range l_xs {"), "{go}");
}

#[test]
fn discarded_record_spreads_keep_all_operand_effects_in_order() {
    let go = app(r#"module App exposing (main)

import Host
import Platform

source : String ->{Host.Console} { value : Int }
let source label =
  Platform.stdout_line label
  { value = 1 }

main : Unit ->{Host.Console} Unit
let main () =
  let unused = { ...source "left"; ...source "right" }
  ignore { ...source "third"; ...source "fourth" }
  Platform.stdout_line "done"
"#);
    assert!(!go.contains("l_unused"), "{go}");
    let mut previous = 0;
    for label in ["left", "right", "third", "fourth", "done"] {
        let literal = format!("\"{label}\"");
        assert_eq!(go.matches(&literal).count(), 1, "{go}");
        let position = go.find(&literal).expect("operand effect remains");
        assert!(position > previous, "{go}");
        previous = position;
    }
}

#[test]
fn explicit_unit_functions_take_only_the_execution_context() {
    let go = app("module App exposing (main)\n\n\
        import Host\nimport Platform\n\n\
        answer : Unit -> Int\nlet answer () = 42\n\
        apply : (Unit -> Int) -> Int\nlet apply f = f ()\n\
        main : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (answer () + apply answer))\n");
    assert!(go.contains("func F_App__main(fb *flickrt.Fiber)"), "{go}");
    assert!(go.contains("func F_App__answer(fb *flickrt.Fiber)"), "{go}");
    assert!(go.contains("F_App__answer(fb)"), "{go}");
}
