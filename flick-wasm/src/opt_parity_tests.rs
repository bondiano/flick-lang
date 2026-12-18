//! Browser release parity checks for portable specialization passes (#809).
//!
//! Exercises `Session::emit("debug")` and `Session::emit("release")` (the same
//! `flick/js` component path the browser playground runs) on `options.fl`,
//! `pipes.fl`, the #815 Formula three-mode workload, #808 distinct closures,
//! and #805 UTF-16 boundary expressions.

use serde_json::Value;

use crate::Session;

fn emit_main_js(source: &str, profile: &str) -> String {
    let mut session = Session::new();
    let diags: Value = serde_json::from_str(&session.update(source)).expect("diagnostics JSON");
    assert_eq!(
        diags,
        serde_json::json!([]),
        "unexpected diagnostics: {diags}"
    );
    let emitted: Value = serde_json::from_str(&session.emit(profile)).expect("emit JSON");
    assert_eq!(emitted["diagnostics"], serde_json::json!([]), "{emitted}");
    emitted["files"]["Main.js"]
        .as_str()
        .unwrap_or_else(|| panic!("missing Main.js in {emitted}"))
        .to_owned()
}

#[test]
fn browser_release_folds_options_pipes_formula_utf16_and_closures_deterministically() {
    let options_src = include_str!("../../docs/src/playground/examples/options.fl");
    let options_rel_1 = emit_main_js(options_src, "release");
    let options_rel_2 = emit_main_js(options_src, "release");
    assert_eq!(
        options_rel_1, options_rel_2,
        "options.fl browser release determinism"
    );
    assert!(options_rel_1.contains("Ok 36"), "{options_rel_1}");
    assert!(
        options_rel_1.contains("an age is not negative"),
        "{options_rel_1}"
    );
    assert!(
        options_rel_1.contains("not a number: ada"),
        "{options_rel_1}"
    );

    let pipes_src = include_str!("../../docs/tour/basics/pipes.fl");
    let pipes_rel = emit_main_js(pipes_src, "release");
    assert!(pipes_rel.contains("\"15\""), "{pipes_rel}");
    assert!(pipes_rel.contains("\"27\""), "{pipes_rel}");

    let formula_src = "\
module Main exposing (price, closed_total, runtime_eval, utf16_closed, utf16_lone, utf16_runtime, closures_closed)

import String

type Formula = Input | Number Int | Add Formula Formula | Times Formula Formula

eval : Formula -> Int -> Int
let rec eval formula x =
  match formula with
  | Input -> x
  | Number n -> n
  | Add a b -> eval a x + eval b x
  | Times a b -> eval a x * eval b x

price : Int -> Int
let price x = eval (Add (Times Input (Number 3)) (Add (Number 2) (Number 5))) x

closed_total : Int
let closed_total = price 10

runtime_eval : Formula -> Int -> Int
let runtime_eval f x = eval f x

utf16_closed : (Int, Int, String, String)
let utf16_closed =
  let s = \"a😀b\"
  (String.length s, String.length (String.slice 1 2 s), String.slice 1 3 s, String.slice 0 2 s ++ String.slice 2 4 s)

utf16_lone : String
let utf16_lone = String.slice 1 2 \"a😀b\"

utf16_runtime : String -> (Int, String, Bool)
let utf16_runtime s =
  (String.length s, String.slice 1 3 s, String.contains \"😀\" s)

make_adder : Int -> Int -> Int
let make_adder n =
  let bias = n * 2
  fun x -> bias + x

closures_closed : (Int, Int)
let closures_closed =
  let f = make_adder 5
  let g = make_adder 20
  (f 1, g 1)
";
    let dbg_js = emit_main_js(formula_src, "debug");
    let rel_js = emit_main_js(formula_src, "release");
    assert!(
        !dbg_js.contains("export const closed_total = 37;"),
        "{dbg_js}"
    );
    assert!(
        rel_js.contains("export const closed_total = 37;"),
        "{rel_js}"
    );
    assert!(
        rel_js.contains("export const closures_closed = [11, 41];"),
        "{rel_js}"
    );
    assert!(
        rel_js.contains("export const utf16_closed = [4, 1, \"😀\", \"a😀b\"];"),
        "UTF-16 closed slice & rejoin must fold: {rel_js}"
    );
    assert!(
        rel_js.contains("export const utf16_lone") && rel_js.contains("slice"),
        "lone surrogate slice must stay residual (#805): {rel_js}"
    );
    assert!(
        rel_js.contains("export const runtime_eval"),
        "dynamic runtime_eval must remain callable: {rel_js}"
    );
    assert!(
        rel_js.contains("export const utf16_runtime"),
        "dynamic utf16_runtime must remain callable: {rel_js}"
    );
}
