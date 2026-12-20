//! The Go of a `match` through its decision graph: the arms of one
//! constructor test it once, multi-case dispatches lower to Go `switch` and
//! `switch x := s.(type)`, an arm reached from several branches is written
//! once, and a match whose graph would be too big tries its arms one by one.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::{env, fs, process};

use super::RUNTIME;
use super::go_mod;
use super::tests::{app, build, run_fixture};

const SHAPE: &str = "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
     type Shape =\n  | Dot\n  | Line Int\n  | Pair Shape Shape\n\n";

fn run_go(tag: &str, src: &str) -> (String, String) {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let out = build(src);
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let app_go = out
        .files
        .iter()
        .find(|(name, _)| name.ends_with("m_App.go"))
        .map(|(_, content)| content.clone())
        .expect("m_App.go");
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-decide-{tag}-{}-{id}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("flickrt")).expect("mkdir flickrt");
    fs::write(dir.join("go.mod"), go_mod(&[])).expect("write go.mod");
    for (rel, contents) in &out.files {
        let dest = dir.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).expect("mkdir parent");
        }
        fs::write(dest, contents).expect("write go");
    }
    for (rel, contents) in RUNTIME {
        let dest = dir.join("flickrt").join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).expect("mkdir rt parent");
        }
        fs::write(dest, contents).expect("write rt");
    }
    let res = run_fixture(&dir, &[("CGO_ENABLED", "0")]);
    let stdout = String::from_utf8_lossy(&res.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&res.stderr).into_owned();
    let _ = fs::remove_dir_all(&dir);
    assert!(
        res.status.success(),
        "Go fixture `{tag}` failed:\nstdout:\n{stdout}\nstderr:\n{stderr}\n=== m_App.go ===\n{app_go}"
    );
    (app_go, stdout)
}

#[test]
fn the_arms_of_one_constructor_test_it_once() {
    let go = app(&format!(
        "{SHAPE}name : Shape -> String\nlet name s =\n  match s with\n  \
         | Pair Dot _ -> \"dot first\"\n  | Pair (Line n) _ -> show n\n  \
         | Pair (Pair _ _) Dot -> \"nested\"\n  | _ -> \"other\"\n\n\
         main : Unit ->{{Host.Console; AppError}} Unit\nlet main () = Platform.stdout_line (name Dot)\n"
    ));
    // one test of `Pair` for its three arms, then a tag switch on its first field
    assert_eq!(go.matches("(l_s.tag == 2)").count(), 1, "{go}");
    assert_eq!(go.matches("switch l_s.f0.tag {").count(), 1, "{go}");
    assert_eq!(go.matches("case 1:").count(), 1, "{go}");
    // the catch-all is written once: the tests that fail fall to it
    assert_eq!(go.matches("return \"other\"").count(), 1, "{go}");
    assert!(!go.contains("goto arm_"), "{go}");
}

#[test]
fn a_match_too_big_for_a_graph_tries_its_arms_in_turn() {
    let either = "(Dot | Line _)";
    let all = [either; 12].join(", ");
    let shapes = ["Shape"; 12].join(", ");
    let dots = ["Dot"; 12].join(", ");
    let go = app(&format!(
        "{SHAPE}many : ({shapes}) -> Int\n\
         let many t =\n  match t with\n  | ({all}) -> 1\n  | _ -> 2\n\n\
         main : Unit ->{{Host.Console; AppError}} Unit\n\
         let main () = Platform.stdout_line (show (many ({dots})))\n"
    ));
    // an or-pattern tried as a function, as the arms one by one test it
    assert!(go.contains("func(_ *flickrt.Fiber) bool"), "{go}");
    assert!(!go.contains("goto arm_"), "{go}");
}

#[test]
fn an_arm_on_several_branches_is_written_once_and_gone_to() {
    let go = app(&format!(
        "{SHAPE}first : Shape -> Int\nlet first s =\n  match s with\n  \
         | Line n | Pair (Line n) _ when n > 0 -> n\n  | _ -> 0\n\n\
         main : Unit ->{{Host.Console; AppError}} Unit\nlet main () = Platform.stdout_line (show (first Dot))\n"
    ));
    // the guard under `Line` and under `Pair`, one body; `n` stays native `int32`
    assert_eq!(go.matches("goto arm_").count(), 2, "{go}");
    assert_eq!(go.matches("return l_n").count(), 1, "{go}");
    assert!(go.contains("var l_n int32\n"), "{go}");
    assert!(!go.contains("flickrt.AsInt(l_n)"), "{go}");
}

const SWITCHES_SRC: &str = r#"module App exposing (main)

import Host
import Platform

type Boxed a =
  | BZero : Boxed a
  | BOne Int : Boxed a
  | BTwo Int Int : Boxed a
  | BRec { left : Int; right : Int } : Boxed a
  | BWrap (Boxed a) : Boxed a
  | BGadt Int : Boxed Int

type Color = Red | Green Int | Blue Int Int

boxed_eval : Boxed Int -> Int
let boxed_eval b =
  match b with
  | BZero -> 10
  | BOne x when x > 0 -> x + 1
  | BTwo x y -> x + y
  | BRec { left; right } -> left * right
  | BWrap (BOne k) -> k * 10
  | BGadt n -> n + 100
  | _ -> -1

boxed_unused_var : Boxed Int -> Int
let boxed_unused_var b =
  match b with
  | BZero -> 0
  | BOne _ -> 1
  | BTwo _ _ -> 2
  | _ -> 9

boxed_expr_break : Boxed Int -> Int
let boxed_expr_break b =
  let v =
    match b with
    | BOne x when x > 5 -> x
    | BTwo x y when x > y -> x - y
    | BZero -> 0
    | _ -> 99
  v + 1

boxed_shared_goto : Boxed Int -> Int
let boxed_shared_goto b =
  let v =
    match b with
    | BOne x | BTwo x _ when x > 0 -> x * 2
    | BZero -> 5
    | _ -> 7
  v + 1

typed_expr : Color -> Int
let typed_expr c =
  let x =
    match c with
    | Red -> 1
    | Green n -> n + 2
    | Blue a b -> a + b
  x * 10

scalar_switch : Int -> String -> Ordering -> Int
let scalar_switch n s o =
  let a =
    match n with
    | 0 -> 10
    | 1 | 2 -> 20
    | 3 -> 30
    | _ -> n
  let b =
    match s with
    | "hi" -> 1
    | "bye" -> 2
    | _ -> 3
  let c =
    match o with
    | LT -> -1
    | EQ -> 0
    | GT -> 1
  a + b + c

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let r1 = (boxed_eval BZero, boxed_eval (BOne 5), boxed_eval (BOne (-2)), boxed_eval (BTwo 3 4))
  let r2 = (boxed_eval (BRec { left = 6; right = 7 }), boxed_eval (BWrap (BOne 4)), boxed_eval (BWrap BZero), boxed_eval (BGadt 8))
  let r3 = (boxed_unused_var BZero, boxed_unused_var (BOne 1), boxed_unused_var (BGadt 2))
  let r4 = (boxed_expr_break (BOne 10), boxed_expr_break (BOne 2), boxed_expr_break (BTwo 9 4), boxed_expr_break (BTwo 1 4), boxed_expr_break BZero)
  let r5 = (boxed_shared_goto (BOne 3), boxed_shared_goto (BTwo 4 9), boxed_shared_goto (BOne (-1)), boxed_shared_goto BZero)
  let r6 = (typed_expr Red, typed_expr (Green 5), typed_expr (Blue 3 4))
  let r7 = (scalar_switch 0 "hi" LT, scalar_switch 2 "bye" EQ, scalar_switch 9 "other" GT)
  Platform.stdout_line (show (r1, r2, r3, r4, r5, r6, r7))
"#;

#[test]
fn boxed_typed_and_scalar_switches_handle_guards_fallthrough_goto_and_labeled_breaks() {
    let (go, stdout) = run_go("switches", SWITCHES_SRC);

    // Boxed type-switch binds once (no Is_T_* or duplicate .(*T_*)) and omits binding when unused.
    assert!(go.contains("switch t"), "{go}");
    assert!(go.contains(":= l_b.(type) {"), "{go}");
    assert!(go.contains("switch l_b.(type) {"), "{go}");
    assert!(go.contains("case T_App__BZero:"), "{go}");
    assert!(go.contains("case *T_App__BOne:"), "{go}");
    assert!(go.contains("case *T_App__BRec:"), "{go}");
    assert!(!go.contains("l_b.(*T_App__"), "{go}");
    // Loop-backed match with guarded switch uses labeled break to exit the match loop, not the switch.
    assert!(go.contains("match_"), "{go}");
    assert!(go.contains("break match_"), "{go}");
    // Typed ADT tag switch, scalar literal switches, and Ordering switch.
    assert!(go.contains("switch l_c.tag {"), "{go}");
    assert!(go.contains("switch l_n {"), "{go}");
    assert!(go.contains("case int32(1), int32(2):"), "{go}");
    assert!(go.contains("switch l_s {"), "{go}");
    assert!(go.contains("switch l_o {"), "{go}");

    assert_eq!(
        stdout.trim(),
        "((10, 6, -1, 7), (42, 40, -1, 108), (0, 1, 9), (11, 100, 6, 100, 1), (7, 9, 8, 6), (10, 70, 70), (10, 22, 13))"
    );
}
