//! Codegen and runtime tests for Go small inlines (`#1787`):
//! 1. Allocation-free element-wise literal-list `==`, `!=`, and `compare`.
//! 2. Eliding `Instances.show_arg` / `flickrt.ShowArg` on non-wrapping `Show` outputs.
//! 3. Native Go `/` and `%` for constant non-zero, non-`-1` integer divisors.
//! 4. Batching non-quiet 2-arg and 3-arg dynamic calls (`Fn2`/`Fn3` fast paths)
//!    while preserving exact left-to-right evaluation and effect order.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::{env, fs, process};

use super::specialize_tests::{build_go_program, find_go_file, fn_block, run_emitted_go};
use super::tests::run_fixture;
use crate::build::Artifact;

fn run_emitted_go_raw(artifacts: &[Artifact]) -> process::Output {
    static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-go-small-{}-{id}", process::id()));
    for art in artifacts {
        let full = dir.join(&art.path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(&full, &art.contents).expect("write artifact");
    }
    let out = run_fixture(
        &dir.join("go/main"),
        &[("GOTOOLCHAIN", "local"), ("CGO_ENABLED", "0")],
    );
    let _ = fs::remove_dir_all(&dir);
    out
}

const LITERAL_LIST_SRC: &str = r#"module App.Main exposing (main)

import Host
import Platform

type Rev = Rev Int

instance Eq Rev =
  let eq x y =
    match (x, y) with
    | (Rev a, Rev b) -> a == b

instance Ord Rev =
  let compare x y =
    match (x, y) with
    | (Rev a, Rev b) -> compare b a

dyn : Int -> Int -> Int
let rec dyn k n = if k <= 0 then n else dyn (k - 1) n

mk_opt : Int -> Option Int
let mk_opt n = if n % 2 == 0 then None else Some n

step : String -> Int ->{Host.Console} Int
let step tag v =
  Platform.stdout_line tag
  v

mut_order : Bool -> Bool
let mut_order flag =
  let mut x = 1
  [
    x,
    if flag then
      x = 99
      2
    else
      0
  ] == [1, 2]

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let i0 = dyn 1 0
  let i1 = dyn 1 1
  let i4 = dyn 1 4
  let i5 = dyn 1 5
  let r1 = [mk_opt i0, None] == [mk_opt (i0 + 2), None]
  let r2 = [mk_opt i1, None] == [mk_opt (i1 + 2), None]
  let r3 = [i1, i4] != [i4, i1]
  let r4 = [i4, i4] != [i4, i4]
  let r5 = compare [mk_opt i0] [mk_opt (i0 + 1)]
  let r6 = compare [mk_opt i1] [mk_opt (i1 + 1)]
  let r7 = compare [i4, i5] [i4, i5, 99]
  let r8 = compare [i1, i4, i5] [i1, i4]
  let r9 = ([] : List Int) == []
  let r10 = ([] : List Int) != []
  let r11 = compare ([] : List Int) [i1]
  let r12 = compare [i1] ([] : List Int)
  let r13 = compare ([] : List Int) []
  let r14 = [i1, i4] < [i1, i5]
  let r15 = [i1, i5] < [i1, i4]
  let r16 = compare [Rev i1] [Rev i4]
  let r17 = mut_order (i0 == 0)
  let e1 = [step "eq_l0" 1, step "eq_l1" 2] == [step "eq_r0" 9, step "eq_r1" 2]
  let e2 = [step "ul_l0" 1, step "ul_l1" 2] == [step "ul_r0" 1]
  let e3 = compare [step "cm_l0" 1, step "cm_l1" 2] [step "cm_r0" 9, step "cm_r1" 2]
  let e4 = compare [step "cu_l0" 1] [step "cu_r0" 1, step "cu_r1" 2]
  Platform.stdout_line (
    show (r1, r2, r3, r4, r5, r6, r7, r8)
      ++ "|"
      ++ show (r9, r10, r11, r12, r13, r14, r15, r16)
      ++ "|"
      ++ show (r17, e1, e2, e3, e4)
  )
"#;

#[test]
fn literal_list_comparisons_elide_slices_and_preserve_order() {
    let (rel_art, rel_diags) = build_go_program(LITERAL_LIST_SRC, true);
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");
    let main_go = find_go_file(&rel_art, "m_App_Main.go");
    let main_body = fn_block(main_go, "func F_App_Main__main(");
    assert!(
        !main_body.contains("EqList")
            && !main_body.contains("CmpList")
            && !main_body.contains("[]flickrt.Opt"),
        "expected zero slice allocations for built-in literal list eq/compare:\n{main_body}"
    );
    // Custom Ord Rev must NOT be bypassed.
    assert!(
        main_body.contains("[]A_App_Main__Rev{"),
        "custom Ord Rev list compare must stay on Ord Rev:\n{main_body}"
    );

    let (dbg_art, dbg_diags) = build_go_program(LITERAL_LIST_SRC, false);
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    let expected = [
        "eq_l0",
        "eq_l1",
        "eq_r0",
        "eq_r1",
        "ul_l0",
        "ul_l1",
        "ul_r0",
        "cm_l0",
        "cm_l1",
        "cm_r0",
        "cm_r1",
        "cu_l0",
        "cu_r0",
        "cu_r1",
        "(true, false, true, false, LT, GT, LT, GT)|(true, false, LT, GT, EQ, true, false, GT)|(true, false, false, LT, LT)",
    ]
    .join("\n");
    assert_eq!(run_emitted_go(&rel_art).trim(), expected);
    assert_eq!(run_emitted_go(&dbg_art).trim(), expected);
}

const SHOW_ARG_SRC: &str = r#"module App.Main exposing (main)

import Float
import Host
import Platform

type Color = Red | Green | Blue
  deriving Show

type Shape = Circle Float | Point
  deriving Show

type Boxed = WrapInt Int | WrapColor Color | WrapOpt (Option Int) | WrapShape Shape
  deriving Show

type Mood = Chill

instance Show Mood =
  let show _ = "very chill"

show_opt_int : Option Int -> String
let show_opt_int = show

show_opt_color : Option Color -> String
let show_opt_color = show

show_opt_list : Option (List Int) -> String
let show_opt_list = show

show_opt_nested : Option (Option Int) -> String
let show_opt_nested = show

show_opt_mood : Option Mood -> String
let show_opt_mood = show

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let mut z = 0
  let flag = z == 0
  let neg_zero = 0.0 - 0.0
  let neg_inf = 0.0 - Float.infinity
  let ok1 : Result String Int = Ok (z + 1)
  let opt_i = if flag then Some (z + 42) else None
  let opt_c = if flag then Some Red else None
  let opt_l = if flag then Some [z + 1, 2] else None
  let opt_n = if flag then Some (Some (z + 1)) else None
  let opt_m = if flag then Some Chill else None
  let opt_s = if flag then Some (Circle (if flag then 2.5 else 1.0)) else None
  let opt_t = if flag then Some (z + 1, "a b") else None
  let opt_r = if flag then Some { a = z + 1; b = "x y" } else None
  let b1 = if flag then WrapInt (z + 5) else WrapColor Blue
  let b2 = if flag then WrapColor Blue else WrapInt 0
  let b3 = if flag then WrapOpt (Some (z + 1)) else WrapOpt None
  let b4 = if flag then WrapShape (Circle 3.0) else WrapShape Point
  let lines = [
    show_opt_int (Some z),
    show_opt_int opt_i,
    show_opt_int (Some (z - 7)),
    show_opt_int (Some (z - 2147483647 - 1)),
    show_opt_int None,
    show (Some (if flag then 0.0 else 1.0)),
    show (Some (if flag then -1.5 else 0.0)),
    show (Some neg_zero),
    show (Some Float.nan),
    show (Some Float.infinity),
    show (Some neg_inf),
    show (Some flag),
    show (Some (not flag)),
    show (Some (if flag then "" else "x")),
    show (Some (if flag then "a b" else "")),
    show (Some ()),
    show (Some (-999999999999999999999n)),
    show (Some (if flag then LT else GT)),
    show (Some EQ),
    show (Some GT),
    show (Some (-9i64)),
    show (Some 11u64),
    show_opt_list opt_l,
    show opt_t,
    show opt_r,
    show_opt_color opt_c,
    show_opt_nested opt_n,
    show_opt_nested (Some None),
    show (if flag then Some ok1 else None),
    show opt_s,
    show (Some Point),
    show_opt_mood opt_m,
    show b1,
    show b2,
    show b3,
    show (WrapOpt None),
    show b4,
    show (WrapShape Point)
  ]
  z = 1
  Platform.stdout_line (show lines)
"#;

#[test]
fn show_arg_elided_for_atoms_and_preserved_for_compound_and_custom() {
    let (rel_art, rel_diags) = build_go_program(SHOW_ARG_SRC, true);
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");
    let instances_go = find_go_file(&rel_art, "m_Instances.go");
    let mut elided_count = 0;
    let mut kept_count = 0;
    for chunk in instances_go
        .split("func F_Instances__Show_x20__x28_Option_x20_a_x29__x24_show_x24_m_")
        .skip(1)
    {
        let end = chunk.find("\n}\n").unwrap_or(chunk.len());
        let body = &chunk[..end];
        if body.contains("F_Instances__show_arg(") {
            kept_count += 1;
        } else {
            elided_count += 1;
        }
    }
    assert!(
        elided_count >= 5,
        "expected specialized atomic Option Show copies to elide show_arg (elided={elided_count}, kept={kept_count}):\n{instances_go}"
    );
    assert!(
        kept_count >= 2,
        "expected nested Option / compound ADT / custom Mood Show copies to keep show_arg (elided={elided_count}, kept={kept_count}):\n{instances_go}"
    );

    let (dbg_art, dbg_diags) = build_go_program(SHOW_ARG_SRC, false);
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    let adt_go = find_go_file(&dbg_art, "adt_types.go");
    let boxed_show = fn_block(adt_go, "func Show_A_App_Main__Boxed");
    assert!(
        boxed_show.contains("\"WrapInt\" + \" \" + flickrt.ShowInt("),
        "WrapInt should skip flickrt.ShowArg:\n{boxed_show}"
    );
    assert!(
        boxed_show.contains("\"WrapColor\" + \" \" + Show_A_App_Main__Color("),
        "nullary WrapColor should skip flickrt.ShowArg:\n{boxed_show}"
    );
    assert!(
        boxed_show.contains("\"WrapOpt\" + \" \" + flickrt.ShowArg("),
        "WrapOpt must keep flickrt.ShowArg:\n{boxed_show}"
    );
    assert!(
        boxed_show.contains("\"WrapShape\" + \" \" + flickrt.ShowArg("),
        "non-nullary WrapShape must keep flickrt.ShowArg:\n{boxed_show}"
    );

    let rel_out = run_emitted_go(&rel_art);
    let dbg_out = run_emitted_go(&dbg_art);
    assert_eq!(rel_out, dbg_out);
    let trimmed = rel_out.trim();
    for expected_piece in [
        "\"Some -2147483648\"",
        "\"Some NaN\"",
        "\"Some Infinity\"",
        "\"Some -Infinity\"",
        "\"Some \\\"a b\\\"\"",
        "\"Some ()\"",
        "\"Some -999999999999999999999n\"",
        "\"Some [1, 2]\"",
        "\"Some (1, \\\"a b\\\")\"",
        "\"Some { a = 1, b = \\\"x y\\\" }\"",
        "\"Some Red\"",
        "\"Some (Some 1)\"",
        "\"Some None\"",
        "\"Some (Ok 1)\"",
        "\"Some (Circle 2.5)\"",
        "\"Some Point\"",
        "\"Some (very chill)\"",
        "\"WrapInt 5\"",
        "\"WrapColor Blue\"",
        "\"WrapOpt (Some 1)\"",
        "\"WrapShape (Circle 3)\"",
    ] {
        assert!(
            trimmed.contains(expected_piece),
            "missing {expected_piece} in:\n{trimmed}"
        );
    }
}

#[test]
fn const_int_div_rem_uses_native_ops_and_preserves_edge_semantics() {
    let src = r#"module App.Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let mut z = 0
  let mut z64 = 0i64
  let mut zu64 = 0u64
  let neg7 = z - 7
  let pos7 = z + 7
  let min_i = z - 2147483647 - 1
  let neg100 = z - 100
  let dyn_neg1 = z - 1
  let a64 = z64 - 7i64
  let b64 = zu64 + 15u64
  let signs = [
    neg7 / 2, neg7 % 2,
    pos7 / (-2), pos7 % (-2),
    neg7 / (-2), neg7 % (-2),
    min_i / 2, min_i % 2,
    min_i / (-2), min_i % (-2),
    min_i / 1, min_i % 1,
    min_i / (-1), min_i % (-1),
    pos7 / 0, pos7 % 0
  ]
  let safe = (neg100 / 2, neg100 % 97, neg100 / (-2), neg100 % (-3))
  let edge = (min_i / 0, min_i % 0, min_i / (-1), min_i % (-1), min_i / dyn_neg1, min_i % dyn_neg1)
  let fixed = (a64 / (-2i64), a64 % 3i64, b64 / 4u64, b64 % 4u64)
  z = 1
  z64 = 1i64
  zu64 = 1u64
  Platform.stdout_line (show signs ++ "|" ++ show safe ++ "|" ++ show edge ++ "|" ++ show fixed)
"#;
    let (rel_art, rel_diags) = build_go_program(src, true);
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");
    let main_go = find_go_file(&rel_art, "m_App_Main.go");
    let main_body = fn_block(main_go, "func F_App_Main__main(");

    // Safe constant divisors emit native Go `/` and `%` with typed operands.
    for expected_op in [
        "/ int32(2))",
        "% int32(97))",
        "/ int32(-2))",
        "% int32(-3))",
        "/ int64(-2))",
        "% int64(3))",
        "/ uint64(4))",
        "% uint64(4))",
    ] {
        assert!(
            main_body.contains(expected_op),
            "expected native Go `{expected_op}` in main:\n{main_body}"
        );
    }
    // Zero, -1, and dynamic divisors keep flickrt.DivInt / flickrt.RemInt.
    assert!(
        main_body.contains("flickrt.DivInt(l_min_i, int32(0))")
            && main_body.contains("flickrt.RemInt(l_min_i, int32(0))")
            && main_body.contains("flickrt.DivInt(l_min_i, int32(-1))")
            && main_body.contains("flickrt.RemInt(l_min_i, int32(-1))")
            && main_body.contains("flickrt.DivInt(l_min_i, l_dyn_neg1)")
            && main_body.contains("flickrt.RemInt(l_min_i, l_dyn_neg1)"),
        "zero, -1, and dynamic divisors must keep flickrt.DivInt/RemInt:\n{main_body}"
    );

    let (dbg_art, dbg_diags) = build_go_program(src, false);
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    let expected = "[-3, -1, -3, 1, 3, -1, -1073741824, 0, 1073741824, 0, -2147483648, 0, -2147483648, 0, 0, 0]|(-50, -3, 50, -1)|(0, 0, -2147483648, 0, -2147483648, 0)|(3, -1, 3, 3)";
    assert_eq!(run_emitted_go(&rel_art).trim(), expected);
    assert_eq!(run_emitted_go(&dbg_art).trim(), expected);
}

const APPLY_BATCH_SRC: &str = r"module App.Main exposing (main)

import Host
import Platform

dyn : Int -> Int -> Int
let rec dyn k n = if k <= 0 then n else dyn (k - 1) n

bump : Int -> Int
let bump n = dyn 1 (n + 1)

pick2 : Int -> { call : Int -> Int -> Int }
let pick2 k =
  if k == 0 then
    ({ call = fun a b -> a * 10 + b })
  else
    ({
      call =
        fun a ->
          let m = a * 10
          fun b -> m + b
    })

pick3 : Int -> { call : Int -> Int -> Int -> Int }
let pick3 k =
  if k == 0 then
    ({ call = fun a b c -> a * 100 + b * 10 + c })
  else if k == 1 then
    ({
      call =
        fun a ->
          let m = a * 100
          fun b c -> m + b * 10 + c
    })
  else
    ({
      call =
        fun a ->
          let m1 = a * 100
          fun b ->
            let m2 = m1 + b * 10
            fun c -> m2 + c
    })

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let mut z = 0
  let f2a = pick2 z
  let f2b = pick2 (z + 1)
  let f3a = pick3 z
  let f3b = pick3 (z + 1)
  let f3c = pick3 (z + 2)
  let x = z + 3
  let p2a = f2a.call x (bump x)
  let p2b = f2b.call x (bump x)
  let p3a = f3a.call 1 2 (bump (z + 2))
  let p3b = f3a.call (bump (z + 1)) (bump (z + 2)) (bump (z + 3))
  let p3c = f3b.call (bump (z + 1)) (bump (z + 2)) (bump (z + 3))
  let p3d = f3c.call (bump (z + 1)) (bump (z + 2)) (bump (z + 3))
  let mut mv = 10
  let flag = z == 0
  let m = f2a.call mv (
    if flag then
      mv = 99
      5
    else
      0
  )
  z = 1
  Platform.stdout_line (show (p2a, p2b, p3a, p3b, p3c, p3d, m))
";

const COMPOSE_LENS_SRC: &str = r"module App.Main exposing (main)

import Host
import Platform

type Lens s a = Lens { read : s -> a; write : a -> s -> s }

compose_lens : Lens a b -> Lens s a -> Lens s b
let compose_lens (Lens inner) (Lens outer) =
  Lens {
    read = fun whole -> inner.read (outer.read whole);
    write = fun part whole -> outer.write (inner.write part (outer.read whole)) whole
  }

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let mut z = 0
  let l1 = Lens { read = .inner; write = ({ ..._2; inner = _1 }) }
  let l2 =
    if z == 0 then
      Lens { read = .x; write = ({ ..._2; x = _1 }) }
    else
      Lens { read = .y; write = ({ ..._2; y = _1 }) }
  let Lens combined = compose_lens l2 l1
  let s = { inner = { x = z + 1; y = 2 }; id = 7 }
  let updated = combined.write (z + 42) s
  z = 1
  Platform.stdout_line (show (combined.read updated, updated.inner.y, updated.id))
";

#[test]
fn non_quiet_multi_arg_dynamic_calls_batch_without_reordering_effects() {
    let (rel_art, rel_diags) = build_go_program(APPLY_BATCH_SRC, true);
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");
    let main_go = find_go_file(&rel_art, "m_App_Main.go");
    let main_body = fn_block(main_go, "func F_App_Main__main(");
    assert!(
        main_body.contains(".(flickrt.Fn2)")
            && main_body.contains(".(flickrt.Fn3)")
            && !main_body.contains("flickrt.Apply(fb, flickrt.Apply("),
        "expected Fn2/Fn3 batching without nested Apply in main:\n{main_body}"
    );

    let (dbg_art, dbg_diags) = build_go_program(APPLY_BATCH_SRC, false);
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    let expected = "(34, 34, 123, 234, 234, 234, 105)";
    assert_eq!(run_emitted_go(&rel_art).trim(), expected);
    assert_eq!(run_emitted_go(&dbg_art).trim(), expected);

    // Early panic in 1-arg stage must fire BEFORE evaluating non-quiet later args (2-arg and 3-arg).
    let panic_src = r#"module App.Main exposing (main)

import Host
import Int
import Platform

early3 : Int -> Unit -> Unit -> Int
let early3 n =
  let q = Int.unsafe_div 1 n
  fun () () -> q

through3 : { call : Int -> Unit -> Unit -> Int } ->{Host.Console} Int
let through3 box = box.call 0 (Platform.stdout_line "mid") (Platform.stdout_line "late")

main : Unit ->{Host.Console; AppError} Unit
let main () =
  Platform.stdout_line "before"
  ignore (through3 { call = early3 })
"#;
    for release in [false, true] {
        let (art, diags) = build_go_program(panic_src, release);
        assert!(diags.is_empty(), "{diags:#?}");
        let out = run_emitted_go_raw(&art);
        assert!(
            !out.status.success(),
            "expected panic in release={release}, got success"
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            stdout.trim(),
            "before",
            "later non-quiet args must not run after stage-1 panic (release={release}): {stdout:?}"
        );
    }

    // Verify Optic-style compose_lens (`inner.write part (outer.read whole)`) batches via Fn2.
    let (lens_art, lens_diags) = build_go_program(COMPOSE_LENS_SRC, true);
    assert!(lens_diags.is_empty(), "{lens_diags:#?}");
    let lens_go = find_go_file(&lens_art, "m_App_Main.go");
    assert!(
        !lens_go.contains("flickrt.Apply(fb, flickrt.Apply(") && lens_go.contains(".(flickrt.Fn2)"),
        "compose_lens must batch inner.write via Fn2 fast path without nested Apply:\n{lens_go}"
    );
    assert_eq!(run_emitted_go(&lens_art).trim(), "(42, 2, 7)");
}
