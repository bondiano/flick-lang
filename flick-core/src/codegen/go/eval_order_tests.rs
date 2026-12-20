//! Go output runs operands in the order written: a pipe's left operand
//! first, then the arguments left to right, also where a lowering reads
//! them in another order. Each program prints what it evaluates.

use flick_backend_go::specialize::SpecializeConfig;

use super::fixture_tests::run_emitted_go;
use super::specialize_tests::{build_go_with, find_go_file};
use crate::build::Artifact;

const NOTE: &str = r#"note : String -> a ->{Host.Console} a
let note label x =
  Platform.stdout_line ("[" ++ label ++ "]")
  x
"#;

/// The debug and release builds of `src` with the Go files `extra`.
fn both(src: &str, extra: &[(&str, &str)]) -> [Vec<Artifact>; 2] {
    [false, true].map(|release| {
        let (art, diags, _) = build_go_with(src, extra, release, &SpecializeConfig::default());
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        art
    })
}

/// Asserts that both builds of `src` print `expected`.
fn prints(src: &str, extra: &[(&str, &str)], expected: &str) -> Vec<Artifact> {
    let [debug, release] = both(src, extra);
    assert_eq!(run_emitted_go(&debug), expected, "debug");
    assert_eq!(run_emitted_go(&release), expected, "release");
    release
}

#[test]
fn piped_list_range_map_and_multi_use_option_preserve_order_and_semantics() {
    let src = format!(
        r#"module App.Main exposing (main)

import Host
import Int
import List
import Option
import Platform

{NOTE}
boom : Int -> Int
let boom _ = Int.unsafe_div 1 0

multi_use_opts : Int -> Int -> (Int, Int, Option Int, Int, Int)
let multi_use_opts lo hi =
  let xs = List.map (fun i -> if (i + 100) % 3 == 0 then None else Some (i * 2)) (List.range lo hi)
  let s = List.fold_left (match _2 with | None -> _1 | Some v -> _1 + v) 0 xs
  let compact = Option.reduce_compact 0 (+) xs
  let first = Option.first_some_of xs
  let mapped = List.map (Option.with_default (-1)) xs
  let len = List.length mapped
  let cnt = List.count_by Option.is_some xs
  (s, compact, first, len, cnt)

main : Unit ->{{Host.Arguments, Host.Console; AppError}} Unit
let main () =
  let z = List.length (Platform.args ())
  let a = List.map (* 2) ((note "hi1" (4 + z)) |> List.range (note "lo1" (1 + z)))
  let b = List.map boom ((note "hi2" (1 + z)) |> List.range (note "lo2" (4 + z)))
  let c = List.map (* 2) ((note "lo3" (1 + z)) |> List.range _ (note "hi3" (4 + z)))
  let d = multi_use_opts (0 + z) (10 + z)
  let e = multi_use_opts (5 + z) (2 + z)
  Platform.stdout_line (show (a, b, c, d, e))
"#
    );
    prints(
        &src,
        &[],
        "[hi1]\n[lo1]\n[hi2]\n[lo2]\n[lo3]\n[hi3]\n\
         ([2, 4, 6], [], [2, 4, 6], (60, 60, Some 0, 10, 7), (0, 0, None, 0, 0))\n",
    );
}

#[test]
fn list_append_slice_preserves_lhs_before_rhs_evaluation_order() {
    let src = format!(
        r#"module App.Main exposing (main)

import Host
import List
import Platform

{NOTE}
main : Unit ->{{Host.Arguments, Host.Console; AppError}} Unit
let main () =
  let z = List.length (Platform.args ())
  let xs = (note "lhs" [1 + z, 2 + z]) ++ [note "rhs" (3 + z)]
  Platform.stdout_line (show xs)
  Platform.stdout_line (show (note "lhs" [1 + z] ++ [note "rhs" (2 + z)]))
"#
    );
    let release = prints(&src, &[], "[lhs]\n[rhs]\n[1, 2, 3]\n[lhs]\n[rhs]\n[1, 2]\n");
    let main_go = find_go_file(&release, "m_App_Main.go");
    assert!(main_go.contains("flickrt.ListAppendSlice("), "{main_go}");
}

#[test]
fn queue_offer_all_preserves_piped_evaluation_order_and_parity() {
    let src = format!(
        r#"module App.Main exposing (main)

import Host
import List
import Platform
import Queue

{NOTE}
main : Unit ->{{Host.Arguments, Host.Console, Async, State; AppError}} Unit
let main () =
  let z = List.length (Platform.args ())

  let q1 : Queue.Queue none Int = Queue.dropping 2
  let r1 = Queue.offer_all ((note "hi1" (4 + z)) |> List.range (note "lo1" (1 + z))) (note "q1" q1)
  let _ = Queue.end q1
  let g1 = Queue.collect q1

  let q2 : Queue.Queue none Int = Queue.dropping 2
  let r2 = (note "q2" q2) |> Queue.offer_all (List.range (note "lo2" (1 + z)) (note "hi2" (4 + z)))
  let _ = Queue.end q2
  let g2 = Queue.collect q2

  let q3 : Queue.Queue none Int = Queue.dropping 2
  let r3 = (note "q3" q3) |> Queue.offer_all ((note "hi3" (4 + z)) |> List.range (note "lo3" (1 + z)))
  let _ = Queue.end q3
  let g3 = Queue.collect q3

  let q4 : Queue.Queue none Int = Queue.dropping 1
  let r4 = (note "q4" q4) |> Queue.offer_all (note "xs4" [10 + z, 20 + z])
  let _ = Queue.end q4
  let g4 = Queue.collect q4

  Platform.stdout_line (show ((r1, g1), (r2, g2), (r3, g3), (r4, g4)))
"#
    );
    let release = prints(
        &src,
        &[],
        "[hi1]\n[lo1]\n[q1]\n[q2]\n[lo2]\n[hi2]\n[q3]\n[hi3]\n[lo3]\n[q4]\n[xs4]\n\
         (([3], [1, 2]), ([3], [1, 2]), ([3], [1, 2]), ([20], [10]))\n",
    );
    let main_go = find_go_file(&release, "m_App_Main.go");
    assert!(main_go.contains("flickrt.QueueOfferAllRange("), "{main_go}");
    assert!(main_go.contains("flickrt.QueueOfferAllSlice("), "{main_go}");
}

/// A pure foreign function that prints its label: a pure operand stays an
/// expression, so only the order of the generated code orders the output.
const PURE_NOTE_GO: &str = r#"package main

import "flick.app/flickrt"

func note(_ *flickrt.Fiber, label, x flickrt.Value) flickrt.Value {
	flickrt.StdoutLine("[" + label.(string) + "]")
	return x
}
"#;

#[test]
fn pure_operands_read_in_another_order_still_run_in_the_order_written() {
    let src = r#"module App.Main exposing (main)

import Host
import List
import Platform

note : String -> a -> a
foreign pure note from "./note.mjs" "note"

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line (show (note "lhs" [1, 2] ++ [note "rhs" 3]))
  Platform.stdout_line (show (List.fold_left (+) (note "init" 0) (note "xs" [1, 2])))
  Platform.stdout_line (show (List.fold_left (fun acc x -> acc * 10 + x) (note "init" 0) (note "xs" [1, 2])))
"#;
    prints(
        src,
        &[("src/App/note.go", PURE_NOTE_GO)],
        "[lhs]\n[rhs]\n[1, 2, 3]\n[init]\n[xs]\n3\n[init]\n[xs]\n12\n",
    );
}
