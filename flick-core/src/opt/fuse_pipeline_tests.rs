//! End-to-end Flick compiler IR, telemetry report, and codegen tests for
//! `#2561`: `Bytes`, `OwnedArray`/`Slice`, `List.take_while`, and `Seq`
//! iterator pipeline fusion and structured skip reporting.

use std::collections::BTreeSet;

use super::tests::{builtin_arity, builtin_generic};
use super::{
    FusedLoopKind, FusionSkipReason, NoInlineCost, OptimizeTelemetryReport, optimize_with_telemetry,
};
use crate::ir::lang_items;
use crate::ir::tests::check_text;
use crate::types;
use flick_backend_support::opt::eval::{EvalConfig, NoPrimitives};
use flick_ir::Program;

fn opt_report(src: &str) -> (String, OptimizeTelemetryReport) {
    let (mut ir, iface) = check_text("App", src).expect("typecheck and lower");
    let report = optimize_with_telemetry(
        &mut ir,
        &[],
        &|name| iface.exports_value(name),
        &builtin_generic,
        &builtin_generic,
        &builtin_arity,
        &EvalConfig::default(),
        &NoPrimitives,
        &NoInlineCost,
    );
    let builtin = |m: &str| types::builtins().iter().any(|b| b.module == m);
    let mut files = BTreeSet::new();
    ir.clone().each_span_mut(&mut |s| {
        files.insert(s.file);
    });
    let printed = format!("{ir:?}");
    let program = Program {
        ir_version: flick_ir::VERSION.into(),
        compiler: String::new(),
        files: Vec::new(),
        modules: vec![ir],
        lang: lang_items(),
    };
    let problems = flick_ir::validate(&program, &builtin, &files);
    assert!(problems.is_empty(), "invalid IR: {problems:#?}\n{printed}");
    (printed, report)
}

#[test]
fn bytes_owned_array_and_seq_pipelines_fuse_and_report_loop_kinds() {
    let src = r"
module App exposing (..)

import Bytes
import Collections
import Int
import List
import OwnedArray
import Seq

bytes_sum : Bytes.Bytes -> Int
let bytes_sum bs =
  Bytes.to_list bs
    |> List.map (fun b -> b * 2 + 1)
    |> List.filter (fun x -> x % 3 == 0)
    |> List.fold_left (fun acc x -> acc + x) 0

bytes_seq_any : Bytes.Bytes -> Bool
let bytes_seq_any bs =
  Collections.to_seq bs
    |> Seq.take_while (fun b -> b != 0)
    |> Seq.any (fun b -> b == 42)

owned_slice_pipeline : OwnedArray.OwnedArray Int ->{State} (Int, OwnedArray.OwnedArray Int)
let owned_slice_pipeline arr =
  OwnedArray.borrow arr (fun sl ->
    OwnedArray.slice_to_list sl
      |> List.map (fun x -> x * 3)
      |> List.filter (fun x -> x > 5)
      |> List.fold_left (fun acc x -> acc + x) 0
  )

owned_into_pipeline : OwnedArray.OwnedArray Int ->{State} Int
let owned_into_pipeline arr =
  OwnedArray.into_list arr
    |> List.take_while (fun x -> x < 100)
    |> List.fold_left (fun acc x -> acc + x) 0

seq_range_to_sum : Int -> Int
let seq_range_to_sum n =
  Seq.range_to 1 n
    |> Seq.filter (fun i -> i % 2 == 1)
    |> Seq.fold (fun acc x -> acc + x) 0

seq_from_take_fold : Int -> Int
let seq_from_take_fold start =
  Seq.from start
    |> Seq.map (fun i -> i * i)
    |> Seq.take 10
    |> Seq.fold (fun acc x -> acc + x) 0

seq_unfold_take_while : Int -> Int
let seq_unfold_take_while limit =
  Seq.unfold (fun s -> if s < limit then Some (s * 2, s + 1) else None) 0
    |> Seq.take_while (fun x -> x < 50)
    |> Seq.fold (fun acc x -> acc + x) 0
";
    let (ir, report) = opt_report(src);
    let fusion = &report.telemetry.fusion;

    assert!(
        !ir.contains("\"to_list\""),
        "Bytes.to_list should be fused out of IR"
    );
    assert!(
        !ir.contains("\"slice_to_list\"") && !ir.contains("\"raw_slice_to_list\""),
        "OwnedArray.slice_to_list should be fused out of IR"
    );
    assert!(
        !ir.contains("\"into_list\"") && !ir.contains("\"raw_into_list\""),
        "OwnedArray.into_list should be fused out of IR"
    );
    assert!(
        !ir.contains("\"range_to\"") && !ir.contains("\"unfold\""),
        "Seq producers should be fused out of IR"
    );
    assert!(
        ir.contains("\"get_proven\"") && ir.contains("\"raw_slice_get\""),
        "expected scalar view reads in fused IR"
    );

    assert!(
        fusion.loop_count(FusedLoopKind::BytesScalarLoop) >= 2,
        "expected >=2 BytesScalarLoop, got {fusion:?}"
    );
    assert!(
        fusion.loop_count(FusedLoopKind::OwnedArrayScalarLoop) >= 2,
        "expected >=2 OwnedArrayScalarLoop, got {fusion:?}"
    );
    assert!(
        fusion.loop_count(FusedLoopKind::ScalarIndexLoop) >= 1,
        "expected >=1 ScalarIndexLoop, got {fusion:?}"
    );
    assert!(
        fusion.loop_count(FusedLoopKind::IteratorStateLoop) >= 2,
        "expected >=2 IteratorStateLoop, got {fusion:?}"
    );

    let json = report.to_json();
    assert!(
        json["fusion"]["fused_count"].as_u64().unwrap_or(0) >= 7,
        "expected fusion telemetry in JSON: {}",
        json["fusion"]
    );
}

#[test]
fn declined_pipelines_keep_semantics_and_record_structured_reasons() {
    let src = r"
module App exposing (..)

import Bytes
import Collections
import Int
import List
import OwnedArray
import Seq

aliased_snapshot : OwnedArray.OwnedArray Int ->{State} (Int, OwnedArray.OwnedArray Int)
let aliased_snapshot arr =
  OwnedArray.borrow arr (fun sl ->
    let snap = OwnedArray.slice_to_list sl
    let _ = OwnedArray.slice_set sl 0 999
    List.fold_left (fun acc x -> acc + x) 0 snap
  )

competing_partial : List Int -> List Int
let competing_partial xs =
  List.filter (fun x -> Int.unsafe_rem 10 x == 0) (List.map (fun x -> Int.unsafe_div 10 x) xs)

partial_before_take_while : List Int -> List Int
let partial_before_take_while xs =
  List.take_while (fun x -> x < 5) (List.map (fun x -> Int.unsafe_div 10 x) xs)

opaque_seq_fold : Seq Int -> Int
let opaque_seq_fold s =
  Seq.fold (fun acc x -> acc + x) 0 s

multi_consumer_bytes : Bytes.Bytes -> (Int, List Int)
let multi_consumer_bytes bs =
  let xs = Bytes.to_list bs
  (List.fold_left (fun acc x -> acc + x) 0 xs, xs)
";
    let (ir, report) = opt_report(src);
    let fusion = &report.telemetry.fusion;

    assert!(
        fusion.reason_count(FusionSkipReason::AliasedMutableView) >= 1,
        "expected AliasedMutableView skip, got {fusion:?}\nIR:\n{ir}"
    );
    assert!(
        fusion.reason_count(FusionSkipReason::ChangedFailureOrder) >= 1,
        "expected ChangedFailureOrder skip, got {fusion:?}"
    );
    assert!(
        fusion.reason_count(FusionSkipReason::NonTotalCallback) >= 1,
        "expected NonTotalCallback skip, got {fusion:?}"
    );
    assert!(
        fusion.reason_count(FusionSkipReason::IteratorCleanupProtocol) >= 1,
        "expected IteratorCleanupProtocol skip for opaque Seq, got {fusion:?}"
    );
    assert!(
        fusion.reason_count(FusionSkipReason::MultiConsumerMaterialized) >= 1,
        "expected MultiConsumerMaterialized skip, got {fusion:?}"
    );
}
