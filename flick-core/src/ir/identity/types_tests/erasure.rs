//! Checker-vs-`IrType` erasure comparison fixtures on real checked Flick modules.
//!
//! Proves that checked Flick functions whose executable layout (`IrType`, `type_params`,
//! `dict_constraints`) is byte-for-byte identical still receive distinct canonical
//! `TypeHash` and `InterfaceHash` identities when their service, error, capture/region,
//! or ownership contracts differ, while alpha-renamed and field-permuted functions match.

use flick_ir::{Constraint, ItemKind, TypeRef};

use crate::iface::Namespace;
use crate::ir::tests::check_text;

use super::super::{CanonicalType, InterfaceHash, canonical_export, canonical_type};
use super::assert_type_round_trip;

struct CheckedFn {
    type_params: Vec<String>,
    dict_constraints: Vec<Constraint>,
    ir_ty: TypeRef,
    canonical: CanonicalType,
    export_hash: InterfaceHash,
}

fn check_fn(module_name: &str, source: &str, fn_name: &str) -> CheckedFn {
    let (ir_module, interface) =
        check_text(module_name, source).expect("test Flick fixture must type-check and lower");
    let (type_params, dict_constraints, ir_ty) = ir_module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Value {
                name,
                type_params,
                dict_constraints,
                ty: Some(ty),
                ..
            } if name == fn_name => {
                Some((type_params.clone(), dict_constraints.clone(), ty.clone()))
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing lowered value `{fn_name}`"));
    let export = interface
        .find(Namespace::Value, fn_name)
        .unwrap_or_else(|| panic!("missing exported `{fn_name}`"));
    let scheme = export
        .scheme
        .as_ref()
        .unwrap_or_else(|| panic!("missing checked scheme for `{fn_name}`"));
    let canonical = canonical_type(scheme).expect("exported checked scheme must be canonical");
    assert_type_round_trip(&canonical);
    let export_hash = canonical_export(export)
        .expect("exported checked contract must be canonical")
        .hash();
    CheckedFn {
        type_params,
        dict_constraints,
        ir_ty,
        canonical,
        export_hash,
    }
}

fn assert_same_ir_distinct_semantic(a: &CheckedFn, b: &CheckedFn, label: &str) {
    assert_eq!(
        a.type_params, b.type_params,
        "{label}: expected identical IrType type_params"
    );
    assert_eq!(
        a.dict_constraints, b.dict_constraints,
        "{label}: expected identical IrType dict_constraints"
    );
    assert_eq!(
        a.ir_ty.to_string(),
        b.ir_ty.to_string(),
        "{label}: expected identical lowered IrType"
    );
    assert_ne!(
        a.canonical.bytes(),
        b.canonical.bytes(),
        "{label}: expected distinct canonical type bytes"
    );
    assert_ne!(
        a.canonical.hash(),
        b.canonical.hash(),
        "{label}: expected distinct TypeHash"
    );
    assert_ne!(
        a.canonical.interface_hash(),
        b.canonical.interface_hash(),
        "{label}: expected distinct scheme InterfaceHash"
    );
    assert_ne!(
        a.export_hash, b.export_hash,
        "{label}: expected distinct export InterfaceHash"
    );
}

#[test]
fn identical_ir_type_with_distinct_service_and_error_rows_yields_distinct_hashes() {
    let source = "\
module Erasure exposing (..)

service Alpha =
  ping : Unit ->{} Unit

service Beta =
  ping : Unit ->{} Unit

type error Miss = Miss
type error Gone = Gone

with_alpha : Int ->{Alpha} Int
let with_alpha x = x

with_beta : Int ->{Beta} Int
let with_beta x = x

with_miss : Int ->{; Miss} Int
let with_miss x = x

with_gone : Int ->{; Gone} Int
let with_gone x = x
";
    let alpha = check_fn("Erasure", source, "with_alpha");
    let beta = check_fn("Erasure", source, "with_beta");
    let miss = check_fn("Erasure", source, "with_miss");
    let gone = check_fn("Erasure", source, "with_gone");

    assert_same_ir_distinct_semantic(&alpha, &beta, "distinct service rows");
    assert_same_ir_distinct_semantic(&miss, &gone, "distinct error rows");
    assert_same_ir_distinct_semantic(&alpha, &miss, "service row vs error row");
}

#[test]
fn identical_ir_type_with_distinct_capture_region_rows_yields_distinct_hashes() {
    let source = "\
module CaptureErasure exposing (..)

keep_first : (Int -> Int)^{s} -> (Int -> Int)^{t} -> (Int -> Int)^{s}
let keep_first f _ = f

keep_second : (Int -> Int)^{s} -> (Int -> Int)^{t} -> (Int -> Int)^{t}
let keep_second _ g = g

pure_result : (Int -> Int)^{s} -> (Int -> Int)^{t} -> (Int -> Int)^{}
let pure_result _ _ = (+ 1)
";
    let first = check_fn("CaptureErasure", source, "keep_first");
    let second = check_fn("CaptureErasure", source, "keep_second");
    let pure = check_fn("CaptureErasure", source, "pure_result");

    assert_same_ir_distinct_semantic(&first, &second, "distinct captured region rows");
    assert_same_ir_distinct_semantic(&first, &pure, "captured region vs empty capture row");
    assert_same_ir_distinct_semantic(
        &second,
        &pure,
        "second captured region vs empty capture row",
    );
}

#[test]
fn identical_ir_type_with_distinct_ownership_qualifiers_yields_distinct_hashes() {
    let source = "\
module OwnErasure exposing (..)

id_unrestricted : forall a. a -> a
let id_unrestricted x = x

id_affine : forall (affine a). a -> a
let id_affine x = x

id_linear : forall (linear a). a -> a
let id_linear x = x
";
    let unrestricted = check_fn("OwnErasure", source, "id_unrestricted");
    let affine = check_fn("OwnErasure", source, "id_affine");
    let linear = check_fn("OwnErasure", source, "id_linear");

    assert_same_ir_distinct_semantic(&unrestricted, &affine, "unrestricted vs affine binder");
    assert_same_ir_distinct_semantic(&unrestricted, &linear, "unrestricted vs linear binder");
    assert_same_ir_distinct_semantic(&affine, &linear, "affine vs linear binder");
}

#[test]
fn checked_flick_functions_with_renamed_vars_and_permuted_record_fields_share_hashes() {
    let source = "\
module CanonMatch exposing (..)

f1 : { beta : String; alpha : Int | r } -> (Int -> Int)^{s} -> (Int -> Int)^{s}
let f1 _ g = g

f2 : { alpha : Int; beta : String | rest } -> (Int -> Int)^{reg} -> (Int -> Int)^{reg}
let f2 _ g = g
";
    let f1 = check_fn("CanonMatch", source, "f1");
    let f2 = check_fn("CanonMatch", source, "f2");

    assert_eq!(f1.canonical.bytes(), f2.canonical.bytes());
    assert_eq!(f1.canonical.hash(), f2.canonical.hash());
    assert_eq!(f1.canonical.interface_hash(), f2.canonical.interface_hash());
}

#[test]
fn named_parameters_do_not_change_canonical_identity_hashes() {
    let source = "\
module NamedParamCanon exposing (..)

unnamed : String -> String -> Bool
let unnamed a b = a == b

named_a : (needle : String) -> (haystack : String) -> Bool
let named_a a b = a == b

named_b : (sub : String) -> (text : String) -> Bool
let named_b a b = a == b
";
    let unnamed = check_fn("NamedParamCanon", source, "unnamed");
    let named_a = check_fn("NamedParamCanon", source, "named_a");
    let named_b = check_fn("NamedParamCanon", source, "named_b");

    assert_eq!(unnamed.canonical.bytes(), named_a.canonical.bytes());
    assert_eq!(unnamed.canonical.hash(), named_a.canonical.hash());
    assert_eq!(
        unnamed.canonical.interface_hash(),
        named_a.canonical.interface_hash()
    );
    assert_eq!(named_a.canonical.bytes(), named_b.canonical.bytes());
    assert_eq!(named_a.canonical.hash(), named_b.canonical.hash());
}
