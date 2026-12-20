//! Golden local-body vectors (alpha equivalence, shadowing, capture, eval order) and
//! canonical type-scheme vectors (UTF-16 record permutations and IrType-erased rows).

use std::collections::BTreeMap;

use flick_ir::ItemKind;

use super::{CorpusVector, assert_vector_match, load_corpus, vectors_by_id};
use crate::iface::Namespace;
use crate::ir::identity::{CanonicalType, canonical_body, canonical_type};
use crate::ir::tests::{check_text, lower_text};
use crate::types::{Binder, Elem, Kind, Ownership, Row, Type};

const SCOPE_SOURCE: &str = "\
module Scope exposing (first, second, captured)
first : Int -> (Int, Int) -> Int
let first x = fun (x, y) -> x
second : Int -> (Int, Int) -> Int
let second outer = fun (inner, spare) -> inner
captured : Int -> (Int, Int) -> Int
let captured outer = fun (inner, spare) -> outer
";

const EVAL_ORDER_SOURCE: &str = "\
module EvalOrder exposing (..)
effect Log =
  emit : String ->{} Int
bin_ab : Unit ->{Log} Int
let bin_ab () = Log.emit \"first\" + Log.emit \"second\"
bin_ba : Unit ->{Log} Int
let bin_ba () = Log.emit \"second\" + Log.emit \"first\"
make_fn : String ->{Log} (Int ->{Log} Int)
let make_fn tag =
  ignore (Log.emit tag)
  fun x -> x
pipe_arg_first : Unit ->{Log} Int
let pipe_arg_first () = Log.emit \"arg\" |> make_fn \"fn\"
call_func_first : Unit ->{Log} Int
let call_func_first () = (make_fn \"fn\") (Log.emit \"arg\")
";

#[test]
fn golden_local_bodies_cover_alpha_shadowing_capture_and_eval_order() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);

    let scope_origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("Scope".to_owned(), "workspace:vectors".to_owned()),
    ]);
    let scope_mod = lower_text("Scope", SCOPE_SOURCE).expect("Scope");
    let scope_bodies: BTreeMap<String, _> = scope_mod
        .items
        .iter()
        .filter_map(|item| {
            let ItemKind::Value { name, .. } = &item.kind else {
                return None;
            };
            Some((name.clone(), canonical_body(item, &scope_origins)?))
        })
        .collect();

    for name in ["first", "second"] {
        let body = &scope_bodies[name];
        assert_vector_match(
            by_id["body.shadowed_inner"],
            body.bytes(),
            body.hash().as_bytes(),
            Some(body.hash().to_wire()),
        );
    }
    let captured = &scope_bodies["captured"];
    assert_vector_match(
        by_id["body.captured_outer"],
        captured.bytes(),
        captured.hash().as_bytes(),
        Some(captured.hash().to_wire()),
    );
    assert_ne!(scope_bodies["first"].hash(), captured.hash());

    let eval_origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("EvalOrder".to_owned(), "workspace:vectors".to_owned()),
    ]);
    let eval_mod = lower_text("EvalOrder", EVAL_ORDER_SOURCE).expect("EvalOrder");
    let eval_bodies: BTreeMap<String, _> = eval_mod
        .items
        .iter()
        .filter_map(|item| {
            let ItemKind::Value { name, .. } = &item.kind else {
                return None;
            };
            Some((name.clone(), canonical_body(item, &eval_origins)?))
        })
        .collect();

    for (fn_name, vec_id) in [
        ("pipe_arg_first", "body.eval_pipe_arg_first"),
        ("call_func_first", "body.eval_call_func_first"),
        ("bin_ab", "body.eval_bin_ab"),
        ("bin_ba", "body.eval_bin_ba"),
    ] {
        let body = &eval_bodies[fn_name];
        assert_vector_match(
            by_id[vec_id],
            body.bytes(),
            body.hash().as_bytes(),
            Some(body.hash().to_wire()),
        );
    }
    assert_ne!(
        eval_bodies["pipe_arg_first"].hash(),
        eval_bodies["call_func_first"].hash()
    );
    assert_ne!(eval_bodies["bin_ab"].hash(), eval_bodies["bin_ba"].hash());
}

fn check_fn_type_and_ir(module: &str, source: &str, name: &str) -> (String, CanonicalType) {
    let (ir_mod, iface) = check_text(module, source).expect("checked Flick fixture");
    let ir_ty = ir_mod
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Value {
                name: item_name,
                ty: Some(ty),
                ..
            } if item_name == name => Some(ty.to_string()),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing lowered value `{name}`"));
    let scheme = iface
        .find(Namespace::Value, name)
        .and_then(|e| e.scheme.as_ref())
        .unwrap_or_else(|| panic!("missing checked scheme for `{name}`"));
    let canonical = canonical_type(scheme).expect("canonical checked scheme");
    (ir_ty, canonical)
}

fn assert_type_and_iface_pair(
    by_id: &BTreeMap<&str, &CorpusVector>,
    stem: &str,
    ct: &CanonicalType,
) {
    let type_key = format!("type.{stem}");
    let iface_key = format!("iface.{stem}");
    assert_vector_match(
        by_id[type_key.as_str()],
        ct.bytes(),
        ct.hash().as_bytes(),
        Some(ct.hash().to_wire()),
    );
    assert_vector_match(
        by_id[iface_key.as_str()],
        ct.interface_bytes(),
        ct.interface_hash().as_bytes(),
        Some(ct.interface_hash().to_wire()),
    );
}

#[test]
fn golden_type_schemes_cover_erased_service_error_capture_and_ownership_rows() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);

    let own_src = "\
module OwnErasure exposing (..)
id_unrestricted : forall a. a -> a
let id_unrestricted x = x
id_renamed : forall t. t -> t
let id_renamed x = x
id_linear : forall (linear a). a -> a
let id_linear x = x
";
    let (ir_unr, ct_unr) = check_fn_type_and_ir("OwnErasure", own_src, "id_unrestricted");
    let (_, ct_ren) = check_fn_type_and_ir("OwnErasure", own_src, "id_renamed");
    let (ir_lin, ct_lin) = check_fn_type_and_ir("OwnErasure", own_src, "id_linear");
    assert_eq!(ir_unr, ir_lin, "ownership qualifier erases from IrType");
    assert_type_and_iface_pair(&by_id, "poly_id_unrestricted", &ct_unr);
    assert_type_and_iface_pair(&by_id, "poly_id_unrestricted", &ct_ren);
    assert_type_and_iface_pair(&by_id, "poly_id_linear", &ct_lin);
    assert_ne!(ct_unr.hash(), ct_lin.hash());

    let erasure_src = "\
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
    let (ir_a, ct_a) = check_fn_type_and_ir("Erasure", erasure_src, "with_alpha");
    let (ir_b, ct_b) = check_fn_type_and_ir("Erasure", erasure_src, "with_beta");
    let (ir_m, ct_m) = check_fn_type_and_ir("Erasure", erasure_src, "with_miss");
    let (ir_g, ct_g) = check_fn_type_and_ir("Erasure", erasure_src, "with_gone");
    assert_eq!(ir_a, ir_b);
    assert_eq!(ir_m, ir_g);
    assert_eq!(ir_a, ir_m);
    assert_type_and_iface_pair(&by_id, "service_alpha", &ct_a);
    assert_type_and_iface_pair(&by_id, "service_beta", &ct_b);
    assert_type_and_iface_pair(&by_id, "error_miss", &ct_m);
    assert_type_and_iface_pair(&by_id, "error_gone", &ct_g);

    let cap_src = "\
module CaptureErasure exposing (..)
keep_first : (Int -> Int)^{s} -> (Int -> Int)^{t} -> (Int -> Int)^{s}
let keep_first f _ = f
keep_second : (Int -> Int)^{s} -> (Int -> Int)^{t} -> (Int -> Int)^{t}
let keep_second _ g = g
pure_result : (Int -> Int)^{s} -> (Int -> Int)^{t} -> (Int -> Int)^{}
let pure_result _ _ = (+ 1)
";
    let (ir_f, ct_f) = check_fn_type_and_ir("CaptureErasure", cap_src, "keep_first");
    let (ir_s, ct_s) = check_fn_type_and_ir("CaptureErasure", cap_src, "keep_second");
    let (ir_p, ct_p) = check_fn_type_and_ir("CaptureErasure", cap_src, "pure_result");
    assert_eq!(ir_f, ir_s);
    assert_eq!(ir_f, ir_p);
    assert_type_and_iface_pair(&by_id, "capture_first", &ct_f);
    assert_type_and_iface_pair(&by_id, "capture_second", &ct_s);
    assert_type_and_iface_pair(&by_id, "capture_pure", &ct_p);
}

#[test]
fn golden_type_schemes_cover_utf16_and_checked_record_permutations() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);

    let canon_rec_src = "\
module CanonMatch exposing (..)
f1 : { beta : String; alpha : Int | r } -> (Int -> Int)^{s} -> (Int -> Int)^{s}
let f1 _ g = g
f2 : { alpha : Int; beta : String | rest } -> (Int -> Int)^{reg} -> (Int -> Int)^{reg}
let f2 _ g = g
";
    let (_, ct_f1) = check_fn_type_and_ir("CanonMatch", canon_rec_src, "f1");
    let (_, ct_f2) = check_fn_type_and_ir("CanonMatch", canon_rec_src, "f2");
    assert_type_and_iface_pair(&by_id, "checked_record_alpha", &ct_f1);
    assert_type_and_iface_pair(&by_id, "checked_record_alpha", &ct_f2);

    let int_ty = Type::con("Prelude", "Int");
    let str_ty = Type::con("Prelude", "String");
    let bool_ty = Type::con("Prelude", "Bool");
    let unit_ty = Type::con("Prelude", "Unit");
    let entries = [
        ("2", int_ty.clone()),
        ("\u{E000}", bool_ty),
        ("10", str_ty),
        ("\u{10000}", unit_ty),
        ("02", int_ty),
    ];
    for (tail_name, shift) in [("r", 0), ("rest", 1), ("tail_row", 2), ("row_var", 4)] {
        let mut rotated = entries.to_vec();
        rotated.rotate_left(shift);
        let rec = Type::Forall {
            vars: vec![Binder::with_ownership(
                tail_name.into(),
                Kind::Row(Box::new(Kind::Type)),
                Ownership::Unrestricted,
            )],
            constraints: vec![],
            body: Box::new(Type::Record(Row {
                entries: rotated
                    .into_iter()
                    .map(|(label, ty)| (Elem::named(label), ty))
                    .collect(),
                tail: Some(Box::new(Type::Var(tail_name.into()))),
                ..Row::default()
            })),
        };
        let ct = canonical_type(&rec).expect("canonical UTF-16 record");
        assert_type_and_iface_pair(&by_id, "record_utf16_open", &ct);
    }
}
