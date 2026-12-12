//! Tests for concrete explicit dictionaries (`flick:instance:v1`) with identical constraints
//! and type arguments but distinct known implementations and independent evaluated outputs.

use std::collections::BTreeMap;

use flick_ir::{Arith, BinOp, Dict, Expr, ExprKind, ItemKind, Lit, Module, Num, Pat, Stmt};

use crate::iface::{Decl, Namespace};
use crate::ir::tests::check_text;
use crate::types::Type;

use super::{assert_evidence_round_trip, assert_instance_round_trip, def_id, std_provenance};
use crate::ir::identity::{
    CanonicalInstance, DecodeLimits, DefId, DictionaryEvidence, EvidenceInput, EvidenceScope,
    ExplicitDictionaryInput, canonical_dict_evidence, canonical_evidence,
    canonical_explicit_dictionary,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum EvalOut {
    Int(i32),
    Bool(bool),
    Str(String),
}

pub(super) fn eval_dict_method(dict_expr: &Expr, method: &str, args: &[EvalOut]) -> EvalOut {
    let ExprKind::Dictionary(fields) = &dict_expr.kind else {
        panic!("expected ExprKind::Dictionary, got {:?}", dict_expr.kind);
    };
    let (_, method_expr) = fields
        .iter()
        .find(|(label, _)| label == method)
        .unwrap_or_else(|| panic!("missing method `{method}` in explicit dictionary"));
    let mut env: BTreeMap<String, EvalOut> = BTreeMap::new();
    let body = if let ExprKind::Lambda { params, body } = &method_expr.kind {
        assert_eq!(params.len(), args.len(), "arity mismatch for `{method}`");
        for (param, arg) in params.iter().zip(args) {
            match &param.pat {
                Pat::Bind(name) => {
                    env.insert(name.clone(), arg.clone());
                }
                Pat::Wild => {}
                other => panic!("unsupported param pattern in mini evaluator: {other:?}"),
            }
        }
        body.as_ref()
    } else {
        assert!(args.is_empty());
        method_expr
    };
    eval_expr(body, &env)
}

fn eval_expr(expr: &Expr, env: &BTreeMap<String, EvalOut>) -> EvalOut {
    match &expr.kind {
        ExprKind::Lit(Lit::Int(n)) => EvalOut::Int(*n),
        ExprKind::Lit(Lit::Bool(b)) => EvalOut::Bool(*b),
        ExprKind::Lit(Lit::String(s)) => EvalOut::Str(s.clone()),
        ExprKind::Local(name) => env
            .get(name)
            .cloned()
            .unwrap_or_else(|| panic!("unbound local `{name}`")),
        ExprKind::Block(stmts, tail) => {
            let mut local = env.clone();
            for stmt in stmts {
                match stmt {
                    Stmt::Let {
                        pat: Pat::Bind(name),
                        value,
                        ..
                    } => {
                        let v = eval_expr(value, &local);
                        local.insert(name.clone(), v);
                    }
                    other => panic!("unsupported stmt in mini evaluator: {other:?}"),
                }
            }
            eval_expr(tail, &local)
        }
        ExprKind::Binary(op, lhs, rhs) => match (op, eval_expr(lhs, env), eval_expr(rhs, env)) {
            (BinOp::Arith(Arith::Sub, Num::Int), EvalOut::Int(a), EvalOut::Int(b)) => {
                EvalOut::Int(a - b)
            }
            (BinOp::Arith(Arith::Add, Num::Int), EvalOut::Int(a), EvalOut::Int(b)) => {
                EvalOut::Int(a + b)
            }
            (BinOp::Arith(Arith::Mul, Num::Int), EvalOut::Int(a), EvalOut::Int(b)) => {
                EvalOut::Int(a * b)
            }
            (BinOp::Eq | BinOp::Same, EvalOut::Int(a), EvalOut::Int(b)) => EvalOut::Bool(a == b),
            other => panic!("unsupported binary op: {other:?}"),
        },
        ExprKind::Lambda { params, body } if params.is_empty() => eval_expr(body, env),
        other => panic!("unsupported expr in mini evaluator: {other:?}"),
    }
}

pub(super) fn find_value_item<'a>(
    module: &'a Module,
    wanted: &str,
) -> (&'a [String], &'a [String], &'a Expr) {
    module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Value {
                name,
                type_params,
                dicts,
                body,
                ..
            } if name == wanted => Some((type_params.as_slice(), dicts.as_slice(), body)),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing value item `{wanted}`"))
}

const EXPLICIT_SOURCE: &str = "\
module ExplicitDicts exposing (..)

class Tag a =
  tag : a -> String

class Order a =
  cmp : a -> a -> Int
  label : a -> String

tag_alpha : Tag.Dict Int
let tag_alpha = Tag.dictionary { tag = fun _ -> \"ALPHA\" }

tag_beta : Tag.Dict Int
let tag_beta = Tag.dictionary { tag = fun _ -> \"BETA\" }

order_asc : Order.Dict Int
let order_asc = Order.dictionary {
  cmp = fun x y ->
    let d = x - y
    d * 2
  label = fun _ -> \"asc\"
}

order_desc : Order.Dict Int
let order_desc = Order.dictionary {
  label = fun _ -> \"desc\"
  cmp = fun a b ->
    let d = b - a
    d * 2
}

order_asc_reordered : Order.Dict Int
let order_asc_reordered = Order.dictionary {
  label = fun _ -> \"asc\"
  cmp = fun left right ->
    let diff = left - right
    diff * 2
}
";

#[test]
fn two_explicit_dictionaries_same_constraint_produce_distinct_static_identities_and_outputs() {
    let (module, _) = check_text("ExplicitDicts", EXPLICIT_SOURCE).expect("checked explicit dicts");
    let provenance = std_provenance(&[("ExplicitDicts", "workspace:explicit")]);
    let tag_class = def_id(
        "workspace:explicit",
        "ExplicitDicts",
        Namespace::Type,
        "Tag",
        Decl::Class,
    );
    let int_args = [Type::con("Prelude", "Int")];
    let no_supers = BTreeMap::new();
    let (tp_a, d_a, body_a) = find_value_item(&module, "tag_alpha");
    let (tp_b, d_b, body_b) = find_value_item(&module, "tag_beta");
    let alpha_def = def_id(
        "workspace:explicit",
        "ExplicitDicts",
        Namespace::Value,
        "tag_alpha",
        Decl::Let,
    );
    let beta_def = def_id(
        "workspace:explicit",
        "ExplicitDicts",
        Namespace::Value,
        "tag_beta",
        Decl::Let,
    );
    let tag_fp = |id: DefId, tp: &[String], d: &[String], body: &Expr| {
        canonical_explicit_dictionary(
            &ExplicitDictionaryInput {
                def_id: Some(id),
                class: Some(tag_class.clone()),
                type_args: &int_args,
                type_params: tp,
                dicts: d,
                body,
                resolved_supers: &no_supers,
            },
            &provenance,
        )
        .expect("explicit dict fingerprint")
    };

    let fp_alpha = tag_fp(alpha_def.clone(), tp_a, d_a, body_a);
    let fp_beta = tag_fp(beta_def, tp_b, d_b, body_b);
    assert_instance_round_trip(&fp_alpha);
    assert_instance_round_trip(&fp_beta);
    assert_ne!(fp_alpha.hash(), fp_beta.hash());

    // In-place body edit keeps declaration EvidenceHash stable while updating concrete InstanceHash.
    let scope = EvidenceScope::new();
    let decl_ev = canonical_evidence(
        &EvidenceInput::Value {
            module: "ExplicitDicts".into(),
            name: "tag_alpha".into(),
            def_id: Some(alpha_def.clone()),
            type_args: int_args.to_vec(),
            witnesses: vec![],
        },
        &scope,
        &provenance,
    )
    .expect("decl_ev");
    assert_evidence_round_trip(&decl_ev);
    let fp_alpha_edited = tag_fp(alpha_def, tp_b, d_b, body_b);
    assert_ne!(fp_alpha.hash(), fp_alpha_edited.hash());

    let dec_a =
        CanonicalInstance::decode(fp_alpha.bytes(), DecodeLimits::DEFAULT).expect("decode alpha");
    let dec_b =
        CanonicalInstance::decode(fp_beta.bytes(), DecodeLimits::DEFAULT).expect("decode beta");
    assert_ne!(dec_a.method("tag"), dec_b.method("tag"));
    assert_eq!(
        eval_dict_method(body_a, "tag", &[EvalOut::Int(7)]),
        EvalOut::Str("ALPHA".into())
    );
    assert_eq!(
        eval_dict_method(body_b, "tag", &[EvalOut::Int(7)]),
        EvalOut::Str("BETA".into())
    );

    let spec_alpha = DictionaryEvidence::Static {
        declaration: decl_ev.hash(),
        implementation: fp_alpha.hash(),
    };
    let beta_decl = canonical_dict_evidence(
        &Dict::Value {
            module: "ExplicitDicts".into(),
            name: "tag_beta".into(),
        },
        &scope,
        &provenance,
    )
    .expect("beta decl");
    let spec_beta = DictionaryEvidence::Static {
        declaration: beta_decl.hash(),
        implementation: fp_beta.hash(),
    };
    assert!(spec_alpha.is_static());
    assert_ne!(spec_alpha, spec_beta);
}

#[test]
fn explicit_dictionary_reordering_alpha_renaming_and_distinct_order_outputs() {
    let (module, _) = check_text("ExplicitDicts", EXPLICIT_SOURCE).expect("checked explicit dicts");
    let provenance = std_provenance(&[("ExplicitDicts", "workspace:explicit")]);
    let order_class = def_id(
        "workspace:explicit",
        "ExplicitDicts",
        Namespace::Type,
        "Order",
        Decl::Class,
    );
    let int_args = [Type::con("Prelude", "Int")];
    let no_supers = BTreeMap::new();

    let (tp_asc, d_asc, body_asc) = find_value_item(&module, "order_asc");
    let (tp_desc, d_desc, body_desc) = find_value_item(&module, "order_desc");
    let (tp_reord, d_reord, body_reord) = find_value_item(&module, "order_asc_reordered");

    let fp = |tp: &[String], d: &[String], body: &Expr| {
        canonical_explicit_dictionary(
            &ExplicitDictionaryInput {
                def_id: None,
                class: Some(order_class.clone()),
                type_args: &int_args,
                type_params: tp,
                dicts: d,
                body,
                resolved_supers: &no_supers,
            },
            &provenance,
        )
        .expect("explicit dict fingerprint")
    };
    let fp_asc = fp(tp_asc, d_asc, body_asc);
    let fp_asc_reord = fp(tp_reord, d_reord, body_reord);
    let fp_desc = fp(tp_desc, d_desc, body_desc);

    assert_instance_round_trip(&fp_asc);
    assert_instance_round_trip(&fp_desc);
    assert_eq!(fp_asc.bytes(), fp_asc_reord.bytes());
    assert_ne!(fp_asc.hash(), fp_desc.hash());

    let dec_asc = CanonicalInstance::decode(fp_asc.bytes(), DecodeLimits::DEFAULT).expect("asc");
    let dec_desc = CanonicalInstance::decode(fp_desc.bytes(), DecodeLimits::DEFAULT).expect("desc");
    assert_ne!(dec_asc.method("cmp"), dec_desc.method("cmp"));
    assert_ne!(dec_asc.method("label"), dec_desc.method("label"));
    assert_eq!(
        eval_dict_method(body_asc, "cmp", &[EvalOut::Int(2), EvalOut::Int(9)]),
        EvalOut::Int(-14)
    );
    assert_eq!(
        eval_dict_method(body_desc, "cmp", &[EvalOut::Int(2), EvalOut::Int(9)]),
        EvalOut::Int(14)
    );
}
