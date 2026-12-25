//! Golden dictionary-evidence, concrete Level-3 instance, and recursive SCC code-group vectors.

use std::collections::BTreeMap;

use flick_ir::{Dict, Expr, ExprKind, FileId, Item, ItemKind, Lit, Span};

use super::{assert_vector_match, load_corpus, vectors_by_id};
use crate::iface::{Decl, Entity, Namespace};
use crate::ir::identity::{
    CodeMemberId, CodeTarget, DefId, EvidenceInput, EvidenceScope, ExplicitDictionaryInput,
    ModuleId, ModuleIdentity, canonical_body, canonical_dict_evidence, canonical_evidence,
    canonical_explicit_dictionary, close_modules, provenance_from_origins,
};
use crate::ir::tests::lower_text;
use crate::types::Type;

const MUTUAL_EVEN: &str =
    "  even : Int -> Bool\n  let even n = if n == 0 then true else odd (n - 1)\n";
const MUTUAL_ODD_V1: &str =
    "  odd : Int -> Bool\n  let odd n = if n == 0 then false else even (n - 1)\n";
const MUTUAL_ODD_V2: &str =
    "  odd : Int -> Bool\n  let odd n = if n == 0 then true else even (n - 1)\n";

fn std_provenance(extra: &[(&str, &str)]) -> BTreeMap<String, ModuleIdentity> {
    let mut map = BTreeMap::from([
        (
            "Prelude".to_owned(),
            ModuleIdentity::Source(ModuleId::try_new("std", "Prelude").expect("Prelude")),
        ),
        (
            "List".to_owned(),
            ModuleIdentity::Source(ModuleId::try_new("std", "List").expect("List")),
        ),
    ]);
    for &(module, pkg) in extra {
        map.insert(
            module.to_owned(),
            ModuleIdentity::Source(ModuleId::try_new(pkg, module).expect("valid module")),
        );
    }
    map
}

#[test]
fn golden_dictionary_evidence_covers_static_dynamic_and_nested_mutations() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);
    let provenance = std_provenance(&[("App.Custom", "workspace:vectors")]);
    let scope_a = EvidenceScope::new()
        .with_givens(["$d0"])
        .with_locals(["opened_mod", "gadt_eq"]);
    let scope_b = EvidenceScope::new()
        .with_givens(["eq_dict"])
        .with_locals(["mod_witness", "ctor_dict"]);

    let dict_cases = [
        (
            "evidence.static_eq_int",
            Dict::Instance {
                module: "Prelude".into(),
                name: "Eq Int".into(),
                args: vec![],
            },
        ),
        ("evidence.dynamic_given_0", Dict::Given("$d0".into())),
        ("evidence.dynamic_field_0", Dict::Field("gadt_eq".into())),
        (
            "evidence.dynamic_opened_1_eq",
            Dict::Opened {
                binder: "opened_mod".into(),
                field: "eq".into(),
            },
        ),
        (
            "evidence.nested_list_eq_prelude",
            Dict::Instance {
                module: "List".into(),
                name: "Eq (List a)".into(),
                args: vec![Dict::Instance {
                    module: "Prelude".into(),
                    name: "Eq Int".into(),
                    args: vec![],
                }],
            },
        ),
        (
            "evidence.nested_list_eq_custom",
            Dict::Instance {
                module: "List".into(),
                name: "Eq (List a)".into(),
                args: vec![Dict::Value {
                    module: "App.Custom".into(),
                    name: "eq_int_alt".into(),
                }],
            },
        ),
    ];
    for (id, dict) in &dict_cases {
        let ev = canonical_dict_evidence(dict, &scope_a, &provenance).expect("canonical evidence");
        assert_vector_match(
            by_id[id],
            ev.bytes(),
            ev.hash().as_bytes(),
            Some(ev.hash().to_wire()),
        );
    }

    let dyn_renamed =
        canonical_dict_evidence(&Dict::Given("eq_dict".into()), &scope_b, &provenance)
            .expect("renamed Given(0)");
    assert_vector_match(
        by_id["evidence.dynamic_given_0"],
        dyn_renamed.bytes(),
        dyn_renamed.hash().as_bytes(),
        Some(dyn_renamed.hash().to_wire()),
    );

    let static_input = EvidenceInput::from_dict(&dict_cases[0].1);
    for fields in [
        vec![
            ("2".into(), EvidenceInput::Field("gadt_eq".into())),
            ("10".into(), static_input.clone()),
            ("02".into(), EvidenceInput::Given("$d0".into())),
        ],
        vec![
            ("02".into(), EvidenceInput::Given("$d0".into())),
            ("2".into(), EvidenceInput::Field("gadt_eq".into())),
            ("10".into(), static_input.clone()),
        ],
    ] {
        let rec_ev = canonical_evidence(
            &EvidenceInput::StructuralRecord {
                class: "Eq".into(),
                fields,
            },
            &scope_a,
            &provenance,
        )
        .expect("structural record");
        assert_vector_match(
            by_id["evidence.structural_record_utf16"],
            rec_ev.bytes(),
            rec_ev.hash().as_bytes(),
            Some(rec_ev.hash().to_wire()),
        );
    }
}

#[test]
fn golden_quantified_evidence_covers_lambdas_abi_and_diamonds() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);
    let provenance = std_provenance(&[]);

    let quant_scope_a = EvidenceScope::new().with_givens(["$both"]);
    let quant_scope_b = EvidenceScope::new().with_givens(["outer_dict"]);
    for (scope, outer, p0, p1) in [
        (&quant_scope_a, "$both", "$q0", "$q1"),
        (&quant_scope_b, "outer_dict", "p_dict", "q_dict"),
    ] {
        let id_lam = Dict::Lambda {
            params: vec![p0.into(), p1.into()],
            body: Box::new(Dict::Apply {
                func: Box::new(Dict::Super {
                    dict: Box::new(Dict::Given(outer.into())),
                    class: "R".into(),
                }),
                args: vec![Dict::Given(p0.into()), Dict::Given(p1.into())],
            }),
        };
        let ev_id = canonical_dict_evidence(&id_lam, scope, &provenance).expect("quant id");
        assert_vector_match(
            by_id["evidence.quant_lambda_identity"],
            ev_id.bytes(),
            ev_id.hash().as_bytes(),
            Some(ev_id.hash().to_wire()),
        );

        let swap_lam = Dict::Lambda {
            params: vec![p0.into(), p1.into()],
            body: Box::new(Dict::Apply {
                func: Box::new(Dict::Super {
                    dict: Box::new(Dict::Given(outer.into())),
                    class: "R".into(),
                }),
                args: vec![Dict::Given(p1.into()), Dict::Given(p0.into())],
            }),
        };
        let ev_swap = canonical_dict_evidence(&swap_lam, scope, &provenance).expect("quant swap");
        assert_vector_match(
            by_id["evidence.quant_lambda_swapped"],
            ev_swap.bytes(),
            ev_swap.hash().as_bytes(),
            Some(ev_swap.hash().to_wire()),
        );
    }

    let diamond_scope = EvidenceScope::new().with_givens(["$both", "$m"]);
    for (id, slot) in [
        ("evidence.quant_diamond_left", "LeftTrans"),
        ("evidence.quant_diamond_right", "RightTrans"),
    ] {
        let dict = Dict::Apply {
            func: Box::new(Dict::Super {
                dict: Box::new(Dict::Super {
                    dict: Box::new(Dict::Given("$both".into())),
                    class: slot.into(),
                }),
                class: "Monad".into(),
            }),
            args: vec![Dict::Given("$m".into())],
        };
        let ev = canonical_dict_evidence(&dict, &diamond_scope, &provenance).expect("diamond");
        assert_vector_match(
            by_id[id],
            ev.bytes(),
            ev.hash().as_bytes(),
            Some(ev.hash().to_wire()),
        );
    }
}

#[test]
fn golden_explicit_dictionary_instances_match_corpus() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);
    let provenance = std_provenance(&[("App.Custom", "workspace:vectors")]);
    let span = Span::new(FileId::new(0), 0, 0);
    let tag_class = DefId::try_new(
        "workspace:vectors",
        Entity {
            module: "App.Custom".into(),
            namespace: Namespace::Type,
            name: "Tag".into(),
        },
        Decl::Class,
        None,
    )
    .expect("Tag class");
    let empty_supers = BTreeMap::new();
    let origins = BTreeMap::from([("Prelude".into(), "std".into())]);

    for (n, body_id, inst_id) in [
        (7, "body.tag_method_7", "instance.explicit_tag_7"),
        (8, "body.tag_method_8", "instance.explicit_tag_8"),
    ] {
        let method_item = Item {
            kind: ItemKind::Value {
                name: "tag".into(),
                type_params: vec![],
                dicts: vec![],
                dict_constraints: vec![],
                ty: None,
                inline: None,
                optimize: None,
                body: Expr::new(ExprKind::Lit(Lit::Int(n)), span),
            },
            span,
        };
        let method_body = canonical_body(&method_item, &origins).expect("method body");
        assert_vector_match(
            by_id[body_id],
            method_body.bytes(),
            method_body.hash().as_bytes(),
            Some(method_body.hash().to_wire()),
        );

        let dict_expr = Expr::new(
            ExprKind::Dictionary(vec![(
                "tag".into(),
                Expr::new(ExprKind::Lit(Lit::Int(n)), span),
            )]),
            span,
        );
        let inst = canonical_explicit_dictionary(
            &ExplicitDictionaryInput {
                def_id: None,
                class: Some(tag_class.clone()),
                type_args: &[Type::con("Prelude", "Int")],
                type_params: &[],
                dicts: &[],
                body: &dict_expr,
                resolved_supers: &empty_supers,
            },
            &provenance,
        )
        .expect("explicit dict");
        assert_vector_match(
            by_id[inst_id],
            inst.bytes(),
            inst.hash().as_bytes(),
            Some(inst.hash().to_wire()),
        );
    }
}

#[test]
fn golden_self_recursive_scc_groups_match_corpus() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);
    let self_src = "\
module SelfRec exposing (fact, caller)
fact : Int -> Int
let rec fact n = if n <= 1 then 1 else n * fact (n - 1)
caller : Int -> Int
let caller n = fact (n + 1)
";
    let self_origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("SelfRec".to_owned(), "workspace:selfrec".to_owned()),
    ]);
    let self_mod = lower_text("SelfRec", self_src).expect("SelfRec");
    for item in &self_mod.items {
        if let ItemKind::Value { name, .. } = &item.kind {
            let body = canonical_body(item, &self_origins).expect("self body");
            let id = format!("rec.self_{name}_body");
            assert_vector_match(
                by_id[id.as_str()],
                body.bytes(),
                body.hash().as_bytes(),
                Some(body.hash().to_wire()),
            );
        }
    }
    let self_closed = close_modules(
        &[self_mod],
        &provenance_from_origins(&self_origins).expect("self provenance"),
    );
    let fact_id = CodeMemberId::value("workspace:selfrec", "SelfRec", "fact");
    let caller_id = CodeMemberId::value("workspace:selfrec", "SelfRec", "caller");
    let fact_ref = self_closed.get(&fact_id).expect("fact ref");
    let caller_ref = self_closed.get(&caller_id).expect("caller ref");
    assert_eq!((fact_ref.member, caller_ref.member), (0, 0));

    let fact_group = self_closed.group(fact_ref.group).expect("fact group");
    let caller_group = self_closed.group(caller_ref.group).expect("caller group");
    assert_eq!(
        fact_group.members()[0].targets,
        vec![CodeTarget::Internal { member: 0 }]
    );
    assert_eq!(
        caller_group.members()[0].targets,
        vec![CodeTarget::External(fact_ref)]
    );
    assert_vector_match(
        by_id["rec.self_fact_group"],
        fact_group.bytes(),
        fact_group.hash().as_bytes(),
        Some(fact_group.hash().to_wire()),
    );
    assert_vector_match(
        by_id["rec.self_caller_group"],
        caller_group.bytes(),
        caller_group.hash().as_bytes(),
        Some(caller_group.hash().to_wire()),
    );
}

#[test]
fn golden_mutual_recursive_scc_groups_cover_reordering_and_mutation() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);
    let mutual_origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("Mutual".to_owned(), "workspace:mutual".to_owned()),
    ]);
    let mutual_prov = provenance_from_origins(&mutual_origins).expect("mutual provenance");
    let even_id = CodeMemberId::value("workspace:mutual", "Mutual", "even");
    let odd_id = CodeMemberId::value("workspace:mutual", "Mutual", "odd");

    for (first, second) in [(MUTUAL_EVEN, MUTUAL_ODD_V1), (MUTUAL_ODD_V1, MUTUAL_EVEN)] {
        let src = format!("module Mutual exposing (even, odd)\nrec {{\n{first}{second}}}\n");
        let module = lower_text("Mutual", &src).expect("Mutual v1");
        for item in &module.items {
            if let ItemKind::Value { name, .. } = &item.kind {
                let body = canonical_body(item, &mutual_origins).expect("body");
                let vec_id = if name == "even" {
                    "rec.mutual_even_body"
                } else {
                    "rec.mutual_odd_body_v1"
                };
                assert_vector_match(
                    by_id[vec_id],
                    body.bytes(),
                    body.hash().as_bytes(),
                    Some(body.hash().to_wire()),
                );
            }
        }
        let closed = close_modules(&[module], &mutual_prov);
        let e_ref = closed.get(&even_id).expect("even ref");
        let o_ref = closed.get(&odd_id).expect("odd ref");
        assert_eq!(e_ref.group, o_ref.group);
        assert_eq!((e_ref.member, o_ref.member), (0, 1));
        let group = closed.group(e_ref.group).expect("mutual v1 group");
        assert_vector_match(
            by_id["rec.mutual_group_v1"],
            group.bytes(),
            group.hash().as_bytes(),
            Some(group.hash().to_wire()),
        );
    }

    let v2_src =
        format!("module Mutual exposing (even, odd)\nrec {{\n{MUTUAL_EVEN}{MUTUAL_ODD_V2}}}\n");
    let v2_mod = lower_text("Mutual", &v2_src).expect("Mutual v2");
    for item in &v2_mod.items {
        if let ItemKind::Value { name, .. } = &item.kind {
            let body = canonical_body(item, &mutual_origins).expect("body v2");
            let vec_id = if name == "even" {
                "rec.mutual_even_body"
            } else {
                "rec.mutual_odd_body_v2"
            };
            assert_vector_match(
                by_id[vec_id],
                body.bytes(),
                body.hash().as_bytes(),
                Some(body.hash().to_wire()),
            );
        }
    }
    let v2_closed = close_modules(&[v2_mod], &mutual_prov);
    let v2_even = v2_closed.get(&even_id).expect("v2 even");
    let v2_odd = v2_closed.get(&odd_id).expect("v2 odd");
    assert_eq!(v2_even.group, v2_odd.group);
    assert_eq!((v2_even.member, v2_odd.member), (0, 1));
    let v2_group = v2_closed.group(v2_even.group).expect("mutual v2 group");
    assert_vector_match(
        by_id["rec.mutual_group_v2"],
        v2_group.bytes(),
        v2_group.hash().as_bytes(),
        Some(v2_group.hash().to_wire()),
    );
    assert_ne!(
        by_id["rec.mutual_group_v1"].digest_hex,
        by_id["rec.mutual_group_v2"].digest_hex
    );
}
