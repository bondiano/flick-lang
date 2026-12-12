//! Tests for explicit type-relation witnesses, positional binder substitutions, and
//! generative module-application provenance in dictionary evidence.

use std::collections::BTreeMap;

use flick_ir::Dict;

use crate::iface::{Decl, Namespace};
use crate::types::{Binder, Kind, Ownership, Type};

use super::{assert_evidence_round_trip, def_id, std_provenance};
use crate::ir::identity::{
    EvidenceInput, EvidenceScope, ModuleId, ModuleIdentity, TypeRelationWitness,
    canonical_dict_evidence, canonical_evidence, substitutions_for_binders,
};

#[test]
fn substitutions_and_type_relation_witnesses_canonicalize_deterministically() {
    let vars_a = vec![
        Binder::with_ownership("a".into(), Kind::Type, Ownership::Unrestricted),
        Binder::with_ownership("b".into(), Kind::Type, Ownership::Unrestricted),
    ];
    let vars_b = vec![
        Binder::with_ownership("key".into(), Kind::Type, Ownership::Unrestricted),
        Binder::with_ownership("val".into(), Kind::Type, Ownership::Unrestricted),
    ];
    let subst_a = substitutions_for_binders(
        &vars_a,
        &[
            ("b".into(), Type::con("Prelude", "String")),
            ("a".into(), Type::con("Prelude", "Int")),
        ],
    )
    .expect("subst_a");
    let subst_b = substitutions_for_binders(
        &vars_b,
        &[
            ("key".into(), Type::con("Prelude", "Int")),
            ("val".into(), Type::con("Prelude", "String")),
        ],
    )
    .expect("subst_b");
    assert_eq!(subst_a, subst_b);

    let provenance = std_provenance(&[("App.Rel", "workspace:rel")]);
    let scope = EvidenceScope::new();
    let class_id = def_id(
        "workspace:rel",
        "App.Rel",
        Namespace::Type,
        "Convert",
        Decl::Class,
    );
    let make_with_witness = |w: TypeRelationWitness| EvidenceInput::Instance {
        module: "App.Rel".into(),
        name: "Convert Int String".into(),
        class: Some(class_id.clone()),
        type_args: vec![Type::con("Prelude", "Int"), Type::con("Prelude", "String")],
        substitutions: subst_a.clone(),
        witnesses: vec![w],
        args: vec![],
    };

    let eq_is = canonical_evidence(
        &make_with_witness(TypeRelationWitness::TypeEq {
            lhs: Type::con("Prelude", "Int"),
            rhs: Type::con("Prelude", "String"),
        }),
        &scope,
        &provenance,
    )
    .expect("eq_is");
    let eq_si = canonical_evidence(
        &make_with_witness(TypeRelationWitness::TypeEq {
            lhs: Type::con("Prelude", "String"),
            rhs: Type::con("Prelude", "Int"),
        }),
        &scope,
        &provenance,
    )
    .expect("eq_si");
    assert_evidence_round_trip(&eq_is);
    assert_ne!(eq_is.hash(), eq_si.hash());

    let fundep = canonical_evidence(
        &make_with_witness(TypeRelationWitness::Fundep {
            class: class_id.clone(),
            determining: vec![Type::con("Prelude", "Int")],
            determined: vec![Type::con("Prelude", "String")],
        }),
        &scope,
        &provenance,
    )
    .expect("fundep");
    assert_evidence_round_trip(&fundep);
    assert_ne!(fundep.hash(), eq_is.hash());

    let rel_a = canonical_evidence(
        &make_with_witness(TypeRelationWitness::Relation {
            constraint: Type::con("App.Rel", "Project"),
            labels: vec!["z".into(), "a".into()],
        }),
        &scope,
        &provenance,
    )
    .expect("rel_a");
    let rel_b = canonical_evidence(
        &make_with_witness(TypeRelationWitness::Relation {
            constraint: Type::con("App.Rel", "Project"),
            labels: vec!["a".into(), "z".into()],
        }),
        &scope,
        &provenance,
    )
    .expect("rel_b");
    assert_evidence_round_trip(&rel_a);
    assert_eq!(rel_a.bytes(), rel_b.bytes());
}

#[test]
fn generative_module_application_evidence_survives_loader_renumbering() {
    let scope = EvidenceScope::new();
    let template = ModuleId::try_new("lib@1.0.0", "Make").expect("template");
    let site_a = ModuleId::try_new("workspace:app", "App.SiteA").expect("site_a");
    let site_b = ModuleId::try_new("workspace:app", "App.SiteB").expect("site_b");

    let prov_1 = BTreeMap::from([(
        "HomExpression1".to_owned(),
        ModuleIdentity::Application {
            template: template.clone(),
            site: site_a.clone(),
        },
    )]);
    let prov_99 = BTreeMap::from([(
        "HomExpression99".to_owned(),
        ModuleIdentity::Application {
            template: template.clone(),
            site: site_a,
        },
    )]);
    let prov_site_b = BTreeMap::from([(
        "HomExpression1".to_owned(),
        ModuleIdentity::Application {
            template,
            site: site_b,
        },
    )]);

    let d1 = Dict::Instance {
        module: "HomExpression1".into(),
        name: "Eq Token".into(),
        args: vec![],
    };
    let d99 = Dict::Instance {
        module: "HomExpression99".into(),
        name: "Eq Token".into(),
        args: vec![],
    };
    let ev_site_a_1 = canonical_dict_evidence(&d1, &scope, &prov_1).expect("site_a_1");
    let ev_site_a_99 = canonical_dict_evidence(&d99, &scope, &prov_99).expect("site_a_99");
    let ev_site_b = canonical_dict_evidence(&d1, &scope, &prov_site_b).expect("site_b");
    assert_evidence_round_trip(&ev_site_a_1);
    assert_eq!(ev_site_a_1.bytes(), ev_site_a_99.bytes());
    assert_eq!(ev_site_a_1.hash(), ev_site_a_99.hash());
    assert_ne!(ev_site_a_1.hash(), ev_site_b.hash());
}
