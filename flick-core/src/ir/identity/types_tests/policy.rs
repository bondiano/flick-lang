//! Non-shareable rejection policy and logical provenance tests for canonical types.

use std::collections::BTreeMap;
use std::sync::Arc;

use crate::types::{
    ArrowStage, Atom, Body, Effects, Elem, Form, Kind, MetaOccurrence, Op, ParamName, Pat, Row,
    Scope, Term, Type, TypeDef,
};

use super::super::{
    ModuleId, ModuleIdentity, NonCanonical, canonical_type, canonical_type_def,
    canonical_type_with_provenance,
};
use super::{assert_same_type, binder, unit_ty};

#[test]
fn rejects_all_non_canonical_meta_skolem_and_error_nodes() {
    let meta = Type::Meta(MetaOccurrence::legacy(7));
    let meta_atom = Atom::Meta(MetaOccurrence::legacy(3));
    let skolem = Type::Skolem(5);
    let skolem_atom = Atom::Skolem(2);
    let kind_meta = Kind::Meta(MetaOccurrence::legacy(1));

    // Top-level and nested Type::Meta, Type::Skolem, Type::Error.
    assert_eq!(canonical_type(&meta), Err(NonCanonical::UnresolvedMeta));
    assert_eq!(canonical_type(&skolem), Err(NonCanonical::Skolem));
    assert_eq!(canonical_type(&Type::Error), Err(NonCanonical::Error));

    // Inside Effects.provides and Type::Union.
    let provides_meta = Type::Fun {
        param_name: ParamName::none(),
        param: Box::new(unit_ty()),
        effects: Some(Box::new(Effects {
            provides: Some(meta.clone()),
            ..Effects::new(Type::empty_row(), Type::empty_row())
        })),
        stage: ArrowStage::Pure,
        result: Box::new(unit_ty()),
    };
    assert_eq!(
        canonical_type(&provides_meta),
        Err(NonCanonical::UnresolvedMeta)
    );
    assert_eq!(
        canonical_type(&Type::Union(Box::new(Type::empty_row()), Box::new(meta))),
        Err(NonCanonical::UnresolvedMeta)
    );

    // Kind::Meta on Forall binder and TypeDef.
    let forall_kind_meta = Type::Forall {
        vars: vec![binder("a", kind_meta.clone())],
        constraints: vec![],
        body: Box::new(Type::Var("a".into())),
    };
    assert_eq!(
        canonical_type(&forall_kind_meta),
        Err(NonCanonical::UnresolvedMeta)
    );
    let def_kind_meta = TypeDef::of(kind_meta, Form::Error);
    assert_eq!(
        canonical_type_def(&def_kind_meta),
        Err(NonCanonical::UnresolvedMeta)
    );

    // Atom::Meta and Atom::Skolem inside rows and Without.gone.
    for (atom, expected) in [
        (meta_atom, NonCanonical::UnresolvedMeta),
        (skolem_atom, NonCanonical::Skolem),
    ] {
        for elem in [
            Elem::Capture(atom.clone()),
            Elem::Error(atom.clone()),
            Elem::Service(atom.clone()),
            Elem::Provided(Box::new(Elem::Service(atom))),
        ] {
            let in_row = Type::Row(Row::closed(vec![(elem.clone(), unit_ty())]));
            assert_eq!(canonical_type(&in_row), Err(expected.clone()));
            let in_without = Type::Without {
                row: Box::new(Type::Var("r".into())),
                gone: vec![elem],
            };
            assert_eq!(canonical_type(&in_without), Err(expected.clone()));
        }
    }

    // Unresolved Nat/Int subtraction meta placeholder (`?0`) inside a TypeLet body.
    let unresolved_sub = TypeDef::of(
        Kind::Fun(Box::new(Kind::Nat), Box::new(Kind::Nat)),
        Form::TypeLet {
            params: vec!["n".into()],
            body: Some(Arc::new(Body {
                params: vec![Pat::Var],
                term: Term::Op(
                    Op::Sub,
                    Arc::new(Term::Var(0)),
                    Arc::new(Term::Var(0)),
                    "?0".into(),
                ),
                at: None,
                branches: Vec::new(),
                calls: Vec::new(),
            })),
            recursive: false,
        },
    );
    assert_eq!(
        canonical_type_def(&unresolved_sub),
        Err(NonCanonical::UnresolvedMeta)
    );

    // Fresh Scope handle allocation does not affect canonical equality on Exists.
    let exists_1 = Type::Exists {
        scope: Scope::default(),
        binder: "K".into(),
        contract: Box::new(Type::con("App", "Sig")),
        body: Box::new(Type::con("$exists:K", "T")),
    };
    let exists_2 = Type::Exists {
        scope: Scope::default(),
        binder: "K".into(),
        contract: Box::new(Type::con("App", "Sig")),
        body: Box::new(Type::con("$exists:K", "T")),
    };
    assert_same_type(&exists_1, &exists_2);
}

#[test]
fn provenance_distinguishes_packages_and_ignores_application_serial_renumbering() {
    let token_a = Type::con("Parent.HomExpression1", "Token");
    let token_b = Type::con("Parent.HomExpression9", "Token");
    let app_site_a = ModuleIdentity::Application {
        template: ModuleId::try_new("lib@1.0.0", "Lib.Make").expect("tpl"),
        site: ModuleId::try_new("workspace:app", "App.SiteA").expect("site"),
    };
    let app_site_b = ModuleIdentity::Application {
        template: ModuleId::try_new("lib@1.0.0", "Lib.Make").expect("tpl"),
        site: ModuleId::try_new("workspace:app", "App.SiteB").expect("site"),
    };
    let prov_1 = BTreeMap::from([("Parent.HomExpression1".into(), app_site_a.clone())]);
    let prov_9 = BTreeMap::from([("Parent.HomExpression9".into(), app_site_a)]);
    let prov_site_b = BTreeMap::from([("Parent.HomExpression1".into(), app_site_b)]);

    let h1 = canonical_type_with_provenance(&token_a, &prov_1).expect("prov 1");
    let h9 = canonical_type_with_provenance(&token_b, &prov_9).expect("prov 9");
    let hb = canonical_type_with_provenance(&token_a, &prov_site_b).expect("prov site b");
    assert_eq!(h1.bytes(), h9.bytes());
    assert_eq!(h1.hash(), h9.hash());
    assert_ne!(h1.hash(), hb.hash());

    assert_eq!(
        canonical_type_with_provenance(&token_a, &BTreeMap::new()),
        Err(NonCanonical::MissingProvenance(
            "Parent.HomExpression1".into()
        ))
    );

    // Two distinct packages defining the same module name produce distinct TypeHashes.
    let pkg_a = BTreeMap::from([(
        "App.Ids".into(),
        ModuleIdentity::Source(ModuleId::try_new("pkg-a@1.0.0", "App.Ids").expect("pkg a")),
    )]);
    let pkg_b = BTreeMap::from([(
        "App.Ids".into(),
        ModuleIdentity::Source(ModuleId::try_new("pkg-b@1.0.0", "App.Ids").expect("pkg b")),
    )]);
    let user_id = Type::con("App.Ids", "UserId");
    assert_ne!(
        canonical_type_with_provenance(&user_id, &pkg_a)
            .expect("pkg a hash")
            .hash(),
        canonical_type_with_provenance(&user_id, &pkg_b)
            .expect("pkg b hash")
            .hash()
    );

    // Compiler-internal `$storage` modules do not require entries in `provenance`.
    let storage_state = Type::Fun {
        param_name: ParamName::none(),
        param: Box::new(unit_ty()),
        effects: Some(Box::new(Effects::new(
            Type::Row(Row::closed(vec![(
                Elem::named("$storage.State"),
                Type::app(Type::con("$storage", "State"), Type::Var("s".into())),
            )])),
            Type::empty_row(),
        ))),
        stage: ArrowStage::Pure,
        result: Box::new(unit_ty()),
    };
    let prov_std = BTreeMap::from([(
        "Prelude".into(),
        ModuleIdentity::Source(ModuleId::try_new("std", "Prelude").expect("std")),
    )]);
    assert!(canonical_type_with_provenance(&storage_state, &prov_std).is_ok());
}
