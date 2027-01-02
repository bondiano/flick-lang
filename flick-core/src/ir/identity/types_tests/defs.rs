//! Canonicalization tests for existentials, module signatures, `TypeDef`, `Index`/`Term`, and domains.

use std::sync::Arc;

use flick_ir::Lang;

use crate::iface::{Decl, Entity, Export, Namespace};
use crate::types::{
    Abi, ArrowStage, Body, Builtin, Ctor, Effects, Elem, Form, Fun, Fundep, Index, Instance, Kind,
    Lit, ModuleNominalKind, ModuleRequirement, ModuleSignature, Op, OpClass, Operation, Ownership,
    ParamName, Pat, Row, Scope, Term, Type, TypeDef, Variance,
};

use super::super::{
    DefId, TypeId, canonical_export, canonical_instance, canonical_module_signature,
    canonical_type, canonical_type_def,
};
use super::{
    assert_iface_round_trip, assert_same_type, assert_type_round_trip, binder, int_ty, str_ty,
    unit_ty,
};

#[test]
fn existential_dict_and_implicit_kind_binders_alpha_canonicalize() {
    // Existentials: `$exists:K` in Type::Con, Kind::Named, and non-field Elem::Named,
    // while record field `"$exists:K.Field"` remains a literal field label.
    let make_exists = |binder_name: &str| Type::Exists {
        scope: Scope::default(),
        binder: binder_name.into(),
        contract: Box::new(Type::con("App", "Sig")),
        body: Box::new(Type::Forall {
            vars: vec![binder(
                "x",
                Kind::Named {
                    module: format!("$exists:{binder_name}"),
                    name: "Mode".into(),
                },
            )],
            constraints: vec![],
            body: Box::new(Type::Fun {
                param_name: ParamName::none(),
                param: Box::new(Type::Record(Row::closed(vec![(
                    Elem::named("$exists:K.Field"),
                    Type::con(&format!("$exists:{binder_name}"), "Token"),
                )]))),
                effects: Some(Box::new(Effects::new(
                    Type::Row(Row::closed(vec![(
                        Elem::named(format!("$exists:{binder_name}.Tick")),
                        Type::con(&format!("$exists:{binder_name}"), "Tick"),
                    )])),
                    Type::empty_row(),
                ))),
                stage: ArrowStage::Pure,
                result: Box::new(Type::con(&format!("$exists:{binder_name}.Nested"), "Out")),
            }),
        }),
    };
    assert_same_type(&make_exists("K"), &make_exists("Witness"));

    // `$Dict` companion variable follows its class binder.
    let dict_a = Type::Forall {
        vars: vec![
            binder("C", Kind::arrow(Kind::Type, Kind::Constraint)),
            binder("a", Kind::Type),
        ],
        constraints: vec![],
        body: Box::new(Type::app(Type::Var("C$Dict".into()), Type::Var("a".into()))),
    };
    let dict_b = Type::Forall {
        vars: vec![
            binder("Cls", Kind::arrow(Kind::Type, Kind::Constraint)),
            binder("t", Kind::Type),
        ],
        constraints: vec![],
        body: Box::new(Type::app(
            Type::Var("Cls$Dict".into()),
            Type::Var("t".into()),
        )),
    };
    assert_same_type(&dict_a, &dict_b);

    // Implicit `Kind::Var` in `Forall` binders alpha-renames identically.
    let kind_a = Type::Forall {
        vars: vec![
            binder("x", Kind::Var("k".into())),
            binder("y", Kind::List(Box::new(Kind::Var("k".into())))),
        ],
        constraints: vec![],
        body: Box::new(Type::Tuple(vec![
            Type::Var("x".into()),
            Type::Var("y".into()),
        ])),
    };
    let kind_b = Type::Forall {
        vars: vec![
            binder("u", Kind::Var("m".into())),
            binder("v", Kind::List(Box::new(Kind::Var("m".into())))),
        ],
        constraints: vec![],
        body: Box::new(Type::Tuple(vec![
            Type::Var("u".into()),
            Type::Var("v".into()),
        ])),
    };
    assert_same_type(&kind_a, &kind_b);
}

#[test]
fn typedef_alias_type_let_and_class_binders_alpha_canonicalize() {
    // TypeDef parameter alpha-renaming across Alias, Class, TypeLet + Term::Ty holes.
    let alias_a = TypeDef::of(
        Kind::arrow(Kind::Type, Kind::Type),
        Form::Alias {
            params: vec!["a".into()],
            body: Type::Record(Row::closed(vec![(Elem::named("v"), Type::Var("a".into()))])),
            opaque: false,
        },
    );
    let alias_b = TypeDef::of(
        Kind::arrow(Kind::Type, Kind::Type),
        Form::Alias {
            params: vec!["item".into()],
            body: Type::Record(Row::closed(vec![(
                Elem::named("v"),
                Type::Var("item".into()),
            )])),
            opaque: false,
        },
    );
    let da = canonical_type_def(&alias_a).expect("alias a");
    let db = canonical_type_def(&alias_b).expect("alias b");
    assert_iface_round_trip(&da);
    assert_eq!(da.bytes(), db.bytes());
    assert_eq!(da.hash(), db.hash());

    let make_type_let = |param: &str, at: Option<[u32; 2]>, branches: Vec<[u32; 2]>| {
        let body = Body {
            params: vec![Pat::Var],
            term: Term::Ty(
                Type::app(Type::con("Prelude", "List"), Type::Var(param.into())),
                vec![(param.into(), 0)],
            ),
            at,
            branches,
            calls: Vec::new(),
        };
        TypeDef::of(
            Kind::Fun(Box::new(Kind::Type), Box::new(Kind::Type)),
            Form::TypeLet {
                params: vec![param.into()],
                body: Some(Arc::new(body)),
                recursive: false,
            },
        )
    };
    let tl_a = canonical_type_def(&make_type_let("a", Some([1, 5]), vec![[6, 10]])).expect("tl a");
    let tl_b = canonical_type_def(&make_type_let("x", None, Vec::new())).expect("tl b");
    assert_iface_round_trip(&tl_a);
    assert_eq!(tl_a.bytes(), tl_b.bytes());
    assert_eq!(tl_a.hash(), tl_b.hash());

    let make_class = |param: &str, param_ownership: Vec<Ownership>| {
        TypeDef::of(
            Kind::arrow(Kind::Type, Kind::Constraint),
            Form::Class {
                params: vec![param.into()],
                param_ownership,
                supers: vec![Type::app(
                    Type::con("Prelude", "Eq"),
                    Type::Var(param.into()),
                )],
                fundeps: vec![Fundep {
                    from: vec![0],
                    to: vec![0],
                }],
                methods: vec!["show".into()],
                defaults: vec![],
                default_sigs: vec![],
                derive: false,
            },
        )
    };
    let cls_a = canonical_type_def(&make_class("a", vec![])).expect("class a");
    let cls_b =
        canonical_type_def(&make_class("t", vec![Ownership::Unrestricted])).expect("class b");
    assert_eq!(cls_a.bytes(), cls_b.bytes());
    assert_eq!(cls_a.hash(), cls_b.hash());
}

#[test]
fn module_signature_export_and_instance_contracts_canonicalize() {
    let make_sig = |p: &str| ModuleSignature::Parameterized {
        group_size: 1,
        binder: p.into(),
        parameter: Box::new(ModuleSignature::Structure {
            requirements: vec![ModuleRequirement::Type {
                name: "Key".into(),
                params: vec![],
                manifest: None,
                ownership: Ownership::Unrestricted,
            }],
        }),
        result: Box::new(ModuleSignature::Structure {
            requirements: vec![ModuleRequirement::Value {
                name: "id".into(),
                ty: Type::pure_fun(
                    Type::con(&format!("$module:{p}"), "Key"),
                    Type::con(&format!("$module:{p}"), "Key"),
                ),
            }],
        }),
    };
    let sig_a = canonical_module_signature(&make_sig("P")).expect("sig a");
    let sig_b = canonical_module_signature(&make_sig("Arg")).expect("sig b");
    assert_iface_round_trip(&sig_a);
    assert_eq!(sig_a.bytes(), sig_b.bytes());
    assert_eq!(sig_a.hash(), sig_b.hash());

    let base_export = Export {
        entity: Entity {
            module: "App".into(),
            namespace: Namespace::Value,
            name: "f".into(),
        },
        decl: Decl::Let,
        parent: None,
        scheme: Some(int_ty()),
        definition: None,
        blocked: None,
        at: Some([1, 2]),
        via: vec!["Facade".into()],
    };
    let clean_export = Export {
        at: None,
        via: Vec::new(),
        ..base_export.clone()
    };
    assert_eq!(
        canonical_export(&base_export).expect("exp a").hash(),
        canonical_export(&clean_export).expect("exp b").hash()
    );

    let inst_a = Instance {
        implicit: false,
        module: "App".into(),
        name: "Show (List a)".into(),
        vars: vec![binder("a", Kind::Type)],
        context: vec![Type::app(
            Type::con("Prelude", "Show"),
            Type::Var("a".into()),
        )],
        head: Type::app(
            Type::con("Prelude", "Show"),
            Type::app(Type::con("Prelude", "List"), Type::Var("a".into())),
        ),
    };
    let inst_b = Instance {
        name: "Show (List elem)".into(),
        vars: vec![binder("elem", Kind::Type)],
        context: vec![Type::app(
            Type::con("Prelude", "Show"),
            Type::Var("elem".into()),
        )],
        head: Type::app(
            Type::con("Prelude", "Show"),
            Type::app(Type::con("Prelude", "List"), Type::Var("elem".into())),
        ),
        ..inst_a.clone()
    };
    let ia = canonical_instance(&inst_a).expect("inst a");
    let ib = canonical_instance(&inst_b).expect("inst b");
    assert_iface_round_trip(&ia);
    assert_eq!(ia.bytes(), ib.bytes());
    assert_eq!(ia.hash(), ib.hash());
}

#[test]
fn domain_separation_and_index_term_forms() {
    let int_ct = canonical_type(&int_ty()).expect("canonical Int");
    let def_id = DefId::try_new(
        "std",
        Entity {
            module: "Prelude".into(),
            namespace: Namespace::Type,
            name: "Int".into(),
        },
        Decl::Adt,
        None,
    )
    .expect("valid DefId");
    let type_id = TypeId::from_definition(def_id).expect("nominal TypeId");
    assert_ne!(int_ct.hash(), type_id.type_hash());

    let def = TypeDef::of(
        Kind::Type,
        Form::Adt {
            constructors: vec!["Mk".into()],
            abi: Abi::Tagged,
        },
    );
    let def_iface = canonical_type_def(&def).expect("canonical TypeDef");
    assert_ne!(int_ct.interface_hash(), def_iface.hash());

    let complex = Type::Index(Box::new(Index::Apply {
        fun: Fun::Builtin(Builtin::Row(Lang::RowMapTypes)),
        args: vec![
            Type::Index(Box::new(Index::Int(-42))),
            Type::Index(Box::new(Index::Char('λ'))),
            Type::Index(Box::new(Index::List(vec![Type::Symbol("id".into())]))),
            Type::Index(Box::new(Index::Cons(
                Box::new(Type::Index(Box::new(Index::Succ(Box::new(Type::Index(
                    Box::new(Index::Int(0)),
                )))))),
                Box::new(Type::Index(Box::new(Index::List(vec![])))),
            ))),
        ],
    }));
    let ct = canonical_type(&complex).expect("canonical index");
    assert_type_round_trip(&ct);

    let make_term_def = |cmp_op: Op| {
        let term = Term::Local(
            Pat::Var,
            Arc::new(Term::Op(
                Op::Sub,
                Arc::new(Term::Var(0)),
                Arc::new(Term::Lit(Lit::Int(1))),
                "Nat".into(),
            )),
            Arc::new(Term::If(
                Arc::new(Term::Op(
                    cmp_op,
                    Arc::new(Term::Var(0)),
                    Arc::new(Term::Lit(Lit::Int(0))),
                    "Row".into(),
                )),
                Arc::new(Term::Match(
                    Arc::new(Term::Var(0)),
                    vec![
                        (
                            Pat::Or(vec![Pat::Con(Ctor::Zero, vec![]), Pat::Any]),
                            Term::Lit(Lit::Symbol("ok".into())),
                        ),
                        (
                            Pat::Con(Ctor::Succ, vec![Pat::Var]),
                            Term::Lit(Lit::Char('x')),
                        ),
                    ],
                )),
                Arc::new(Term::Lit(Lit::Symbol("no".into()))),
            )),
        );
        TypeDef::of(
            Kind::Fun(Box::new(Kind::Nat), Box::new(Kind::Symbol)),
            Form::TypeLet {
                params: vec!["n".into()],
                body: Some(Arc::new(Body {
                    params: vec![Pat::Var],
                    term,
                    at: None,
                    branches: Vec::new(),
                    calls: Vec::new(),
                })),
                recursive: false,
            },
        )
    };
    let t_eq = canonical_type_def(&make_term_def(Op::Eq)).expect("term eq");
    let t_ne = canonical_type_def(&make_term_def(Op::Ne)).expect("term ne");
    assert_iface_round_trip(&t_eq);
    assert_ne!(t_eq.hash(), t_ne.hash());
}

#[test]
fn kind_and_nominal_module_requirement_forms() {
    let make_kind_def = |param: &str, positive: bool| {
        TypeDef::of(
            Kind::Named {
                module: "App".into(),
                name: "Tree".into(),
            },
            Form::Kind {
                params: vec![(param.into(), positive)],
                members: vec!["Tree".into()],
                member: Some(Kind::arrow(
                    Kind::Var(param.into()),
                    Kind::App(
                        Box::new(Kind::Named {
                            module: "App".into(),
                            name: "Tree".into(),
                        }),
                        Box::new(Kind::Var(param.into())),
                    ),
                )),
            },
        )
    };
    let k_a = canonical_type_def(&make_kind_def("k", true)).expect("kind a");
    let k_b = canonical_type_def(&make_kind_def("elem", true)).expect("kind b");
    let k_neg = canonical_type_def(&make_kind_def("k", false)).expect("kind neg");
    assert_iface_round_trip(&k_a);
    assert_eq!(k_a.bytes(), k_b.bytes());
    assert_ne!(k_a.hash(), k_neg.hash());

    let make_nominal_sig = |p: &str| ModuleSignature::Structure {
        requirements: vec![ModuleRequirement::Nominal {
            name: "Printable".into(),
            category: ModuleNominalKind::Class,
            identity: None,
            definition: Some(Box::new(TypeDef {
                kind: Kind::arrow(Kind::Type, Kind::Constraint),
                form: Form::Class {
                    params: vec![p.into()],
                    param_ownership: vec![],
                    supers: vec![],
                    fundeps: vec![],
                    methods: vec!["render".into()],
                    defaults: vec![],
                    default_sigs: vec![],
                    derive: false,
                },
                variance: vec![Variance::Invariant],
                native: None,
                stores: false,
                waits: vec![],
                ownership: Ownership::Unrestricted,
                capabilities: Vec::new(),
            })),
            methods: vec![(
                "render".into(),
                Type::pure_fun(Type::Var(p.into()), str_ty()),
            )],
        }],
    };
    let nom_a = canonical_module_signature(&make_nominal_sig("a")).expect("nom a");
    let nom_b = canonical_module_signature(&make_nominal_sig("val")).expect("nom b");
    assert_iface_round_trip(&nom_a);
    assert_eq!(nom_a.bytes(), nom_b.bytes());

    let svc = TypeDef::of(
        Kind::Service,
        Form::Service {
            params: vec![],
            operations: vec![Operation {
                name: "op".into(),
                ty: Type::pure_fun(unit_ty(), int_ty()),
                class: OpClass::Tail,
            }],
            effect: false,
        },
    );
    let svc_iface = canonical_type_def(&svc).expect("canonical service");
    assert_iface_round_trip(&svc_iface);
}
