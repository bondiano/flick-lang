//! Unit tests for recursive closed ADT Go pointer layouts (`*AR_...` / `*ARI_...`),
//! mutual recursion, non-uniform recursion rejection, and `Option` safety.

use std::collections::BTreeMap;

use flick_backend_support::Known;
use flick_ir::{ConstructorDecl, IrType, Lang, LangItem, Namespace, Rep, TypeDecl, TypeRef};

use super::adt::{AdtShape, AdtSlot, struct_size_align};
use super::go_type::{GoType, OptPayload, OptRepr, TypeDeclInfo, TypeDecls};

fn named_ir(module: &str, name: &str, args: Vec<IrType>) -> IrType {
    IrType::Named {
        module: module.into(),
        name: name.into(),
        args: args.into_iter().map(TypeRef::new).collect(),
    }
}

fn opt_of(inner: IrType) -> IrType {
    named_ir("Prelude", "Option", vec![inner])
}

fn tagged_ctor(name: &str, fields: Vec<IrType>) -> ConstructorDecl {
    ConstructorDecl {
        name: name.into(),
        fields: fields.into_iter().map(TypeRef::new).collect(),
        rep: Rep::Tagged,
        record: None,
        record_written_order: None,
        type_params: vec![],
        existentials: vec![],
        constraints: vec![],
        result_args: None,
    }
}

fn own_decl(decl: &TypeDecl) -> TypeDeclInfo<'_> {
    TypeDeclInfo {
        decl,
        own: true,
        package: None,
        native_repr: false,
    }
}

fn lang_type(role: Lang, name: &str) -> LangItem {
    LangItem {
        lang: role.name().into(),
        module: "Prelude".into(),
        namespace: Namespace::Type,
        name: name.into(),
        package: None,
    }
}

fn adt_lang_items() -> Vec<LangItem> {
    vec![
        lang_type(Lang::Option, "Option"),
        lang_type(Lang::Result, "Result"),
        lang_type(Lang::List, "List"),
        lang_type(Lang::Int, "Int"),
        lang_type(Lang::String, "String"),
        lang_type(Lang::Unit, "Unit"),
    ]
}

#[test]
fn recursive_adt_shape_nil_non_uniform_and_option_safety() {
    let items = adt_lang_items();
    let lang = Known::of(&items);
    let int_ty = named_ir("Prelude", "Int", vec![]);

    let chain_decl = TypeDecl {
        name: "Chain".into(),
        params: vec![],
        error: false,
        alias: None,
        constructors: vec![
            tagged_ctor("End", vec![]),
            tagged_ctor(
                "Link",
                vec![int_ty.clone(), named_ir("App", "Chain", vec![])],
            ),
        ],
        foreign_forms: vec![],
    };

    let nest_decl = TypeDecl {
        name: "Nest".into(),
        params: vec!["a".into()],
        error: false,
        alias: None,
        constructors: vec![
            tagged_ctor("Done", vec![IrType::Var("a".into())]),
            tagged_ctor(
                "Deeper",
                vec![named_ir(
                    "App",
                    "Nest",
                    vec![IrType::Tuple(vec![
                        TypeRef::new(IrType::Var("a".into())),
                        TypeRef::new(IrType::Var("a".into())),
                    ])],
                )],
            ),
        ],
        foreign_forms: vec![],
    };

    let mut decls = TypeDecls::new();
    decls.insert(("App", "Chain"), own_decl(&chain_decl));
    decls.insert(("App", "Nest"), own_decl(&nest_decl));

    let chain = AdtShape::of(&lang, &decls, Some(&named_ir("App", "Chain", vec![])))
        .expect("Chain recursive pointer eligible");
    assert!(chain.is_pointer());
    assert!(!chain.is_go_comparable());
    assert_eq!(chain.go_type(), "*AR_App__Chain");
    assert!(!chain.has_discriminant());
    assert_eq!(
        chain.slots.iter().map(AdtSlot::go_type).collect::<Vec<_>>(),
        vec!["*AR_App__Chain", "int32"]
    );
    assert_eq!(
        struct_size_align(&chain.slots, chain.has_discriminant()),
        (16, 8)
    );
    assert_eq!(
        OptRepr::of(
            &lang,
            &decls,
            Some(&opt_of(named_ir("App", "Chain", vec![])))
        ),
        Some(OptRepr::Flag(OptPayload::Adt(Box::new(chain))))
    );
    assert_eq!(
        AdtShape::of(&lang, &decls, Some(&named_ir("App", "Nest", vec![int_ty]))),
        None
    );
}

#[test]
fn mutually_recursive_adts_upgrade_back_edge_stubs_via_group() {
    let items = adt_lang_items();
    let lang = Known::of(&items);
    let even_decl = TypeDecl {
        name: "Even".into(),
        params: vec![],
        error: false,
        alias: None,
        constructors: vec![
            tagged_ctor("EZero", vec![]),
            tagged_ctor("ESucc", vec![named_ir("App", "Odd", vec![])]),
        ],
        foreign_forms: vec![],
    };
    let odd_decl = TypeDecl {
        name: "Odd".into(),
        params: vec![],
        error: false,
        alias: None,
        constructors: vec![tagged_ctor("OSucc", vec![named_ir("App", "Even", vec![])])],
        foreign_forms: vec![],
    };

    let mut decls = TypeDecls::new();
    decls.insert(("App", "Even"), own_decl(&even_decl));
    decls.insert(("App", "Odd"), own_decl(&odd_decl));

    let even =
        AdtShape::of(&lang, &decls, Some(&named_ir("App", "Even", vec![]))).expect("Even eligible");
    assert_eq!(even.go_type(), "*AR_App__Even");
    assert!(!even.has_discriminant());
    let Some(GoType::Adt(odd)) = even.field_go_type(1, 0) else {
        panic!("expected Odd field GoType");
    };
    assert_eq!(odd.go_type(), "*AR_App__Odd");
    assert!(!odd.variants.is_empty());
    let Some(GoType::Adt(even_back)) = odd.field_go_type(0, 0) else {
        panic!("expected Even back-edge GoType");
    };
    assert_eq!(even_back.go_type(), "*AR_App__Even");
    assert!(
        !even_back.variants.is_empty(),
        "back-edge stub must upgrade from PtrAdtGroup"
    );
    assert!(!even.contains_value());
    assert!(!odd.contains_value());
}

#[test]
fn mutual_recursive_adts_and_tuples_preserve_value_slots_and_subst_invariance() {
    let items = adt_lang_items();
    let lang = Known::of(&items);
    let int_ty = named_ir("Prelude", "Int", vec![]);
    let str_ty = named_ir("Prelude", "String", vec![]);
    let map_ty = named_ir("HashMap", "HashMap", vec![str_ty.clone(), int_ty.clone()]);
    let poly_map_ty = named_ir(
        "HashMap",
        "HashMap",
        vec![str_ty.clone(), IrType::Var("a".into())],
    );

    let val_decl = TypeDecl {
        name: "Val".into(),
        params: vec![],
        error: false,
        alias: None,
        constructors: vec![
            tagged_ctor("VNil", vec![]),
            tagged_ctor("VInt", vec![int_ty.clone()]),
            tagged_ctor(
                "VClos",
                vec![named_ir("App", "Env", vec![]), int_ty.clone()],
            ),
        ],
        foreign_forms: vec![],
    };
    let env_decl = TypeDecl {
        name: "Env".into(),
        params: vec![],
        error: false,
        alias: None,
        constructors: vec![
            tagged_ctor("ERoot", vec![map_ty.clone()]),
            tagged_ctor(
                "EFrame",
                vec![
                    named_ir("App", "Env", vec![]),
                    named_ir("App", "Val", vec![]),
                ],
            ),
        ],
        foreign_forms: vec![],
    };
    let mut decls = TypeDecls::new();
    decls.insert(("App", "Val"), own_decl(&val_decl));
    decls.insert(("App", "Env"), own_decl(&env_decl));

    let val =
        AdtShape::of(&lang, &decls, Some(&named_ir("App", "Val", vec![]))).expect("Val eligible");
    let env =
        AdtShape::of(&lang, &decls, Some(&named_ir("App", "Env", vec![]))).expect("Env eligible");
    assert_eq!(val.go_type(), "*AR_App__Val");
    assert_eq!(env.go_type(), "*AR_App__Env");
    assert!(
        val.contains_value(),
        "Val transitively reaches Env's HashMap Value slot"
    );
    assert!(env.contains_value());

    let tup_ty = IrType::Tuple(vec![
        flick_ir::TypeRef::new(map_ty),
        flick_ir::TypeRef::new(int_ty.clone()),
    ]);
    let poly_tup_ty = IrType::Tuple(vec![
        flick_ir::TypeRef::new(poly_map_ty),
        flick_ir::TypeRef::new(int_ty.clone()),
    ]);
    let tup = super::tuple::TupleShape::of(&lang, &decls, Some(&tup_ty)).expect("ground tuple");
    let poly_tup =
        super::tuple::TupleShape::of(&lang, &decls, Some(&poly_tup_ty)).expect("invariant tuple");
    assert_eq!(
        tup, poly_tup,
        "opaque HashMap tuple must be subst-invariant"
    );
    assert!(tup.contains_value());
    assert_eq!(tup.fields[0], super::tuple::TupleSlot::Value);
    assert_eq!(tup.fields[0].to_go_type(), None);

    let var_tup_ty = IrType::Tuple(vec![
        flick_ir::TypeRef::new(IrType::Var("a".into())),
        flick_ir::TypeRef::new(int_ty),
    ]);
    assert_eq!(
        super::tuple::TupleShape::of(&lang, &decls, Some(&var_tup_ty)),
        None,
        "tuple with type variable must stay erased for substitution invariance"
    );
}

#[test]
fn a_tree_that_lists_boxed_nodes_stays_boxed() {
    let items = adt_lang_items();
    let lang = Known::of(&items);
    let list = |item: IrType| named_ir("Prelude", "List", vec![item]);
    let node = named_ir("App", "Node", vec![]);
    let map = named_ir(
        "HashMap",
        "HashMap",
        vec![named_ir("Prelude", "Int", vec![])],
    );
    let shape = |leaf: IrType, children: IrType| {
        let decl = TypeDecl {
            name: "Node".into(),
            params: vec![],
            error: false,
            alias: None,
            constructors: vec![
                tagged_ctor("Leaf", vec![leaf]),
                tagged_ctor("Branch", vec![children]),
            ],
            foreign_forms: vec![],
        };
        let mut decls = TypeDecls::new();
        decls.insert(("App", "Node"), own_decl(&decl));
        AdtShape::of(&lang, &decls, Some(&node)).map(|shape| shape.go_type())
    };
    let typed = Some("*AR_App__Node".to_owned());
    let int = || named_ir("Prelude", "Int", vec![]);
    assert_eq!(shape(map.clone(), list(node.clone())), None);
    // no boxed value, or no list of nodes
    assert_eq!(shape(int(), list(node.clone())), typed);
    assert_eq!(shape(map, node.clone()), typed);
}

#[test]
fn native_repr_adt_stays_erased_and_becomes_value_slot() {
    let items = adt_lang_items();
    let lang = Known::of(&items);
    let int_ty = named_ir("Prelude", "Int", vec![]);
    let trie_decl = TypeDecl {
        name: "Trie".into(),
        params: vec!["v".into()],
        error: false,
        alias: None,
        constructors: vec![tagged_ctor("Trie", vec![IrType::Var("v".into())])],
        foreign_forms: vec![],
    };
    let trie_ty = named_ir("Trie", "Trie", vec![int_ty.clone()]);
    let box_decl = TypeDecl {
        name: "TrieBox".into(),
        params: vec![],
        error: false,
        alias: None,
        constructors: vec![tagged_ctor("TrieBox", vec![trie_ty.clone(), int_ty])],
        foreign_forms: vec![],
    };
    let mut decls = TypeDecls::new();
    decls.insert(
        ("Trie", "Trie"),
        TypeDeclInfo {
            decl: &trie_decl,
            own: false,
            package: Some("std"),
            native_repr: true,
        },
    );
    assert_eq!(
        AdtShape::of(&lang, &decls, Some(&trie_ty)),
        None,
        "@native when go stdlib ADT must stay erased"
    );
    decls.insert(("App", "TrieBox"), own_decl(&box_decl));
    let boxed = AdtShape::of(&lang, &decls, Some(&named_ir("App", "TrieBox", vec![])))
        .expect("outer ADT holding @native Trie remains closed");
    assert_eq!(boxed.slots[0], AdtSlot::Value);
    assert!(boxed.contains_value());
}

#[test]
fn adt_show_strips_flattened_submodule_prefix() {
    let items = [lang_type(Lang::Int, "Int")];
    let lang = Known::of(&items);
    let int_ty = named_ir("Prelude", "Int", vec![]);
    let pair_decl = TypeDecl {
        name: "Points$Pair".into(),
        params: vec![],
        error: false,
        alias: None,
        constructors: vec![tagged_ctor("Points$Pair", vec![int_ty.clone(), int_ty])],
        foreign_forms: vec![],
    };
    let mut decls = TypeDecls::new();
    decls.insert(("App", "Points$Pair"), own_decl(&pair_decl));
    let shape = AdtShape::of(&lang, &decls, Some(&named_ir("App", "Points$Pair", vec![])))
        .expect("Points$Pair eligible");
    let mut shapes = BTreeMap::new();
    shapes.insert(shape, super::adt::AdtOps::SHOW);
    let emitted = super::adt_emit::file(
        &shapes,
        &super::own::Records::new(),
        &super::own::CtorFields::new(),
    );
    assert!(
        emitted.contains("func Show_A_App__Points_x24_Pair("),
        "{emitted}"
    );
    assert!(emitted.contains("return \"Pair\" + \" \" +"), "{emitted}");
    assert!(!emitted.contains("return \"Points$Pair\""), "{emitted}");
    assert!(!emitted.contains("\"math/big\""), "{emitted}");
}
