//! Unit tests for recursive closed ADT Go pointer layouts (`*AR_...` / `*ARI_...`),
//! mutual recursion, non-uniform recursion rejection, and `Option` safety.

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
}
