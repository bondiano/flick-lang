use super::*;
use crate::types::lang::Lang;
use crate::types::{ArrowStage, Atom, Elided, ParamName};

#[test]
fn show_type_leaves_out_a_capture_still_being_inferred() {
    let t = Type::Captured {
        ty: Box::new(Type::lang(Lang::Int)),
        captures: Box::new(Type::meta(207)),
        value: false,
        elided: Elided::default(),
    };
    assert_eq!(show_type(&t), "Int");
}

#[test]
fn show_type_prints_tail_only_capture_row_without_braces() {
    let tail_only = Type::Bounded {
        ty: Box::new(Type::app(Type::lang(Lang::Option), Type::Var("a".into()))),
        captures: Box::new(Type::Row(Row {
            tail: Some(Box::new(Type::Var("c".into()))),
            ..Row::default()
        })),
    };
    assert_eq!(show_type(&tail_only), "(Option a)^c");

    let with_entry = Type::Captured {
        ty: Box::new(Type::lang(Lang::Int)),
        captures: Box::new(Type::Row(Row {
            entries: vec![(Elem::Capture(Atom::Var("s".into())), Type::Var("s".into()))],
            ..Row::default()
        })),
        value: false,
        elided: Elided::default(),
    };
    assert_eq!(show_type(&with_entry), "Int^{s}");
}

#[test]
fn show_type_prints_named_and_erased_named_parameters() {
    let f = Type::Fun {
        param_name: ParamName::some("needle"),
        param: Box::new(Type::lang(Lang::String)),
        effects: None,
        stage: ArrowStage::Pure,
        result: Box::new(Type::Fun {
            param_name: ParamName::some("haystack"),
            param: Box::new(Type::lang(Lang::String)),
            effects: None,
            stage: ArrowStage::Pure,
            result: Box::new(Type::lang(Lang::Bool)),
        }),
    };
    assert_eq!(
        show_type(&f),
        "(needle : String) -> (haystack : String) -> Bool"
    );

    let erased = Type::Fun {
        param_name: ParamName::some("proof"),
        param: Box::new(Type::Erased(Box::new(Type::con("App", "Eq")))),
        effects: None,
        stage: ArrowStage::Pure,
        result: Box::new(Type::lang(Lang::Int)),
    };
    assert_eq!(show_type(&erased), "erased (proof : Eq) -> Int");
}
