//! A polymorphic record operand is instantiated consistently across its survivors.

use std::collections::BTreeSet;

use super::{at, program, validate};
use crate::{Expr, ExprKind, FileId, IrType, Lit, Param, Pat, Span, Stage, TypeInterner, TypeRef};

fn overlay(input: TypeRef, result: TypeRef) -> crate::Program {
    let span = Span::new(FileId::new(0), 0, 0);
    let mut types = TypeInterner::new();
    let int = types.named("Prelude", "Int", Vec::new());
    let right = types.record(vec![("unused".into(), int)], None);
    program(at(ExprKind::Lambda {
        params: vec![Param {
            pat: Pat::Bind("input".into()),
            stage: Stage::Pure,
            ty: Some(input.clone()),
            binder_types: vec![("input".into(), input.clone())],
        }],
        body: Box::new(Expr::with_ty(
            ExprKind::RecordOverlay(
                Box::new(Expr::with_ty(
                    ExprKind::Local("input".into()),
                    span,
                    Some(input),
                )),
                Box::new(Expr::with_ty(
                    ExprKind::Record(vec![("unused".into(), at(ExprKind::Lit(Lit::Int(1))))]),
                    span,
                    Some(right),
                )),
            ),
            span,
            Some(result),
        )),
    }))
}

fn quantified(body: TypeRef) -> TypeRef {
    TypeRef::new(IrType::Forall {
        vars: vec!["a".into(), "b".into()],
        constraints: Vec::new(),
        body,
    })
}

#[test]
fn polymorphic_overlay_keeps_one_instantiation_for_all_surviving_fields() {
    let mut types = TypeInterner::new();
    let a = types.var("a");
    let b = types.var("b");
    let input = quantified(types.record(
        vec![
            ("unused".into(), b),
            ("x".into(), a.clone()),
            ("y".into(), a),
        ],
        None,
    ));
    let int = types.named("Prelude", "Int", Vec::new());
    let string = types.named("Prelude", "String", Vec::new());
    let files = BTreeSet::from([FileId::new(0)]);
    for (y, valid) in [(int.clone(), true), (string, false)] {
        let result = types.record(
            vec![
                ("unused".into(), int.clone()),
                ("x".into(), int.clone()),
                ("y".into(), y),
            ],
            None,
        );
        let errors = validate(&overlay(input.clone(), result), &|_| false, &files);
        if valid {
            assert!(errors.is_empty(), "{errors:?}");
        } else {
            assert!(
                errors.iter().any(|e| e.contains("record overlay fields")),
                "{errors:?}"
            );
        }
    }
    let missing = types.record(vec![("unused".into(), int)], None);
    let errors = validate(&overlay(input, missing), &|_| false, &files);
    assert!(
        errors
            .iter()
            .any(|e| e.contains("omits guaranteed field `x`")),
        "{errors:?}"
    );
}

#[test]
fn a_forall_wrapper_does_not_make_a_scalar_or_function_a_record() {
    let mut types = TypeInterner::new();
    let int = types.named("Prelude", "Int", Vec::new());
    let function = TypeRef::new(IrType::Fun {
        param: int.clone(),
        stage: Stage::Pure,
        result: int.clone(),
    });
    let result = types.record(vec![("unused".into(), int.clone())], None);
    let files = BTreeSet::from([FileId::new(0)]);
    for input in [int, function] {
        let errors = validate(
            &overlay(quantified(input), result.clone()),
            &|_| false,
            &files,
        );
        assert!(
            errors.iter().any(|e| e.contains("non-record type")),
            "{errors:?}"
        );
    }
}

fn forall(vars: &[&str], body: TypeRef) -> TypeRef {
    TypeRef::new(IrType::Forall {
        vars: vars.iter().map(|name| (*name).to_owned()).collect(),
        constraints: Vec::new(),
        body,
    })
}

#[test]
fn overwritten_binders_do_not_need_to_appear_in_the_result_scheme() {
    let mut types = TypeInterner::new();
    let a = types.var("a");
    let b = types.var("b");
    let c = types.var("c");
    let int = types.named("Prelude", "Int", Vec::new());
    let input = forall(
        &["a", "b"],
        types.record(vec![("unused".into(), b), ("x".into(), a)], None),
    );
    let result = forall(
        &["c"],
        types.record(vec![("unused".into(), int.clone()), ("x".into(), c)], None),
    );
    let files = BTreeSet::from([FileId::new(0)]);
    let errors = validate(&overlay(input, result.clone()), &|_| false, &files);
    assert!(errors.is_empty(), "{errors:?}");
    let input = types.record(vec![("x".into(), int)], None);
    let errors = validate(&overlay(input, result), &|_| false, &files);
    assert!(
        errors.iter().any(|e| e.contains("record overlay fields")),
        "{errors:?}"
    );
}

#[test]
fn nested_field_binders_remain_rigid_and_cannot_escape_into_outer_parameters() {
    let mut types = TypeInterner::new();
    let a = types.var("a");
    let b = types.var("b");
    let c = types.var("c");
    let int = types.named("Prelude", "Int", Vec::new());
    let arrow = |param, result| {
        TypeRef::new(IrType::Fun {
            param,
            stage: Stage::Pure,
            result,
        })
    };
    let field = forall(&["b"], arrow(a.clone(), arrow(b, a)));
    let input = forall(&["a"], types.record(vec![("f".into(), field)], None));
    let files = BTreeSet::from([FileId::new(0)]);
    for (outer, valid) in [(int.clone(), true), (c.clone(), false)] {
        let field = forall(&["c"], arrow(outer.clone(), arrow(c.clone(), outer)));
        let result = types.record(
            vec![("f".into(), field), ("unused".into(), int.clone())],
            None,
        );
        let errors = validate(&overlay(input.clone(), result), &|_| false, &files);
        if valid {
            assert!(errors.is_empty(), "{errors:?}");
        } else {
            assert!(
                errors.iter().any(|e| e.contains("record overlay fields")),
                "{errors:?}"
            );
        }
    }
    let boolean = types.named("Prelude", "Bool", Vec::new());
    let field = arrow(int.clone(), arrow(boolean, int.clone()));
    let result = types.record(vec![("f".into(), field), ("unused".into(), int)], None);
    let errors = validate(&overlay(input, result), &|_| false, &files);
    assert!(errors.is_empty(), "monomorphic nested field: {errors:?}");
}

#[test]
fn polymorphic_nested_record_tails_are_instantiated_consistently() {
    let mut types = TypeInterner::new();
    let int = types.named("Prelude", "Int", Vec::new());
    let boolean = types.named("Prelude", "Bool", Vec::new());
    let field = types.record(vec![("x".into(), int.clone())], Some("r".into()));
    let input = forall(&["r"], types.record(vec![("nested".into(), field)], None));
    let field = types.record(vec![("x".into(), int.clone()), ("y".into(), boolean)], None);
    let result = types.record(vec![("nested".into(), field), ("unused".into(), int)], None);
    let files = BTreeSet::from([FileId::new(0)]);
    let errors = validate(&overlay(input, result), &|_| false, &files);
    assert!(errors.is_empty(), "{errors:?}");
}
