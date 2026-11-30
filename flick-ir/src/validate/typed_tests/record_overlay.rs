//! Typed record overlay validation regressions.

use std::collections::BTreeSet;

use super::{at, program, validate};
use crate::{
    Expr, ExprKind, FileId, ItemKind, Lit, Param, Pat, Program, Span, Stage, TypeDecl, TypeInterner,
};

#[test]
fn record_overlay_validates_the_winning_field_type() {
    let span = Span::new(FileId::new(0), 0, 0);
    let files = BTreeSet::from([FileId::new(0)]);
    let mut t = TypeInterner::new();
    let int = t.named("Prelude", "Int", Vec::new());
    let string = t.named("Prelude", "String", Vec::new());
    let left_ty = t.record(vec![("x".into(), int)], None);
    let right_ty = t.record(vec![("x".into(), string)], None);
    let left = Expr::with_ty(
        ExprKind::Record(vec![("x".into(), at(ExprKind::Lit(Lit::Int(1))))]),
        span,
        Some(left_ty.clone()),
    );
    let right = Expr::with_ty(
        ExprKind::Record(vec![(
            "x".into(),
            at(ExprKind::Lit(Lit::String("new".into()))),
        )]),
        span,
        Some(right_ty.clone()),
    );
    let make = |ty| {
        Expr::with_ty(
            ExprKind::RecordOverlay(Box::new(left.clone()), Box::new(right.clone())),
            span,
            Some(ty),
        )
    };
    assert!(validate(&program(make(right_ty)), &|_| false, &files).is_empty());
    assert!(
        validate(&program(make(left_ty)), &|_| false, &files)
            .iter()
            .any(|problem| problem.contains("record overlay field `x`"))
    );
    let scalar = at(ExprKind::RecordOverlay(
        Box::new(at(ExprKind::Lit(Lit::Int(1)))),
        Box::new(at(ExprKind::Record(Vec::new()))),
    ));
    assert!(
        validate(&program(scalar), &|_| false, &files)
            .iter()
            .any(|problem| problem.contains("non-record"))
    );
}

#[test]
fn record_overlay_checks_guaranteed_fields_with_an_open_right_operand() {
    let span = Span::new(FileId::new(0), 0, 0);
    let files = BTreeSet::from([FileId::new(0)]);
    let mut t = TypeInterner::new();
    let int = t.named("Prelude", "Int", Vec::new());
    let string = t.named("Prelude", "String", Vec::new());
    let left_x = t.record(vec![("x".into(), int.clone())], None);
    let left_keep = t.record(vec![("keep".into(), int)], None);
    let right = t.record(vec![("x".into(), string.clone())], Some("r".into()));
    let only_x = t.record(vec![("x".into(), string)], None);
    let make = |left: crate::TypeRef, result: crate::TypeRef| {
        let params = [("left", left), ("right", right.clone())];
        let body = Expr::with_ty(
            ExprKind::RecordOverlay(
                Box::new(Expr::with_ty(
                    ExprKind::Local("left".into()),
                    span,
                    Some(params[0].1.clone()),
                )),
                Box::new(Expr::with_ty(
                    ExprKind::Local("right".into()),
                    span,
                    Some(params[1].1.clone()),
                )),
            ),
            span,
            Some(result),
        );
        let mut p = program(at(ExprKind::Lambda {
            params: params
                .into_iter()
                .map(|(name, ty)| Param {
                    pat: Pat::Bind(name.into()),
                    stage: Stage::Pure,
                    ty: Some(ty.clone()),
                    binder_types: vec![(name.into(), ty)],
                })
                .collect(),
            body: Box::new(body),
        }));
        let ItemKind::Value { type_params, .. } = &mut p.modules[0].items[0].kind else {
            unreachable!()
        };
        type_params.push("r".into());
        p
    };
    let invalid_type = validate(&make(left_x.clone(), left_x.clone()), &|_| false, &files);
    assert!(
        invalid_type
            .iter()
            .any(|problem| problem.contains("record overlay field `x`")),
        "{invalid_type:?}"
    );
    let missing_field = validate(&make(left_keep, only_x), &|_| false, &files);
    assert!(
        missing_field
            .iter()
            .any(|problem| problem.contains("omits guaranteed field `keep`")),
        "{missing_field:?}"
    );
    assert!(validate(&make(left_x, right.clone()), &|_| false, &files).is_empty());
}

#[test]
fn record_overlay_alias_expansion_fails_closed() {
    let mut t = TypeInterner::new();
    let input = t.named("App.Main", "Alias0", Vec::new());
    let int = t.named("Prelude", "Int", Vec::new());
    let files = BTreeSet::from([FileId::new(0)]);
    let alias = |name, body| TypeDecl {
        name,
        params: Vec::new(),
        error: false,
        constructors: Vec::new(),
        alias: Some(body),
        foreign_forms: Vec::new(),
    };
    for (case, count, target) in [("long scalar chain", 130, int), ("cycle", 1, input.clone())] {
        let aliases = (0..count)
            .map(|index| {
                let body = if index + 1 == count {
                    target.clone()
                } else {
                    t.named("App.Main", format!("Alias{}", index + 1), Vec::new())
                };
                alias(format!("Alias{index}"), body)
            })
            .collect();
        let p = record_overlay_alias_program(aliases, input.clone());
        let problems = validate(&p, &|_| false, &files);
        assert!(
            problems.iter().any(|problem| problem
                .contains("record overlay left operand alias expansion exceeds 128 steps")),
            "{case}: {problems:?}"
        );
    }
    let empty = t.record(Vec::new(), None);
    let p = record_overlay_alias_program(vec![alias("Alias0".into(), empty)], input);
    let problems = validate(&p, &|_| false, &files);
    assert!(problems.is_empty(), "resolved record alias: {problems:?}");
}

fn record_overlay_alias_program(aliases: Vec<TypeDecl>, input: crate::TypeRef) -> Program {
    let span = Span::new(FileId::new(0), 0, 0);
    let mut t = TypeInterner::new();
    let empty = t.record(Vec::new(), None);
    let body = Expr::with_ty(
        ExprKind::RecordOverlay(
            Box::new(Expr::with_ty(
                ExprKind::Local("input".into()),
                span,
                Some(input.clone()),
            )),
            Box::new(Expr::with_ty(
                ExprKind::Record(Vec::new()),
                span,
                Some(empty.clone()),
            )),
        ),
        span,
        Some(empty),
    );
    let mut p = program(at(ExprKind::Lambda {
        params: vec![Param {
            pat: Pat::Bind("input".into()),
            stage: Stage::Pure,
            ty: Some(input.clone()),
            binder_types: vec![("input".into(), input)],
        }],
        body: Box::new(body),
    }));
    p.modules[0].types = aliases;
    p
}

#[test]
fn record_overlay_checks_unannotated_literal_shapes_without_requiring_field_types() {
    let span = Span::new(FileId::new(0), 0, 0);
    let files = BTreeSet::from([FileId::new(0)]);
    let mut types = TypeInterner::new();
    let int = types.named("Prelude", "Int", Vec::new());
    let string = types.named("Prelude", "String", Vec::new());
    let int_record = types.record(vec![("x".into(), int.clone())], None);
    let string_record = types.record(vec![("x".into(), string.clone())], None);
    let impossible = types.record(
        vec![("x".into(), int.clone()), ("missing".into(), string)],
        None,
    );
    let two = || Expr::with_ty(ExprKind::Lit(Lit::Int(2)), span, Some(int.clone()));
    let invalid = validate(
        &overlay_with_unannotated_right(Some(impossible), two()),
        &|_| false,
        &files,
    );
    assert!(
        invalid
            .iter()
            .any(|problem| problem.contains("absent field `missing`")),
        "{invalid:?}"
    );
    let wrong_type = validate(
        &overlay_with_unannotated_right(Some(string_record.clone()), two()),
        &|_| false,
        &files,
    );
    assert!(
        wrong_type
            .iter()
            .any(|problem| problem.contains("record overlay field `x`")),
        "{wrong_type:?}"
    );
    assert!(
        validate(
            &overlay_with_unannotated_right(Some(int_record), two()),
            &|_| false,
            &files
        )
        .is_empty()
    );
    let erased_string = Expr::new(
        ExprKind::If(
            Box::new(at(ExprKind::Lit(Lit::Bool(true)))),
            Box::new(at(ExprKind::Lit(Lit::String("new".into())))),
            Box::new(at(ExprKind::Lit(Lit::String("other".into())))),
        ),
        span,
    );
    assert!(
        validate(
            &overlay_with_unannotated_right(Some(string_record), erased_string),
            &|_| false,
            &files
        )
        .is_empty()
    );
    assert!(
        validate(
            &overlay_with_unannotated_right(None, two()),
            &|_| false,
            &files
        )
        .is_empty()
    );
}

fn overlay_with_unannotated_right(result: Option<crate::TypeRef>, right_value: Expr) -> Program {
    let span = Span::new(FileId::new(0), 0, 0);
    let mut types = TypeInterner::new();
    let int = types.named("Prelude", "Int", Vec::new());
    let left = Expr::with_ty(
        ExprKind::Record(vec![("x".into(), at(ExprKind::Lit(Lit::Int(1))))]),
        span,
        Some(types.record(vec![("x".into(), int)], None)),
    );
    let right = at(ExprKind::Record(vec![("x".into(), right_value)]));
    program(Expr::with_ty(
        ExprKind::RecordOverlay(Box::new(left), Box::new(right)),
        span,
        result,
    ))
}
