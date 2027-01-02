//! Open-record local scheme validation and shadowed-label record substitution.

use std::collections::BTreeSet;

use super::{at, program, validate};
use crate::{Expr, ExprKind, FileId, Lit, Param, Pat, Span, Stage, Stmt, TypeInterner, TypeRef};

#[test]
#[allow(clippy::too_many_lines)]
fn open_record_local_scheme_validates_fields_and_tail_consistency() {
    let files = BTreeSet::from([FileId::new(0)]);
    let span = Span::new(FileId::new(0), 0, 0);
    let mut t = TypeInterner::new();
    let int = t.named("Prelude", "Int", Vec::new());
    let bool_ty = t.named("Prelude", "Bool", Vec::new());
    let str_ty = t.named("Prelude", "String", Vec::new());
    let var_a = t.var("a");

    let check_local_use = |type_params: Vec<String>, scheme: TypeRef, use_ty: TypeRef| {
        let block = Expr::new(
            ExprKind::Block(
                vec![Stmt::Fun {
                    name: "f".into(),
                    rec: false,
                    type_params,
                    dicts: Vec::new(),
                    dict_constraints: Vec::new(),
                    ty: Some(scheme),
                    value: at(ExprKind::Lambda {
                        params: vec![Param {
                            pat: Pat::Wild,
                            stage: Stage::Pure,
                            ty: None,
                            binder_types: Vec::new(),
                        }],
                        body: Box::new(at(ExprKind::Lit(Lit::Unit))),
                    }),
                }],
                Box::new(Expr::with_ty(
                    ExprKind::Local("f".into()),
                    span,
                    Some(use_ty),
                )),
            ),
            span,
        );
        validate(&program(block), &|_| false, &files)
    };

    // 1. Open-record update scheme `{ id : Int, lead : Bool | r } -> { id : Int, lead : Bool | r }`.
    let open_node = t.record(
        vec![("id".into(), int.clone()), ("lead".into(), bool_ty.clone())],
        Some("r".into()),
    );
    let clear_scheme = t.fun(open_node.clone(), Stage::Pure, open_node);

    // Valid closed instance: `{ commit : Int, id : Int, lead : Bool } -> ...`.
    let closed_node = t.record(
        vec![
            ("commit".into(), int.clone()),
            ("id".into(), int.clone()),
            ("lead".into(), bool_ty.clone()),
        ],
        None,
    );
    assert!(
        check_local_use(
            vec!["r".into()],
            clear_scheme.clone(),
            t.fun(closed_node.clone(), Stage::Pure, closed_node.clone())
        )
        .is_empty()
    );

    // Valid open instance: `{ commit : Int, id : Int, lead : Bool | s } -> ...`.
    let open_inst = t.record(
        vec![
            ("commit".into(), int.clone()),
            ("id".into(), int.clone()),
            ("lead".into(), bool_ty.clone()),
        ],
        Some("s".into()),
    );
    assert!(
        check_local_use(
            vec!["r".into()],
            clear_scheme.clone(),
            t.fun(open_inst.clone(), Stage::Pure, open_inst.clone())
        )
        .is_empty()
    );

    // Missing required field `lead`.
    let missing_lead = t.record(
        vec![("commit".into(), int.clone()), ("id".into(), int.clone())],
        None,
    );
    let errs = check_local_use(
        vec!["r".into()],
        clear_scheme.clone(),
        t.fun(missing_lead.clone(), Stage::Pure, missing_lead),
    );
    assert!(
        errs.iter()
            .any(|e| e.contains("incompatible with bound scheme")),
        "missing required field must be rejected: {errs:?}"
    );

    // Wrong required field type (`id : String` instead of `Int`).
    let wrong_id = t.record(
        vec![
            ("commit".into(), int.clone()),
            ("id".into(), str_ty.clone()),
            ("lead".into(), bool_ty.clone()),
        ],
        None,
    );
    let errs = check_local_use(
        vec!["r".into()],
        clear_scheme.clone(),
        t.fun(wrong_id.clone(), Stage::Pure, wrong_id),
    );
    assert!(
        errs.iter()
            .any(|e| e.contains("incompatible with bound scheme")),
        "wrong field type must be rejected: {errs:?}"
    );

    // Inconsistent tail field type (`commit : Int` in param vs `commit : String` in result).
    let changed_commit = t.record(
        vec![
            ("commit".into(), str_ty.clone()),
            ("id".into(), int.clone()),
            ("lead".into(), bool_ty.clone()),
        ],
        None,
    );
    let errs = check_local_use(
        vec!["r".into()],
        clear_scheme.clone(),
        t.fun(closed_node.clone(), Stage::Pure, changed_commit),
    );
    assert!(
        errs.iter()
            .any(|e| e.contains("incompatible with bound scheme")),
        "inconsistent tail field type must be rejected: {errs:?}"
    );

    // Dropped tail field (`commit` present in param, missing in result).
    let no_commit = t.record(
        vec![("id".into(), int.clone()), ("lead".into(), bool_ty.clone())],
        None,
    );
    let errs = check_local_use(
        vec!["r".into()],
        clear_scheme.clone(),
        t.fun(closed_node.clone(), Stage::Pure, no_commit),
    );
    assert!(
        errs.iter()
            .any(|e| e.contains("incompatible with bound scheme")),
        "dropped tail field must be rejected: {errs:?}"
    );

    // Mismatched tail openness/name (`| s` vs `| s2` and closed vs open).
    let open_inst_s2 = t.record(
        vec![
            ("commit".into(), int.clone()),
            ("id".into(), int.clone()),
            ("lead".into(), bool_ty.clone()),
        ],
        Some("s2".into()),
    );
    for bad in [
        t.fun(open_inst.clone(), Stage::Pure, open_inst_s2),
        t.fun(closed_node, Stage::Pure, open_inst),
    ] {
        let errs = check_local_use(vec!["r".into()], clear_scheme.clone(), bad);
        assert!(
            errs.iter()
                .any(|e| e.contains("incompatible with bound scheme")),
            "mismatched tail variable must be rejected: {errs:?}"
        );
    }

    // 2. Overwriting spread scheme `{ | r } -> { tagged : Bool | r }`.
    let any_rec = t.record(Vec::new(), Some("r".into()));
    let tagged_rec = t.record(vec![("tagged".into(), bool_ty.clone())], Some("r".into()));
    let tag_scheme = t.fun(any_rec.clone(), Stage::Pure, tagged_rec.clone());

    // Overwriting existing `tagged : Int` with `tagged : Bool` while keeping `id : Int`.
    let overwrite_in = t.record(
        vec![("id".into(), int.clone()), ("tagged".into(), int.clone())],
        None,
    );
    let overwrite_out = t.record(
        vec![
            ("id".into(), int.clone()),
            ("tagged".into(), bool_ty.clone()),
        ],
        None,
    );
    assert!(
        check_local_use(
            vec!["r".into()],
            tag_scheme.clone(),
            t.fun(overwrite_in.clone(), Stage::Pure, overwrite_out)
        )
        .is_empty()
    );

    // Extending `{ name : String }` with new `tagged : Bool`.
    let extend_in = t.record(vec![("name".into(), str_ty.clone())], None);
    let extend_out = t.record(
        vec![
            ("name".into(), str_ty.clone()),
            ("tagged".into(), bool_ty.clone()),
        ],
        None,
    );
    assert!(
        check_local_use(
            vec!["r".into()],
            tag_scheme.clone(),
            t.fun(extend_in, Stage::Pure, extend_out)
        )
        .is_empty()
    );

    // Overwriting spread must still reject changing an unshadowed field (`id : Int` -> `String`).
    let bad_overwrite_out = t.record(
        vec![
            ("id".into(), str_ty.clone()),
            ("tagged".into(), bool_ty.clone()),
        ],
        None,
    );
    let errs = check_local_use(
        vec!["r".into()],
        tag_scheme,
        t.fun(overwrite_in, Stage::Pure, bad_overwrite_out),
    );
    assert!(
        errs.iter()
            .any(|e| e.contains("incompatible with bound scheme")),
        "unshadowed field mismatch in overwriting spread must be rejected: {errs:?}"
    );

    // 3. Three-occurrence scheme `{ tagged : Bool | r } -> { | r } -> { | r }` must catch
    // a mismatch on `tagged` between the second and third (unshadowed) occurrences.
    let any_to_any = t.fun(any_rec.clone(), Stage::Pure, any_rec);
    let three_scheme = t.fun(tagged_rec, Stage::Pure, any_to_any);
    let first = t.record(
        vec![
            ("id".into(), int.clone()),
            ("tagged".into(), bool_ty.clone()),
        ],
        None,
    );
    let second = t.record(
        vec![("id".into(), int.clone()), ("tagged".into(), int.clone())],
        None,
    );
    let third_bad = t.record(
        vec![
            ("id".into(), int.clone()),
            ("tagged".into(), str_ty.clone()),
        ],
        None,
    );
    let second_to_second = t.fun(second.clone(), Stage::Pure, second.clone());
    assert!(
        check_local_use(
            vec!["r".into()],
            three_scheme.clone(),
            t.fun(first.clone(), Stage::Pure, second_to_second)
        )
        .is_empty()
    );
    let second_to_third = t.fun(second, Stage::Pure, third_bad);
    let errs = check_local_use(
        vec!["r".into()],
        three_scheme,
        t.fun(first, Stage::Pure, second_to_third),
    );
    assert!(
        errs.iter()
            .any(|e| e.contains("incompatible with bound scheme")),
        "3-occurrence unshadowed mismatch must be rejected: {errs:?}"
    );

    // 4. Polymorphic field type inside an open record: `{ id : a | r } -> a`.
    let poly_field_rec = t.record(vec![("id".into(), var_a.clone())], Some("r".into()));
    let poly_field_scheme = t.fun(poly_field_rec, Stage::Pure, var_a);
    let rec_str_id = t.record(
        vec![("extra".into(), bool_ty), ("id".into(), str_ty.clone())],
        None,
    );
    assert!(
        check_local_use(
            vec!["a".into(), "r".into()],
            poly_field_scheme.clone(),
            t.fun(rec_str_id.clone(), Stage::Pure, str_ty)
        )
        .is_empty()
    );
    let errs = check_local_use(
        vec!["a".into(), "r".into()],
        poly_field_scheme,
        t.fun(rec_str_id, Stage::Pure, int),
    );
    assert!(
        errs.iter()
            .any(|e| e.contains("incompatible with bound scheme")),
        "mismatched polymorphic field type must be rejected: {errs:?}"
    );
}

#[test]
fn record_substitute_skips_shadowed_labels() {
    let mut t = TypeInterner::new();
    let int = t.named("Prelude", "Int", Vec::new());
    let bool_ty = t.named("Prelude", "Bool", Vec::new());

    let open = t.record(vec![("tagged".into(), bool_ty.clone())], Some("r".into()));
    let replacement = t.record(
        vec![("id".into(), int.clone()), ("tagged".into(), int.clone())],
        None,
    );
    let expected = t.record(vec![("id".into(), int), ("tagged".into(), bool_ty)], None);
    assert_eq!(open.substitute(&[("r", &replacement)], &mut t), expected);
}
