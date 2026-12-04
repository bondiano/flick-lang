use flick_backend_support::specialize::{SpecArm, SpecExpr, SpecExprKind as E, SpecPat, SpecStmt};
use flick_ir::{FileId, IrType, Lit, Span, Stage, TypeRef};

use super::OwnershipPlan;

fn expr(kind: E) -> SpecExpr {
    SpecExpr::unboxed(kind, Span::new(FileId::new(0), 0, 1), None)
}

fn read(name: &str) -> SpecExpr {
    expr(E::Local(name.into()))
}

fn unit() -> SpecExpr {
    expr(E::Lit(Lit::Unit))
}

fn plan(e: &SpecExpr, names: &[&str]) -> OwnershipPlan {
    OwnershipPlan::for_body(e, names.iter().copied()).expect("ownership projection")
}

#[test]
fn repeated_reads_and_reversed_argument_order_transfer_the_final_token() {
    for reversed in [false, true] {
        let call = expr(E::App {
            func: Box::new(read("x")),
            arg: Box::new(read("x")),
            arg_first: reversed,
            stage: Stage::Pure,
        });
        let p = plan(&call, &["x"]);
        let E::App { func, arg, .. } = &call.kind else {
            panic!("call")
        };
        assert_eq!(p.takes(func), reversed);
        assert_eq!(p.takes(arg), !reversed);
        assert!(!p.takes(&func.clone()));
    }
}

#[test]
fn each_selected_branch_can_move_but_a_join_use_keeps_the_slot_live() {
    let pick = || {
        expr(E::If(
            Box::new(unit()),
            Box::new(read("x")),
            Box::new(read("x")),
        ))
    };
    let choice = pick();
    let p = plan(&choice, &["x"]);
    let E::If(_, a, b) = &choice.kind else {
        panic!("if")
    };
    assert!(p.takes(a) && p.takes(b));
    let seq = expr(E::Tuple(vec![pick(), read("x")]));
    let p = plan(&seq, &["x"]);
    let E::Tuple(items) = &seq.kind else {
        panic!("tuple")
    };
    let E::If(_, a, b) = &items[0].kind else {
        panic!("if")
    };
    assert!(!p.takes(a) && !p.takes(b));
    assert!(p.takes(&items[1]));
}

#[test]
fn loops_hold_outer_tokens_across_the_backedge_and_transfer_after_it() {
    let repeat = expr(E::Loop {
        condition: Box::new(unit()),
        body: Box::new(read("x")),
    });
    let seq = expr(E::Tuple(vec![repeat, read("x")]));
    let p = plan(&seq, &["x"]);
    let E::Tuple(items) = &seq.kind else {
        panic!("tuple")
    };
    let E::Loop { body, .. } = &items[0].kind else {
        panic!("loop")
    };
    assert!(!p.takes(body));
    assert!(p.takes(&items[1]));
}

#[test]
fn capture_and_guard_failure_keep_later_aliases_alive() {
    let arm = |guard, body| SpecArm {
        pat: SpecPat::Wild,
        binder_reps: vec![],
        guard,
        body,
    };
    let match_ = expr(E::Match(
        Box::new(unit()),
        vec![arm(Some(read("x")), read("x")), arm(None, read("x"))],
    ));
    let p = plan(&match_, &["x"]);
    let E::Match(_, arms) = &match_.kind else {
        panic!("match")
    };
    assert!(!p.takes(arms[0].guard.as_ref().expect("guard")));
    assert!(p.takes(&arms[0].body) && p.takes(&arms[1].body));
    let seq = expr(E::Tuple(vec![
        read("x"),
        expr(E::Lambda {
            params: vec![],
            body: Box::new(read("x")),
        }),
    ]));
    let p = plan(&seq, &["x"]);
    let E::Tuple(items) = &seq.kind else {
        panic!("tuple")
    };
    assert!(!p.takes(&items[0]));
}

#[test]
fn a_shadowed_binding_and_the_outer_owner_have_distinct_tokens() {
    let block = expr(E::Block(
        vec![SpecStmt::Let {
            pat: SpecPat::Bind("x".into()),
            binder_reps: vec![],
            value: unit(),
        }],
        Box::new(read("x")),
    ));
    let seq = expr(E::Tuple(vec![read("x"), block, read("x")]));
    let p = plan(&seq, &["x"]);
    let E::Tuple(items) = &seq.kind else {
        panic!("tuple")
    };
    let E::Block(_, inner) = &items[1].kind else {
        panic!("block")
    };
    assert!(!p.takes(&items[0]));
    assert!(p.takes(inner) && p.takes(&items[2]));
}

fn record_type(fields: &[&str]) -> TypeRef {
    let scalar = TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Int".into(),
        args: vec![],
    });
    TypeRef::new(IrType::Record {
        fields: fields
            .iter()
            .map(|&name| (name.into(), scalar.clone()))
            .collect(),
        tail: None,
    })
}

fn record_expr(e: E, fields: &[&str]) -> SpecExpr {
    SpecExpr::unboxed(
        e,
        Span::new(FileId::new(0), 0, 1),
        Some(record_type(fields)),
    )
}

fn overlay() -> SpecExpr {
    let lhs = record_expr(E::Local("r".into()), &["a", "b"]);
    let rhs = record_expr(
        E::Record {
            fields: vec![("a".into(), unit())],
            boxed: false,
        },
        &["a"],
    );
    record_expr(E::RecordOverlay(Box::new(lhs), Box::new(rhs)), &["a", "b"])
}

#[test]
fn fbip_selects_the_layout_compatible_left_record_after_rhs_evaluation() {
    let value = overlay();
    let p = plan(&value, &["r"]);
    let E::RecordOverlay(lhs, rhs) = &value.kind else {
        panic!("spread")
    };
    assert!(p.takes(lhs) && p.can_reuse(lhs));
    assert!(!p.can_reuse(rhs));

    let sharing = expr(E::Tuple(vec![overlay(), read("r")]));
    let p = plan(&sharing, &["r"]);
    let E::Tuple(items) = &sharing.kind else {
        panic!("tuple")
    };
    let E::RecordOverlay(lhs, _) = &items[0].kind else {
        panic!("spread")
    };
    assert!(!p.takes(lhs) && p.can_reuse(lhs));
}

#[test]
fn right_hand_field_reads_borrow_until_the_record_moves_into_reuse() {
    let mut value = overlay();
    let E::RecordOverlay(_, right) = &mut value.kind else {
        panic!("overlay")
    };
    let E::Record { fields, .. } = &mut right.kind else {
        panic!("literal")
    };
    fields[0].1 = expr(E::FieldByLabel {
        record: Box::new(read("r")),
        label: "a".into(),
    });
    let p = plan(&value, &["r"]);
    let E::RecordOverlay(left, _) = &value.kind else {
        panic!("overlay")
    };
    assert!(p.read_after_fields(left) && p.takes(left) && p.can_reuse(left));
}

#[test]
fn overwriting_every_field_still_transfers_the_old_record_to_reuse() {
    let lhs = record_expr(E::Local("r".into()), &["a"]);
    let update = record_expr(
        E::UpdateByLabel {
            record: Box::new(lhs),
            fields: vec![("a".into(), unit())],
        },
        &["a"],
    );
    let p = plan(&update, &["r"]);
    let E::UpdateByLabel { record, .. } = &update.kind else {
        panic!("update")
    };
    assert!(p.can_reuse(record));
}

#[test]
fn unused_parameters_bindings_and_one_sided_edges_release_early() {
    let pick = expr(E::If(
        Box::new(unit()),
        Box::new(read("keep")),
        Box::new(unit()),
    ));
    let seq = expr(E::Block(
        vec![SpecStmt::Let {
            pat: SpecPat::Bind("dead".into()),
            binder_reps: vec![],
            value: unit(),
        }],
        Box::new(pick),
    ));
    let p = plan(&seq, &["keep", "unused"]);
    let E::Block(statements, result) = &seq.kind else {
        panic!("block")
    };
    let E::If(_, yes, no) = &result.kind else {
        panic!("if")
    };
    assert!(p.unused_param("unused"));
    assert!(!p.unused_param("keep"));
    assert!(p.unused_binding(&statements[0], "dead"));
    assert!(p.drops_on_entry(yes).is_empty());
    assert_eq!(p.drops_on_entry(no), ["keep"]);
}

#[test]
fn boxed_operands_in_specialized_record_spreads_keep_their_layout() {
    fn boxed(value: SpecExpr) -> SpecExpr {
        let from_ty = value.ty.clone();
        expr(E::Box {
            expr: Box::new(value),
            from_ty,
        })
    }
    let lhs = boxed(record_expr(E::Local("r".into()), &["a", "b"]));
    let rhs = boxed(record_expr(
        E::Record {
            fields: vec![("a".into(), unit())],
            boxed: false,
        },
        &["a"],
    ));
    let value = record_expr(E::RecordOverlay(Box::new(lhs), Box::new(rhs)), &["a", "b"]);
    let p = plan(&value, &["r"]);
    let E::RecordOverlay(left, _) = &value.kind else {
        panic!("overlay")
    };
    assert!(p.can_reuse(left));
}
