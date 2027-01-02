//! Rewriter replacing verified promoted collection calls with native foreign calls.

use std::collections::BTreeMap;

use flick_backend_support::specialize::{
    SpecArm, SpecExpr, SpecExprKind, SpecHandled, SpecHandler, SpecOpArm, SpecStmt, SymbolId,
    ValueRep,
};
use flick_ir::{Lit, Stage};

use super::coll_promote::NativeOp;

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive SpecExprKind rewrite replacing promoted collection calls with foreign ops"
)]
pub(super) fn rewrite_expr(expr: &SpecExpr, ops: &BTreeMap<SymbolId, NativeOp>) -> SpecExpr {
    if let SpecExprKind::CallDirect { target, .. } | SpecExprKind::CallFallback { target, .. } =
        &expr.kind
        && let Some(op) = ops.get(target)
    {
        let head = SpecExpr {
            kind: SpecExprKind::CallForeign {
                target: SymbolId(format!("{}.{}", op.foreign_mod, op.foreign_name)),
                module: op.foreign_mod.to_owned(),
                name: op.foreign_name.to_owned(),
                polymorphic: false,
                dicts: Vec::new(),
            },
            span: expr.span,
            ty: expr.ty.clone(),
            rep: ValueRep::Boxed,
        };
        if op.arity == 0 {
            return SpecExpr {
                kind: SpecExprKind::App {
                    func: Box::new(head),
                    arg: Box::new(SpecExpr::boxed(
                        SpecExprKind::Lit(Lit::Unit),
                        expr.span,
                        None,
                    )),
                    stage: Stage::Pure,
                    arg_first: false,
                },
                span: expr.span,
                ty: expr.ty.clone(),
                rep: ValueRep::Boxed,
            };
        }
        return head;
    }
    let kind = match &expr.kind {
        SpecExprKind::App {
            func,
            arg,
            stage,
            arg_first,
        } => SpecExprKind::App {
            func: Box::new(rewrite_expr(func, ops)),
            arg: Box::new(rewrite_expr(arg, ops)),
            stage: *stage,
            arg_first: *arg_first,
        },
        SpecExprKind::Block(stmts, tail) => SpecExprKind::Block(
            stmts.iter().map(|s| rewrite_stmt(s, ops)).collect(),
            Box::new(rewrite_expr(tail, ops)),
        ),
        SpecExprKind::Lambda { params, body } => SpecExprKind::Lambda {
            params: params.clone(),
            body: Box::new(rewrite_expr(body, ops)),
        },
        SpecExprKind::If(c, t, e) => SpecExprKind::If(
            Box::new(rewrite_expr(c, ops)),
            Box::new(rewrite_expr(t, ops)),
            Box::new(rewrite_expr(e, ops)),
        ),
        SpecExprKind::Match(s, arms) => SpecExprKind::Match(
            Box::new(rewrite_expr(s, ops)),
            arms.iter().map(|a| rewrite_arm(a, ops)).collect(),
        ),
        SpecExprKind::Binary(op, l, r) => SpecExprKind::Binary(
            *op,
            Box::new(rewrite_expr(l, ops)),
            Box::new(rewrite_expr(r, ops)),
        ),
        SpecExprKind::Not(e) => SpecExprKind::Not(Box::new(rewrite_expr(e, ops))),
        SpecExprKind::Neg(n, e) => SpecExprKind::Neg(*n, Box::new(rewrite_expr(e, ops))),
        SpecExprKind::Ignore(e) => SpecExprKind::Ignore(Box::new(rewrite_expr(e, ops))),
        SpecExprKind::Unwrap(e) => SpecExprKind::Unwrap(Box::new(rewrite_expr(e, ops))),
        SpecExprKind::Await(e) => SpecExprKind::Await(Box::new(rewrite_expr(e, ops))),
        SpecExprKind::Task(e) => SpecExprKind::Task(Box::new(rewrite_expr(e, ops))),
        SpecExprKind::Yield(e) => SpecExprKind::Yield(Box::new(rewrite_expr(e, ops))),
        SpecExprKind::Lift(e, r) => SpecExprKind::Lift(Box::new(rewrite_expr(e, ops)), r.clone()),
        SpecExprKind::Box { expr: e, from_ty } => SpecExprKind::Box {
            expr: Box::new(rewrite_expr(e, ops)),
            from_ty: from_ty.clone(),
        },
        SpecExprKind::Unbox { expr: e, to_ty } => SpecExprKind::Unbox {
            expr: Box::new(rewrite_expr(e, ops)),
            to_ty: to_ty.clone(),
        },
        SpecExprKind::Tuple(xs) => {
            SpecExprKind::Tuple(xs.iter().map(|x| rewrite_expr(x, ops)).collect())
        }
        SpecExprKind::List(xs) => {
            SpecExprKind::List(xs.iter().map(|x| rewrite_expr(x, ops)).collect())
        }
        SpecExprKind::Record { fields, boxed } => SpecExprKind::Record {
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), rewrite_expr(v, ops)))
                .collect(),
            boxed: *boxed,
        },
        SpecExprKind::RecordOverlay(l, r) => SpecExprKind::RecordOverlay(
            Box::new(rewrite_expr(l, ops)),
            Box::new(rewrite_expr(r, ops)),
        ),
        SpecExprKind::FieldOffset {
            record,
            label,
            index,
            offset,
            size,
        } => SpecExprKind::FieldOffset {
            record: Box::new(rewrite_expr(record, ops)),
            label: label.clone(),
            index: *index,
            offset: *offset,
            size: *size,
        },
        SpecExprKind::FieldByLabel { record, label } => SpecExprKind::FieldByLabel {
            record: Box::new(rewrite_expr(record, ops)),
            label: label.clone(),
        },
        SpecExprKind::Dictionary(fields) => SpecExprKind::Dictionary(
            fields
                .iter()
                .map(|(k, v)| (k.clone(), rewrite_expr(v, ops)))
                .collect(),
        ),
        SpecExprKind::Dicts(e, ds) => {
            SpecExprKind::Dicts(Box::new(rewrite_expr(e, ops)), ds.clone())
        }
        SpecExprKind::Loop { condition, body } => SpecExprKind::Loop {
            condition: Box::new(rewrite_expr(condition, ops)),
            body: Box::new(rewrite_expr(body, ops)),
        },
        SpecExprKind::ControlLoop {
            id,
            condition,
            body,
            iterable,
        } => SpecExprKind::ControlLoop {
            id: id.clone(),
            condition: condition.as_ref().map(|c| Box::new(rewrite_expr(c, ops))),
            body: Box::new(rewrite_expr(body, ops)),
            iterable: *iterable,
        },
        SpecExprKind::LoopExit { id, value } => SpecExprKind::LoopExit {
            id: id.clone(),
            value: value.as_ref().map(|v| Box::new(rewrite_expr(v, ops))),
        },
        SpecExprKind::Each {
            stop,
            pat,
            binder_types,
            source,
            body,
        } => SpecExprKind::Each {
            stop: stop.as_ref().map(|s| Box::new(rewrite_expr(s, ops))),
            pat: pat.clone(),
            binder_types: binder_types.clone(),
            source: Box::new(rewrite_expr(source, ops)),
            body: Box::new(rewrite_expr(body, ops)),
        },
        SpecExprKind::Generate {
            body,
            strict,
            sync,
            limit,
        } => SpecExprKind::Generate {
            body: Box::new(rewrite_expr(body, ops)),
            strict: *strict,
            sync: *sync,
            limit: limit.as_ref().map(|l| Box::new(rewrite_expr(l, ops))),
        },
        SpecExprKind::Handle(h) => SpecExprKind::Handle(Box::new(SpecHandler {
            body: rewrite_expr(&h.body, ops),
            ret: h.ret.as_ref().map(|r| rewrite_expr(r, ops)),
            errors: h.errors.iter().map(|a| rewrite_arm(a, ops)).collect(),
            effects: h
                .effects
                .iter()
                .map(|ef| SpecHandled {
                    effect: ef.effect.clone(),
                    record: ef.record,
                    operations: ef
                        .operations
                        .iter()
                        .map(|op| SpecOpArm {
                            name: op.name.clone(),
                            class: op.class,
                            covers: op.covers,
                            arity: op.arity,
                            dicts: op.dicts,
                            function: rewrite_expr(&op.function, ops),
                        })
                        .collect(),
                })
                .collect(),
        })),
        SpecExprKind::Storage(op, args, meta) => SpecExprKind::Storage(
            op.clone(),
            args.iter().map(|a| rewrite_expr(a, ops)).collect(),
            meta.clone(),
        ),
        other => other.clone(),
    };
    SpecExpr {
        kind,
        span: expr.span,
        ty: expr.ty.clone(),
        rep: expr.rep.clone(),
    }
}

fn rewrite_stmt(stmt: &SpecStmt, ops: &BTreeMap<SymbolId, NativeOp>) -> SpecStmt {
    match stmt {
        SpecStmt::Let {
            pat,
            binder_reps,
            value,
        } => SpecStmt::Let {
            pat: pat.clone(),
            binder_reps: binder_reps.clone(),
            value: rewrite_expr(value, ops),
        },
        SpecStmt::Var { name, rep, value } => SpecStmt::Var {
            name: name.clone(),
            rep: rep.clone(),
            value: rewrite_expr(value, ops),
        },
        SpecStmt::Assign(name, value) => SpecStmt::Assign(name.clone(), rewrite_expr(value, ops)),
        SpecStmt::Expr(value) => SpecStmt::Expr(rewrite_expr(value, ops)),
        SpecStmt::Fun {
            name,
            rec,
            dicts,
            rep,
            boxed_fallback,
            value,
        } => SpecStmt::Fun {
            name: name.clone(),
            rec: *rec,
            dicts: dicts.clone(),
            rep: rep.clone(),
            boxed_fallback: *boxed_fallback,
            value: rewrite_expr(value, ops),
        },
    }
}

fn rewrite_arm(arm: &SpecArm, ops: &BTreeMap<SymbolId, NativeOp>) -> SpecArm {
    SpecArm {
        pat: arm.pat.clone(),
        binder_reps: arm.binder_reps.clone(),
        guard: arm.guard.as_ref().map(|g| rewrite_expr(g, ops)),
        body: rewrite_expr(&arm.body, ops),
    }
}
