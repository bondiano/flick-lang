//! Shared whole-program persistent collection promotion machinery for
//! `HashMap`, `Trie`, and `HashRing` onto the C99 runtime (`#2563`).

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{
    SpecArm, SpecExpr, SpecExprKind, SpecHandled, SpecHandler, SpecOpArm, SpecPat, SpecStmt,
    SpecializedProgram, SymbolId, ValueRep,
};
use flick_ir::{Lit, Stage, TypeRef};

#[derive(Clone, Copy)]
pub(super) struct NativeOp {
    pub foreign_mod: &'static str,
    pub foreign_name: &'static str,
    pub arity: usize,
}

/// Promotes all specialized uses of `module_name` into native foreign calls
/// when every reachable operation is supported, no external module inspects
/// the representation directly, and `type_ok` accepts every observed type.
pub(super) fn promote_collection_module(
    specialized: &mut SpecializedProgram,
    module_name: &str,
    helper_module: Option<&str>,
    op_for: impl Fn(&str) -> Option<NativeOp>,
    mut type_ok: impl FnMut(&TypeRef) -> bool,
) -> bool {
    let mut ops_by_sym: BTreeMap<SymbolId, NativeOp> = BTreeMap::new();
    let mut coll_syms: BTreeSet<SymbolId> = BTreeSet::new();
    for (sym, def) in &specialized.definitions {
        if def.source.0 == module_name {
            coll_syms.insert(sym.clone());
            if let Some(op) = op_for(&def.source.1) {
                ops_by_sym.insert(sym.clone(), op);
            }
        }
    }
    if ops_by_sym.is_empty() {
        return false;
    }

    let is_internal = |sym: &SymbolId, src_mod: &str| {
        coll_syms.contains(sym) || helper_module.is_some_and(|h| src_mod == h)
    };

    for (sym, def) in &specialized.definitions {
        if is_internal(sym, &def.source.0) {
            continue;
        }
        if !verify_expr_safe(
            &def.body,
            &ops_by_sym,
            &coll_syms,
            module_name,
            0,
            &mut type_ok,
        ) {
            return false;
        }
    }

    for (sym, def) in &mut specialized.definitions {
        if is_internal(sym, &def.source.0) {
            continue;
        }
        def.body = rewrite_expr(&def.body, &ops_by_sym);
    }

    specialized
        .definitions
        .retain(|sym, def| !is_internal(sym, &def.source.0));
    true
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive SpecExprKind safety verification for whole-program collection promotion"
)]
fn verify_expr_safe(
    expr: &SpecExpr,
    ops: &BTreeMap<SymbolId, NativeOp>,
    coll_syms: &BTreeSet<SymbolId>,
    module_name: &str,
    app_depth: usize,
    type_ok: &mut impl FnMut(&TypeRef) -> bool,
) -> bool {
    if let Some(ty) = expr.ty.as_ref()
        && !type_ok(ty)
    {
        return false;
    }
    match &expr.kind {
        SpecExprKind::CallDirect { target, dicts } => {
            if let Some(op) = ops.get(target) {
                return dicts.is_empty() && app_depth == op.arity;
            }
            !coll_syms.contains(target)
        }
        SpecExprKind::Construct { ctor, .. } if ctor.module == module_name => false,
        SpecExprKind::App {
            func, arg, stage, ..
        } => {
            if *stage != Stage::Pure && is_promoted_head(func, ops) {
                return false;
            }
            verify_expr_safe(func, ops, coll_syms, module_name, app_depth + 1, type_ok)
                && verify_expr_safe(arg, ops, coll_syms, module_name, 0, type_ok)
        }
        SpecExprKind::Block(stmts, tail) => {
            stmts
                .iter()
                .all(|s| verify_stmt_safe(s, ops, coll_syms, module_name, type_ok))
                && verify_expr_safe(tail, ops, coll_syms, module_name, 0, type_ok)
        }
        SpecExprKind::Lambda { body, .. } => {
            verify_expr_safe(body, ops, coll_syms, module_name, 0, type_ok)
        }
        SpecExprKind::If(c, t, e) => {
            verify_expr_safe(c, ops, coll_syms, module_name, 0, type_ok)
                && verify_expr_safe(t, ops, coll_syms, module_name, 0, type_ok)
                && verify_expr_safe(e, ops, coll_syms, module_name, 0, type_ok)
        }
        SpecExprKind::Match(s, arms) => {
            verify_expr_safe(s, ops, coll_syms, module_name, 0, type_ok)
                && arms.iter().all(|a| {
                    !pat_mentions_module(&a.pat, module_name)
                        && a.guard.as_ref().is_none_or(|g| {
                            verify_expr_safe(g, ops, coll_syms, module_name, 0, type_ok)
                        })
                        && verify_expr_safe(&a.body, ops, coll_syms, module_name, 0, type_ok)
                })
        }
        SpecExprKind::Binary(_, l, r) | SpecExprKind::RecordOverlay(l, r) => {
            verify_expr_safe(l, ops, coll_syms, module_name, 0, type_ok)
                && verify_expr_safe(r, ops, coll_syms, module_name, 0, type_ok)
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Dicts(e, _) => {
            verify_expr_safe(e, ops, coll_syms, module_name, app_depth, type_ok)
        }
        SpecExprKind::Tuple(xs) | SpecExprKind::List(xs) => xs
            .iter()
            .all(|x| verify_expr_safe(x, ops, coll_syms, module_name, 0, type_ok)),
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => fields
            .iter()
            .all(|(_, x)| verify_expr_safe(x, ops, coll_syms, module_name, 0, type_ok)),
        SpecExprKind::Loop { condition, body } => {
            verify_expr_safe(condition, ops, coll_syms, module_name, 0, type_ok)
                && verify_expr_safe(body, ops, coll_syms, module_name, 0, type_ok)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            condition
                .as_ref()
                .is_none_or(|c| verify_expr_safe(c, ops, coll_syms, module_name, 0, type_ok))
                && verify_expr_safe(body, ops, coll_syms, module_name, 0, type_ok)
        }
        SpecExprKind::LoopExit { value, .. } => value
            .as_ref()
            .is_none_or(|v| verify_expr_safe(v, ops, coll_syms, module_name, 0, type_ok)),
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            stop.as_ref()
                .is_none_or(|s| verify_expr_safe(s, ops, coll_syms, module_name, 0, type_ok))
                && verify_expr_safe(source, ops, coll_syms, module_name, 0, type_ok)
                && verify_expr_safe(body, ops, coll_syms, module_name, 0, type_ok)
        }
        SpecExprKind::Generate { body, limit, .. } => {
            verify_expr_safe(body, ops, coll_syms, module_name, 0, type_ok)
                && limit
                    .as_ref()
                    .is_none_or(|l| verify_expr_safe(l, ops, coll_syms, module_name, 0, type_ok))
        }
        SpecExprKind::Handle(h) => {
            verify_expr_safe(&h.body, ops, coll_syms, module_name, 0, type_ok)
                && h.ret
                    .as_ref()
                    .is_none_or(|r| verify_expr_safe(r, ops, coll_syms, module_name, 0, type_ok))
                && h.errors.iter().all(|a| {
                    a.guard.as_ref().is_none_or(|g| {
                        verify_expr_safe(g, ops, coll_syms, module_name, 0, type_ok)
                    }) && verify_expr_safe(&a.body, ops, coll_syms, module_name, 0, type_ok)
                })
                && h.effects.iter().all(|ef| {
                    ef.operations.iter().all(|op| {
                        verify_expr_safe(&op.function, ops, coll_syms, module_name, 0, type_ok)
                    })
                })
        }
        SpecExprKind::Storage(_, args, _) => args
            .iter()
            .all(|a| verify_expr_safe(a, ops, coll_syms, module_name, 0, type_ok)),
        _ => true,
    }
}

fn verify_stmt_safe(
    stmt: &SpecStmt,
    ops: &BTreeMap<SymbolId, NativeOp>,
    coll_syms: &BTreeSet<SymbolId>,
    module_name: &str,
    type_ok: &mut impl FnMut(&TypeRef) -> bool,
) -> bool {
    match stmt {
        SpecStmt::Let { pat, value, .. } => {
            !pat_mentions_module(pat, module_name)
                && verify_expr_safe(value, ops, coll_syms, module_name, 0, type_ok)
        }
        SpecStmt::Var { value, .. }
        | SpecStmt::Assign(_, value)
        | SpecStmt::Expr(value)
        | SpecStmt::Fun { value, .. } => {
            verify_expr_safe(value, ops, coll_syms, module_name, 0, type_ok)
        }
    }
}

fn pat_mentions_module(pat: &SpecPat, module_name: &str) -> bool {
    match pat {
        SpecPat::Con { ctor, args, .. } => {
            ctor.module == module_name || args.iter().any(|p| pat_mentions_module(p, module_name))
        }
        SpecPat::Tuple(ps) | SpecPat::Or(ps) => {
            ps.iter().any(|p| pat_mentions_module(p, module_name))
        }
        SpecPat::List(ps, rest) => {
            ps.iter().any(|p| pat_mentions_module(p, module_name))
                || rest
                    .as_deref()
                    .is_some_and(|p| pat_mentions_module(p, module_name))
        }
        SpecPat::Record { fields, .. } => fields
            .iter()
            .any(|(_, _, p)| pat_mentions_module(p, module_name)),
        SpecPat::As(inner, _) => pat_mentions_module(inner, module_name),
        SpecPat::Wild | SpecPat::Bind(_) | SpecPat::Lit(_) => false,
    }
}

fn is_promoted_head(mut expr: &SpecExpr, ops: &BTreeMap<SymbolId, NativeOp>) -> bool {
    loop {
        match &expr.kind {
            SpecExprKind::App { func, .. } | SpecExprKind::Dicts(func, _) => expr = func,
            SpecExprKind::CallDirect { target, .. } => return ops.contains_key(target),
            _ => return false,
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive SpecExprKind rewrite replacing promoted collection calls with foreign ops"
)]
fn rewrite_expr(expr: &SpecExpr, ops: &BTreeMap<SymbolId, NativeOp>) -> SpecExpr {
    if let SpecExprKind::CallDirect { target, .. } = &expr.kind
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
