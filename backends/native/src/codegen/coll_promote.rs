//! Shared whole-program persistent collection promotion machinery for
//! `HashMap`, `Trie`, and `HashRing` onto the C99 runtime (`#2563`).

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{
    SpecDict, SpecExpr, SpecExprKind, SpecPat, SpecStmt, SpecializedProgram, SymbolId,
};
use flick_ir::{Stage, TypeRef};

use super::coll_promote_rw::rewrite_expr;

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
        if def.ty.as_ref().is_some_and(|t| !type_ok(t))
            || !verify_expr_safe(
                &def.body,
                &ops_by_sym,
                &coll_syms,
                module_name,
                0,
                &mut type_ok,
            )
        {
            return false;
        }
    }
    for inst in specialized.instances.values() {
        if !inst
            .supers
            .iter()
            .all(|(_, d)| verify_dict_safe(d, &coll_syms))
            || !inst
                .methods
                .values()
                .all(|m| verify_expr_safe(m, &ops_by_sym, &coll_syms, module_name, 0, &mut type_ok))
        {
            return false;
        }
    }

    for (sym, def) in &mut specialized.definitions {
        if !is_internal(sym, &def.source.0) {
            def.body = rewrite_expr(&def.body, &ops_by_sym);
        }
    }
    for inst in specialized.instances.values_mut() {
        for m in inst.methods.values_mut() {
            *m = rewrite_expr(m, &ops_by_sym);
        }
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
        SpecExprKind::CallDirect { target, dicts }
        | SpecExprKind::CallFallback { target, dicts } => {
            if let Some(op) = ops.get(target) {
                return dicts.is_empty() && app_depth == op.arity;
            }
            !coll_syms.contains(target) && dicts.iter().all(|d| verify_dict_safe(d, coll_syms))
        }
        SpecExprKind::Construct { ctor, dicts, .. } => {
            ctor.module != module_name && dicts.iter().all(|d| verify_dict_safe(d, coll_syms))
        }
        SpecExprKind::CallForeign { dicts, .. } | SpecExprKind::Perform { dicts, .. } => {
            dicts.iter().all(|d| verify_dict_safe(d, coll_syms))
        }
        SpecExprKind::MethodCall { dict, .. } => verify_dict_safe(dict, coll_syms),
        SpecExprKind::Dicts(e, dicts) => {
            dicts.iter().all(|d| verify_dict_safe(d, coll_syms))
                && verify_expr_safe(e, ops, coll_syms, module_name, app_depth, type_ok)
        }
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
        | SpecExprKind::FieldByLabel { record: e, .. } => {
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

fn verify_dict_safe(dict: &SpecDict, coll_syms: &BTreeSet<SymbolId>) -> bool {
    match dict {
        SpecDict::Instance { target, args, .. } => {
            !coll_syms.contains(target) && args.iter().all(|a| verify_dict_safe(a, coll_syms))
        }
        SpecDict::Value { target } => !coll_syms.contains(target),
        SpecDict::Super { dict: inner, .. } => verify_dict_safe(inner, coll_syms),
        SpecDict::Structural { fields, .. } => {
            fields.iter().all(|f| verify_dict_safe(f, coll_syms))
        }
        SpecDict::Apply { func, args } => {
            verify_dict_safe(func, coll_syms) && args.iter().all(|a| verify_dict_safe(a, coll_syms))
        }
        SpecDict::Lambda { body, .. } => verify_dict_safe(body, coll_syms),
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
            SpecExprKind::CallDirect { target, .. } | SpecExprKind::CallFallback { target, .. } => {
                return ops.contains_key(target);
            }
            _ => return false,
        }
    }
}
