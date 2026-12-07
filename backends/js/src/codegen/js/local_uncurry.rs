//! Uncurrying of non-escaping local functions (`Stmt::Fun`) in JS release mode.
//!
//! Local recursive helpers (`let rec read_fields cur nodes count acc = ...`)
//! are otherwise emitted as curried arrow chains, allocating one closure per
//! parameter on every invocation. When every use in scope is a full-arity,
//! left-to-right call and the binding is never shadowed, emit a multi-parameter
//! arrow and call it directly.

use crate::codegen::tail::{Callee, Target};
use crate::ir::{Arm, Expr, ExprKind, Pat, Stage, Stmt as IrStmt};

use super::{Gen, names};

impl Gen<'_, '_> {
    /// Emits `stmt` as an uncurried multi-parameter arrow when it is a
    /// non-escaping local `Stmt::Fun` in release mode, returning its name so
    /// the caller pops `self.local_uncurried` at block exit.
    pub(super) fn try_emit_uncurried_local_fun(
        &mut self,
        stmt: &IrStmt,
        stmts: &[IrStmt],
        idx: usize,
        result: &Expr,
    ) -> Option<String> {
        if !self.options.release || self.options.typescript() {
            return None;
        }
        let IrStmt::Fun {
            name,
            rec,
            dicts,
            value,
            ..
        } = stmt
        else {
            return None;
        };
        if !dicts.is_empty() || self.local_uncurried.contains_key(name) {
            return None;
        }
        // Skip members of a mutually recursive local `Stmt::Fun` group: an
        // earlier peer in the group may call `name` before it is registered.
        if *rec {
            let prev_rec = idx > 0 && matches!(stmts[idx - 1], IrStmt::Fun { rec: true, .. });
            let next_rec = stmts
                .get(idx + 1)
                .is_some_and(|s| matches!(s, IrStmt::Fun { rec: true, .. }));
            if prev_rec || next_rec {
                return None;
            }
        }
        let ExprKind::Lambda { params, body } = &value.kind else {
            return None;
        };
        let arity = params.len();
        if arity < 2 || params[..arity - 1].iter().any(|p| p.stage != Stage::Pure) {
            return None;
        }
        // Ensure `name` is never shadowed anywhere inside `body`, `rest`, or
        // `result`, and every occurrence of `Local(name)` is a full call.
        for p in params {
            if pat_binds(&p.pat, name) {
                return None;
            }
        }
        if *rec && !only_full_calls_expr(body, name, arity) {
            return None;
        }
        let rest = &stmts[idx + 1..];
        if !only_full_calls_block(rest, result, name, arity) {
            return None;
        }

        let target = rec.then(|| Target {
            callee: Callee::Local(name.clone()),
            dicts: Vec::new(),
        });
        if *rec {
            self.local_uncurried.insert(name.clone(), arity);
        }
        let f = self.lambda(params, body, target, true);
        if !*rec {
            self.local_uncurried.insert(name.clone(), arity);
        }
        self.buf.push(self.constant(&names::ident(name), f));
        Some(name.clone())
    }
}

fn pat_binds(pat: &Pat, name: &str) -> bool {
    let mut binders = Vec::new();
    pat.binders(&mut binders);
    binders.contains(&name)
}

fn only_full_calls_block(stmts: &[IrStmt], result: &Expr, name: &str, arity: usize) -> bool {
    for stmt in stmts {
        match stmt {
            IrStmt::Let { pat, value, .. } => {
                if pat_binds(pat, name) || !only_full_calls_expr(value, name, arity) {
                    return false;
                }
            }
            IrStmt::Var { name: n, value, .. }
            | IrStmt::Fun { name: n, value, .. }
            | IrStmt::Assign(n, value) => {
                if n == name || !only_full_calls_expr(value, name, arity) {
                    return false;
                }
            }
            IrStmt::Expr(value) => {
                if !only_full_calls_expr(value, name, arity) {
                    return false;
                }
            }
        }
    }
    only_full_calls_expr(result, name, arity)
}

fn only_full_calls_arms(arms: &[Arm], name: &str, arity: usize) -> bool {
    arms.iter().all(|arm| {
        !pat_binds(&arm.pat, name)
            && arm
                .guard
                .as_ref()
                .is_none_or(|g| only_full_calls_expr(g, name, arity))
            && only_full_calls_expr(&arm.body, name, arity)
    })
}

fn only_full_calls_expr(e: &Expr, name: &str, arity: usize) -> bool {
    match &e.kind {
        ExprKind::Local(n) | ExprKind::Var(n) => return n != name,
        ExprKind::App { .. } => {
            let mut args = Vec::new();
            let mut head = e;
            let mut last = true;
            while let ExprKind::App {
                func,
                arg,
                stage,
                arg_first,
            } = &head.kind
            {
                if *arg_first || (*stage == Stage::Runtime && !last) {
                    break;
                }
                last = false;
                args.push(&**arg);
                head = func;
            }
            if let ExprKind::Local(n) = &head.kind
                && n == name
            {
                return args.len() == arity
                    && args.iter().all(|a| only_full_calls_expr(a, name, arity));
            }
        }
        ExprKind::Block(stmts, tail) => return only_full_calls_block(stmts, tail, name, arity),
        ExprKind::Lambda { params, body } => {
            if params.iter().any(|p| pat_binds(&p.pat, name)) {
                return false;
            }
            return only_full_calls_expr(body, name, arity);
        }
        ExprKind::Match(scrutinee, arms) => {
            return only_full_calls_expr(scrutinee, name, arity)
                && only_full_calls_arms(arms, name, arity);
        }
        ExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } => {
            if pat_binds(pat, name)
                || stop
                    .as_ref()
                    .is_some_and(|s| !only_full_calls_expr(s, name, arity))
                || !only_full_calls_expr(source, name, arity)
                || !only_full_calls_expr(body, name, arity)
            {
                return false;
            }
            return true;
        }
        ExprKind::Handle(h) => {
            return only_full_calls_expr(&h.body, name, arity)
                && only_full_calls_arms(&h.errors, name, arity)
                && h.effects.iter().all(|eff| {
                    eff.operations
                        .iter()
                        .all(|op| only_full_calls_expr(&op.function, name, arity))
                })
                && h.ret
                    .as_ref()
                    .is_none_or(|ret| only_full_calls_expr(ret, name, arity));
        }
        _ => {}
    }
    let mut ok = true;
    e.each_child(&mut |c| ok &= only_full_calls_expr(c, name, arity));
    ok
}
