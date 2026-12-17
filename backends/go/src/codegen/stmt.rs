//! Statements and loop expressions.

use std::slice;

use flick_backend_support::loops;
use flick_backend_support::opt::transient::expr_key;
use flick_ir::{Expr, ExprKind, Lit, Pat, Stmt};
use flick_pretty::docvec;

use super::go_type::{Typed, Want};
use super::layout::{Code, block, single};
use super::transient_emit::ActiveSession;
use super::{Gen, names};

impl<'a> Gen<'a> {
    pub(super) fn loop_expr(&mut self, e: &Expr) -> Code<'a> {
        let a = self.a;
        match &e.kind {
            ExprKind::ControlLoop {
                id,
                condition,
                body,
                iterable,
            } => {
                let lowered = loops::lower(
                    self.input.lang,
                    id,
                    condition.as_deref(),
                    body,
                    *iterable,
                    e.span,
                );
                self.expr(&lowered)
            }
            ExprKind::LoopExit { .. } => unreachable!("loop exits are lowered with their loop"),
            ExprKind::Loop { condition, body } => {
                let saved_funcs = self.local_funcs.clone();
                let prev_loop = self.in_go_loop;
                self.in_go_loop = true;
                let (stmts, ()) = self.block(|g| {
                    let c = g.expr_bool(condition).doc;
                    g.emit(docvec![a, "if !", c, " ", single(a, "break")]);
                    g.discard(body);
                });
                self.in_go_loop = prev_loop;
                self.local_funcs = saved_funcs;
                self.emit(docvec![a, "for ", block(a, stmts)]);
                self.unit()
            }
            _ => unreachable!("loop expression"),
        }
    }

    pub(super) fn stmt(&mut self, stmt: &Stmt) {
        let a = self.a;
        let (Stmt::Let { value: e, .. }
        | Stmt::Var { value: e, .. }
        | Stmt::Assign(_, e)
        | Stmt::Expr(e)
        | Stmt::Fun { value: e, .. }) = stmt;
        self.line(e.span);
        match stmt {
            Stmt::Let {
                pat: Pat::Bind(name),
                value,
                ..
            } => {
                let v = self.expr_typed(value);
                self.bind_typed(name, v.code, v.ty);
                self.record_local_schema_or_codec(name, value);
            }
            Stmt::Let {
                pat: Pat::Wild | Pat::Lit(Lit::Unit),
                value,
                ..
            } => {
                self.discard(value);
            }
            Stmt::Var { name, ty, value } => {
                let target = self.go_type_of(ty.as_deref().or(value.ty.as_deref()));
                if let Some(gt) = target {
                    let v = self.expr_into(value, Some(&gt));
                    self.bind_typed(name, v, Some(gt));
                } else {
                    let v = self.expr_typed(value);
                    self.bind_typed(name, v.code, v.ty);
                }
            }
            Stmt::Assign(name, value) => {
                self.forget_schema_local(name);
                if self.try_transient_assign(name, value) {
                    return;
                }
                let want = self.go_types.get(name).cloned();
                let v = self.expr_into(value, want.as_ref());
                let l = a.alloc_str(&names::local(name));
                self.emit(docvec![a, l, " = ", v]);
            }
            Stmt::Let {
                pat,
                binder_types,
                value,
            } => {
                let v = self.expr_typed(value);
                let v = self.spill_typed(v);
                self.destructure_with_types(pat, v.code.doc, v.ty, binder_types);
            }
            Stmt::Fun { rec: true, .. } => {
                self.emit_rec_fun_run(slice::from_ref(stmt), &[], None);
            }
            Stmt::Fun {
                name,
                rec: false,
                dicts,
                value,
                ..
            } => {
                self.emit_nonrec_fun(name, dicts, value, &[], None);
            }
            Stmt::Expr(e) => {
                self.discard(e);
            }
        }
    }

    /// Emits block statements, lowering dead immutable `Stmt::Let` bindings
    /// directly via `discard`, unboxing untyped `GoType::List` bindings once
    /// when the remaining block uses them as typed lists, and pre-declaring
    /// contiguous `rec: true` `Stmt::Fun` groups for mutual recursion.
    pub(super) fn eval_block_expr(
        &mut self,
        block_expr: &Expr,
        stmts: &[Stmt],
        result: &Expr,
        want: Want<'_>,
    ) -> Typed<'a> {
        let saved_refs = self.scalar_refs.clone();
        let pending = self.emit_block_stmts_for(expr_key(block_expr), stmts, result, false);
        let out = if let Some((sess, last)) = pending {
            let raw = self.finish_let_chain_result(&sess, result, &last);
            match want {
                Want::Any | Want::Value => raw,
                Want::Exact(gt) => {
                    self.register_go_type(gt);
                    Typed {
                        code: self.coerce(raw, Some(gt)),
                        ty: Some(gt.clone()),
                    }
                }
            }
        } else {
            self.eval(result, want)
        };
        self.scalar_refs = saved_refs;
        out
    }

    pub(super) fn tail_block_expr(&mut self, block_expr: &Expr, stmts: &[Stmt], result: &Expr) {
        let saved_refs = self.scalar_refs.clone();
        let pending = self.emit_block_stmts_for(expr_key(block_expr), stmts, result, true);
        if let Some((sess, last)) = pending {
            let raw = self.finish_let_chain_result(&sess, result, &last);
            let ret = self.returns.clone();
            let v = self.coerce(raw, ret.as_ref());
            self.emit(docvec![self.a, "return ", v]);
        } else {
            self.tail_expr(result);
        }
        self.scalar_refs = saved_refs;
    }

    pub(super) fn emit_block_stmts(&mut self, stmts: &[Stmt], result: &Expr) {
        let _ = self.emit_block_stmts_for(0, stmts, result, false);
    }

    fn emit_block_stmts_for(
        &mut self,
        block_key: usize,
        stmts: &[Stmt],
        result: &Expr,
        in_tail: bool,
    ) -> Option<(ActiveSession<'a>, String)> {
        let mut pending_muts: Vec<(String, Option<usize>)> = Vec::new();
        let mut pending_chain: Option<(ActiveSession<'a>, String)> = None;
        let mut i = 0;
        while i < stmts.len() {
            self.finish_due_let_muts(&mut pending_muts, i);
            if block_key != 0
                && let Some(chain) = self.transient_plan.let_chains.get(&(block_key, i)).cloned()
            {
                let (next_i, res_chain) = self.emit_let_chain_session(stmts, &chain);
                if res_chain.is_some() {
                    pending_chain = res_chain;
                }
                i = next_i;
                continue;
            }
            if matches!(stmts[i], Stmt::Fun { rec: true, .. }) {
                let mut end = i + 1;
                while end < stmts.len() && matches!(stmts[end], Stmt::Fun { rec: true, .. }) {
                    end += 1;
                }
                self.emit_rec_fun_run(&stmts[i..end], &stmts[end..], Some(result));
                i = end;
                continue;
            }
            self.emit_single_block_stmt(
                block_key,
                i,
                &stmts[i],
                &stmts[i + 1..],
                result,
                in_tail,
                &mut pending_muts,
            );
            i += 1;
        }
        for (name, _) in pending_muts {
            self.finish_let_mut_session(&name);
        }
        pending_chain
    }

    fn finish_due_let_muts(&mut self, pending_muts: &mut Vec<(String, Option<usize>)>, idx: usize) {
        let mut k = 0;
        while k < pending_muts.len() {
            if pending_muts[k].1 == Some(idx) {
                let (name, _) = pending_muts.remove(k);
                self.finish_let_mut_session(&name);
            } else {
                k += 1;
            }
        }
    }

    #[expect(clippy::too_many_arguments, reason = "block statement emitter helper")]
    fn emit_single_block_stmt(
        &mut self,
        block_key: usize,
        idx: usize,
        stmt: &Stmt,
        rest: &[Stmt],
        result: &Expr,
        in_tail: bool,
        pending_muts: &mut Vec<(String, Option<usize>)>,
    ) {
        match stmt {
            Stmt::Var { name, ty, value } if block_key != 0 => {
                self.line(value.span);
                if let Some(entry) =
                    self.try_open_let_mut_session(block_key, idx, name, ty.as_deref(), value)
                {
                    pending_muts.push(entry);
                } else {
                    self.stmt(stmt);
                }
            }
            Stmt::Let {
                pat: Pat::Bind(name),
                binder_types,
                value,
            } => {
                self.line(value.span);
                if self.try_transient_let_alias(name, value) {
                    return;
                }
                if self.try_bind_scalar_ref(name, value, rest, result) {
                    return;
                }
                if block_rest_uses(name, rest, result) {
                    let v = self.expr_typed(value);
                    if v.ty.is_none()
                        && let Some(gt) = self.should_unbox_let_list_in(
                            name,
                            binder_types,
                            value,
                            rest,
                            result,
                            in_tail,
                        )
                    {
                        let code = self.coerce(v, Some(&gt));
                        self.bind_typed(name, code, Some(gt));
                    } else {
                        self.bind_typed(name, v.code, v.ty);
                    }
                    self.record_local_schema_or_codec(name, value);
                } else {
                    self.discard(value);
                }
            }
            Stmt::Let {
                pat,
                binder_types,
                value,
            } if !matches!(pat, Pat::Wild | Pat::Lit(Lit::Unit)) => {
                self.line(value.span);
                let v = self.expr_typed(value);
                let v = self.spill_typed(v);
                self.destructure_with_types_and_list_use(
                    pat,
                    v.code.doc,
                    v.ty,
                    binder_types,
                    |g, name| g.rest_uses_as_typed_list_in(name, rest, result, in_tail),
                );
            }
            Stmt::Fun {
                name,
                rec: false,
                dicts,
                value,
                ..
            } => {
                self.line(value.span);
                self.emit_nonrec_fun(name, dicts, value, rest, Some(result));
            }
            _ => self.stmt(stmt),
        }
    }
}

/// Whether `name` is referenced anywhere in `rest` or `result`.
fn block_rest_uses(name: &str, rest: &[Stmt], result: &Expr) -> bool {
    rest.iter().any(|stmt| match stmt {
        Stmt::Let { value: v, .. }
        | Stmt::Var { value: v, .. }
        | Stmt::Expr(v)
        | Stmt::Fun { value: v, .. } => expr_mentions(v, name),
        Stmt::Assign(lhs, v) => lhs == name || expr_mentions(v, name),
    }) || expr_mentions(result, name)
}

fn expr_mentions(e: &Expr, name: &str) -> bool {
    e.uses(name) > 0 || mentions_var(e, name)
}

fn mentions_var(e: &Expr, name: &str) -> bool {
    match &e.kind {
        ExprKind::Var(v) => v == name,
        ExprKind::Block(stmts, res) => {
            stmts.iter().any(|s| match s {
                Stmt::Assign(lhs, v) => lhs == name || mentions_var(v, name),
                Stmt::Let { value: v, .. }
                | Stmt::Var { value: v, .. }
                | Stmt::Expr(v)
                | Stmt::Fun { value: v, .. } => mentions_var(v, name),
            }) || mentions_var(res, name)
        }
        _ => {
            let mut found = false;
            e.each_child(&mut |c| found |= mentions_var(c, name));
            found
        }
    }
}

/// A literal or a name: evaluating it runs no code.
pub(super) fn plain(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::Lit(_) | ExprKind::Local(_) | ExprKind::Var(_) | ExprKind::Con(_)
    )
}

/// Whether `e` reads a `let mut` variable where it is evaluated.
pub(super) fn reads_variable(e: &Expr) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Var(_) => return true,
            ExprKind::Lambda { .. } | ExprKind::Task(_) => {}
            _ => cur.each_child(&mut |c| stack.push(c)),
        }
    }
    false
}
