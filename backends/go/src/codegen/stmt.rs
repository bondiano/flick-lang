//! Statements and loop expressions.

use std::{mem, slice};

use flick_backend_support::loops;
use flick_backend_support::opt::transient::expr_key;
use flick_ir::{Expr, ExprKind, Lit, Pat, Stmt};
use flick_pretty::docvec;

use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, block, single};
use super::transient_emit::ActiveSession;
use super::{Gen, names};

/// Lexical frame for a single-level `ControlLoop` emitting direct Go `for` /
/// `break` / `continue` without completion flags (`#2249`).
pub(super) struct DirectLoopFrame<'a> {
    pub(super) id: String,
    pub(super) result: Option<(&'a str, Option<GoType>)>,
    pub(super) barrier_depth: usize,
    pub(super) label: Option<&'a str>,
    pub(super) used_label: bool,
}

impl<'a> Gen<'a> {
    pub(super) fn control_loop_typed(&mut self, e: &Expr, want: Want<'_>) -> Typed<'a> {
        let ExprKind::ControlLoop {
            id,
            condition,
            body,
            iterable,
        } = &e.kind
        else {
            unreachable!("control_loop_typed called on non-ControlLoop");
        };
        let Some(info) = loops::direct_loop(id, condition.as_deref(), body, *iterable) else {
            let lowered = loops::lower(
                self.input.lang,
                id,
                condition.as_deref(),
                body,
                *iterable,
                e.span,
            );
            return self.eval(&lowered, want);
        };
        if info.has_value_break {
            let r_ty = match want {
                Want::Exact(gt) => Some(gt.clone()),
                Want::Value => None,
                Want::Any => self.go_type_of(e.ty.as_deref()),
            };
            if let Some(gt) = &r_ty {
                self.register_go_type(gt);
            }
            let r = self.temp();
            let go_ty = self.go_type_name(r_ty.as_ref());
            self.emit(docvec![self.a, "var ", r, " ", go_ty]);
            self.emit_guard(r);
            self.emit_direct_loop(id, condition.as_deref(), body, Some((r, r_ty.clone())));
            Typed {
                code: self.code(r),
                ty: r_ty,
            }
        } else {
            self.emit_direct_loop(id, condition.as_deref(), body, None);
            Typed {
                code: self.unit(),
                ty: None,
            }
        }
    }

    pub(super) fn control_loop_discard(&mut self, e: &Expr) {
        let ExprKind::ControlLoop {
            id,
            condition,
            body,
            iterable,
        } = &e.kind
        else {
            unreachable!("control_loop_discard called on non-ControlLoop");
        };
        if loops::direct_loop(id, condition.as_deref(), body, *iterable).is_some() {
            self.emit_direct_loop(id, condition.as_deref(), body, None);
        } else {
            let lowered = loops::lower(
                self.input.lang,
                id,
                condition.as_deref(),
                body,
                *iterable,
                e.span,
            );
            self.discard(&lowered);
        }
    }

    fn emit_direct_loop(
        &mut self,
        id: &str,
        condition: Option<&Expr>,
        body: &Expr,
        result: Option<(&'a str, Option<GoType>)>,
    ) {
        let a = self.a;
        let saved_funcs = self.local_funcs.clone();
        let prev_loop = self.in_go_loop;
        self.in_go_loop = true;
        self.break_barrier_depth += 1;
        let barrier_depth = self.break_barrier_depth;
        self.direct_loops.push(DirectLoopFrame {
            id: id.to_owned(),
            result,
            barrier_depth,
            label: None,
            used_label: false,
        });
        let (stmts, ()) = self.block(|g| {
            if let Some(cond) = condition {
                let c = g.expr_bool(cond).doc;
                g.emit(docvec![a, "if !", c, " ", single(a, "break")]);
            }
            g.discard(body);
        });
        let frame = self.direct_loops.pop().expect("matched direct loop frame");
        self.break_barrier_depth -= 1;
        self.in_go_loop = prev_loop;
        self.local_funcs = saved_funcs;
        if let Some(label) = frame.label.filter(|_| frame.used_label) {
            self.emit(docvec![a, label, ": for ", block(a, stmts)]);
        } else {
            self.emit(docvec![a, "for ", block(a, stmts)]);
        }
    }

    pub(super) fn emit_direct_loop_exit(&mut self, id: &str, value: Option<&Expr>) {
        let a = self.a;
        let idx = self
            .direct_loops
            .iter()
            .rposition(|f| f.id == id)
            .expect("direct loop exit must match an enclosing direct loop");
        let result = self.direct_loops[idx].result.clone();
        if let Some(val) = value {
            if let Some((r, r_ty)) = result {
                let v = self.expr_into(val, r_ty.as_ref());
                self.emit(docvec![a, r, " = ", v]);
            } else {
                self.discard(val);
            }
        }
        let needs_label = self.break_barrier_depth > self.direct_loops[idx].barrier_depth;
        let kw = if value.is_some() { "break" } else { "continue" };
        if needs_label {
            let label = if let Some(existing) = self.direct_loops[idx].label {
                existing
            } else {
                let fresh = a.alloc_str(&format!("loop_{}", self.temp()));
                self.direct_loops[idx].label = Some(fresh);
                fresh
            };
            self.direct_loops[idx].used_label = true;
            self.emit(docvec![a, kw, " ", label]);
        } else {
            self.emit(kw);
        }
    }

    pub(super) fn loop_expr(&mut self, e: &Expr) -> Code<'a> {
        let a = self.a;
        match &e.kind {
            ExprKind::ControlLoop { .. } => self.control_loop_typed(e, Want::Value).code,
            ExprKind::LoopExit { .. } => unreachable!("loop exits are lowered with their loop"),
            ExprKind::Loop { condition, body } => {
                let saved_funcs = self.local_funcs.clone();
                let prev_loop = self.in_go_loop;
                self.in_go_loop = true;
                self.break_barrier_depth += 1;
                let (stmts, ()) = self.block(|g| {
                    let c = g.expr_bool(condition).doc;
                    g.emit(docvec![a, "if !", c, " ", single(a, "break")]);
                    g.discard(body);
                });
                self.break_barrier_depth -= 1;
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
        let saved_depth = mem::replace(&mut self.expr_depth, 0);
        let pending = self.emit_block_stmts_for(expr_key(block_expr), stmts, result, false);
        self.expr_depth = saved_depth;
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
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Var(v) if v == name => return true,
            ExprKind::Block(stmts, res) => {
                for s in stmts {
                    match s {
                        Stmt::Assign(lhs, v) => {
                            if lhs == name {
                                return true;
                            }
                            stack.push(v);
                        }
                        Stmt::Let { value: v, .. }
                        | Stmt::Var { value: v, .. }
                        | Stmt::Expr(v)
                        | Stmt::Fun { value: v, .. } => stack.push(v),
                    }
                }
                stack.push(res);
            }
            _ => cur.each_child(&mut |c| stack.push(c)),
        }
    }
    false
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
