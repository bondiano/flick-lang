//! Statements and loop expressions.

use std::slice;

use flick_backend_support::loops;
use flick_ir::{Expr, ExprKind, Lit, Pat, Stmt};
use flick_pretty::docvec;

use super::layout::{Code, block, single};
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
                let (stmts, ()) = self.block(|g| {
                    let c = g.expr_bool(condition).doc;
                    g.emit(docvec![a, "if !", c, " ", single(a, "break")]);
                    g.discard(body);
                });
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
    pub(super) fn emit_block_stmts(&mut self, stmts: &[Stmt], result: &Expr) {
        self.emit_block_stmts_in(stmts, result, false);
    }

    pub(super) fn emit_block_stmts_tail(&mut self, stmts: &[Stmt], result: &Expr) {
        self.emit_block_stmts_in(stmts, result, true);
    }

    fn emit_block_stmts_in(&mut self, stmts: &[Stmt], result: &Expr, in_tail: bool) {
        let mut i = 0;
        while i < stmts.len() {
            if matches!(stmts[i], Stmt::Fun { rec: true, .. }) {
                let mut end = i + 1;
                while end < stmts.len() && matches!(stmts[end], Stmt::Fun { rec: true, .. }) {
                    end += 1;
                }
                self.emit_rec_fun_run(&stmts[i..end], &stmts[end..], Some(result));
                i = end;
                continue;
            }
            let stmt = &stmts[i];
            let rest = &stmts[i + 1..];
            match stmt {
                Stmt::Let {
                    pat: Pat::Bind(name),
                    binder_types,
                    value,
                } => {
                    self.line(value.span);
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
            i += 1;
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
