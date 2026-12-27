//! Self-tail loop and linear step emitters for transient-session
//! materialization (`#2563`).

use crate::ir::{Arm, Expr, ExprKind, Param, Pat, Stmt, TypeRef};
use crate::tail::{Calls, Target, has_tail_call, self_call};

use super::materialize::{Rewriter, let_bind, let_bind_typed, local_expr, marker_call, unit_expr};
use super::ops::match_update_call;
use super::safety_escape::check_no_mention;
use super::session::SessionMarker;
use super::{CollectionKind, TailSessionPlan};

impl Rewriter<'_> {
    pub(super) fn emit_tail_session(
        &mut self,
        body: &Expr,
        target: Target,
        params: &[Param],
        plan: &TailSessionPlan,
    ) -> Expr {
        self.changed = true;
        let span = body.span;
        let sess_name = self.next_name("sess");
        let loop_id = self.next_name("tail");
        let mut outer_stmts = vec![let_bind(
            &sess_name,
            marker_call(
                SessionMarker::begin(plan.collection),
                vec![local_expr(&plan.param_name, span)],
                span,
                None,
            ),
        )];
        let mut var_slots: Vec<Option<(String, String, Option<TypeRef>)>> =
            Vec::with_capacity(params.len());
        for (idx, p) in params.iter().enumerate() {
            if idx == plan.param_idx {
                var_slots.push(None);
                continue;
            }
            let Pat::Bind(pname) = &p.pat else {
                var_slots.push(None);
                continue;
            };
            let vname = self.next_name(&format!("p{idx}"));
            outer_stmts.push(Stmt::Var {
                name: vname.clone(),
                ty: p.ty.clone(),
                value: local_expr(pname, span),
            });
            var_slots.push(Some((pname.clone(), vname, p.ty.clone())));
        }

        let mut iter_stmts = Vec::new();
        for (pname, vname, ty) in var_slots.iter().flatten() {
            iter_stmts.push(let_bind_typed(
                pname,
                Expr::with_ty(ExprKind::Var(vname.clone()), span, ty.clone()),
                ty.clone(),
            ));
        }
        let members = [(target, params.len())];
        let iter_res = self.rewrite_tail_body(
            body,
            &members,
            plan,
            &sess_name,
            &loop_id,
            &var_slots,
            &plan.param_name,
        );
        let loop_body = Expr::new(ExprKind::Block(iter_stmts, Box::new(iter_res)), span);
        let ctrl = Expr::with_ty(
            ExprKind::ControlLoop {
                id: loop_id,
                condition: None,
                body: Box::new(loop_body),
                iterable: false,
            },
            span,
            body.ty.clone(),
        );
        Expr::with_ty(
            ExprKind::Block(outer_stmts, Box::new(ctrl)),
            span,
            body.ty.clone(),
        )
    }

    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "recursive self-tail transient loop body rewriter"
    )]
    fn rewrite_tail_body(
        &mut self,
        e: &Expr,
        members: &[(Target, usize)],
        plan: &TailSessionPlan,
        sess_name: &str,
        loop_id: &str,
        var_slots: &[Option<(String, String, Option<TypeRef>)>],
        cur_acc: &str,
    ) -> Expr {
        let span = e.span;
        if let Some((_, args)) = self_call(e, members, Calls::Direct) {
            let mut stmts = Vec::new();
            let mut next_vals: Vec<(usize, String)> = Vec::new();
            for (idx, arg) in args.iter().enumerate() {
                if idx == plan.param_idx {
                    self.emit_linear_step(
                        sess_name,
                        plan.collection,
                        arg,
                        cur_acc,
                        false,
                        &mut stmts,
                    );
                } else {
                    let tmp = self.next_name("next");
                    let val = self.rewrite_expr(arg);
                    stmts.push(let_bind(&tmp, val));
                    next_vals.push((idx, tmp));
                }
            }
            for (idx, tmp) in next_vals {
                if let Some((_, vname, _)) = &var_slots[idx] {
                    stmts.push(Stmt::Assign(vname.clone(), local_expr(&tmp, span)));
                }
            }
            return Expr::new(ExprKind::Block(stmts, Box::new(unit_expr(span))), span);
        }
        if !has_tail_call(e, members, Calls::Direct) {
            let freeze = marker_call(
                SessionMarker::freeze(plan.collection),
                vec![local_expr(sess_name, span)],
                span,
                None,
            );
            let exit_val = self.rewrite_expr(e);
            let stmts = vec![let_bind(cur_acc, freeze)];
            let brk = Expr::with_ty(
                ExprKind::LoopExit {
                    id: loop_id.to_owned(),
                    value: Some(Box::new(exit_val)),
                },
                span,
                e.ty.clone(),
            );
            return Expr::with_ty(ExprKind::Block(stmts, Box::new(brk)), span, e.ty.clone());
        }
        match &e.kind {
            ExprKind::If(c, t, f) => Expr::with_ty(
                ExprKind::If(
                    Box::new(self.rewrite_expr(c)),
                    Box::new(self.rewrite_tail_body(
                        t, members, plan, sess_name, loop_id, var_slots, cur_acc,
                    )),
                    Box::new(self.rewrite_tail_body(
                        f, members, plan, sess_name, loop_id, var_slots, cur_acc,
                    )),
                ),
                span,
                e.ty.clone(),
            ),
            ExprKind::Match(s, arms) => Expr::with_ty(
                ExprKind::Match(
                    Box::new(self.rewrite_expr(s)),
                    arms.iter()
                        .map(|a| Arm {
                            pat: a.pat.clone(),
                            guard: a.guard.as_ref().map(|g| self.rewrite_expr(g)),
                            body: self.rewrite_tail_body(
                                &a.body, members, plan, sess_name, loop_id, var_slots, cur_acc,
                            ),
                            binder_types: a.binder_types.clone(),
                        })
                        .collect(),
                ),
                span,
                e.ty.clone(),
            ),
            ExprKind::Block(stmts, res) => {
                let mut cur = cur_acc.to_owned();
                let mut out = Vec::with_capacity(stmts.len());
                for stmt in stmts {
                    if let Stmt::Let {
                        pat: Pat::Bind(alias),
                        value,
                        ..
                    } = stmt
                        && check_no_mention(value, &cur, false).is_err()
                    {
                        self.emit_linear_step(
                            sess_name,
                            plan.collection,
                            value,
                            &cur,
                            false,
                            &mut out,
                        );
                        cur.clone_from(alias);
                        continue;
                    }
                    out.push(self.rewrite_stmt(stmt));
                }
                let next_res =
                    self.rewrite_tail_body(res, members, plan, sess_name, loop_id, var_slots, &cur);
                Expr::with_ty(ExprKind::Block(out, Box::new(next_res)), span, e.ty.clone())
            }
            _ => unreachable!("safety analysis approved only linear tail bodies"),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "handles piped, direct, conditional, match, and block linear updates"
    )]
    pub(super) fn emit_linear_step(
        &mut self,
        sess_name: &str,
        coll: CollectionKind,
        e: &Expr,
        name: &str,
        is_var: bool,
        out: &mut Vec<Stmt>,
    ) {
        match &e.kind {
            ExprKind::Local(n) if !is_var && n == name => return,
            ExprKind::Var(n) if is_var && n == name => return,
            _ => {}
        }
        if let Some(upd) = match_update_call(e, self.builtins, self.module_name) {
            let span = e.span;
            if upd.piped {
                self.emit_linear_step(sess_name, coll, upd.target, name, is_var, out);
                let mut args: Vec<Expr> = upd.args.iter().map(|a| self.rewrite_expr(a)).collect();
                args.push(local_expr(sess_name, span));
                out.push(Stmt::Expr(marker_call(
                    SessionMarker::from_update(coll, upd.op),
                    args,
                    span,
                    None,
                )));
            } else {
                let target_is_leaf = match &upd.target.kind {
                    ExprKind::Local(n) => !is_var && n == name,
                    ExprKind::Var(n) => is_var && n == name,
                    _ => false,
                };
                let mut args = Vec::with_capacity(upd.args.len() + 1);
                if target_is_leaf {
                    for a in &upd.args {
                        args.push(self.rewrite_expr(a));
                    }
                } else {
                    for a in &upd.args {
                        let tmp = self.next_name("arg");
                        let v = self.rewrite_expr(a);
                        out.push(let_bind(&tmp, v));
                        args.push(local_expr(&tmp, span));
                    }
                    self.emit_linear_step(sess_name, coll, upd.target, name, is_var, out);
                }
                args.push(local_expr(sess_name, span));
                out.push(Stmt::Expr(marker_call(
                    SessionMarker::from_update(coll, upd.op),
                    args,
                    span,
                    None,
                )));
            }
            return;
        }
        match &e.kind {
            ExprKind::If(c, t, f) => {
                let cond = self.rewrite_expr(c);
                let mut ts = Vec::new();
                let mut fs = Vec::new();
                self.emit_linear_step(sess_name, coll, t, name, is_var, &mut ts);
                self.emit_linear_step(sess_name, coll, f, name, is_var, &mut fs);
                out.push(Stmt::Expr(Expr::new(
                    ExprKind::If(
                        Box::new(cond),
                        Box::new(Expr::new(
                            ExprKind::Block(ts, Box::new(unit_expr(t.span))),
                            t.span,
                        )),
                        Box::new(Expr::new(
                            ExprKind::Block(fs, Box::new(unit_expr(f.span))),
                            f.span,
                        )),
                    ),
                    e.span,
                )));
            }
            ExprKind::Match(s, arms) => {
                let scrut = self.rewrite_expr(s);
                let mut new_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let mut body_stmts = Vec::new();
                    self.emit_linear_step(
                        sess_name,
                        coll,
                        &arm.body,
                        name,
                        is_var,
                        &mut body_stmts,
                    );
                    new_arms.push(Arm {
                        pat: arm.pat.clone(),
                        guard: arm.guard.as_ref().map(|g| self.rewrite_expr(g)),
                        body: Expr::new(
                            ExprKind::Block(body_stmts, Box::new(unit_expr(arm.body.span))),
                            arm.body.span,
                        ),
                        binder_types: arm.binder_types.clone(),
                    });
                }
                out.push(Stmt::Expr(Expr::new(
                    ExprKind::Match(Box::new(scrut), new_arms),
                    e.span,
                )));
            }
            ExprKind::Block(stmts, res) => {
                let mut cur = name.to_owned();
                let mut cur_var = is_var;
                for stmt in stmts {
                    if let Stmt::Let {
                        pat: Pat::Bind(alias),
                        value,
                        ..
                    } = stmt
                        && check_no_mention(value, &cur, cur_var).is_err()
                    {
                        self.emit_linear_step(sess_name, coll, value, &cur, cur_var, out);
                        cur.clone_from(alias);
                        cur_var = false;
                        continue;
                    }
                    out.push(self.rewrite_stmt(stmt));
                }
                self.emit_linear_step(sess_name, coll, res, &cur, cur_var, out);
            }
            _ => unreachable!("safety analysis approved only linear update steps"),
        }
    }
}
