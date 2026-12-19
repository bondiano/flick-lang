//! Automatic transient-session emission for the four approved linear shapes
//! (`#1055`): `List.fold_left`/`List.fold_right`, nested update pipelines,
//! single-use `let` chains, and uncaptured `let mut` / self-tail loops.

use flick_backend_support::opt::transient::ops::{match_fold_call, match_update_call};
use flick_backend_support::opt::transient::{FoldSessionPlan, LetChainPlan, expr_key};
use flick_ir::{Expr, ExprKind, IrType, Param, Pat, Stage, Stmt};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::go_type::{GoType, Typed};
use super::layout::{Code, block, call, statement};
use super::names;
use super::transient_emit::{ActiveSession, expr_uses_binding};

impl<'a> Gen<'a> {
    /// Emits an approved `List.fold_left` / `List.fold_right` transient session
    /// directly as a Go loop over a single edit-token session.
    pub(super) fn try_transient_fold(
        &mut self,
        e: &Expr,
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let plan = self.transient_plan.folds.get(&expr_key(e))?.clone();
        let fold = match_fold_call(e, self.input.lang)?;
        let (elem_param, body) = peel_fold_elem_param(fold.cb, plan.right)?;
        let list_gt = if let Some((pv, _)) = piped {
            pv.ty.clone().filter(|gt| matches!(gt, GoType::List(_)))
        } else {
            self.predict_go_type(fold.xs, &[])
                .or_else(|| self.go_type_of(fold.xs.ty.as_deref()))
                .filter(|gt| matches!(gt, GoType::List(_)))
        };
        let (init_code, xs_code) = if let Some((xs_v, _)) = piped {
            let ic = self.expr(fold.init);
            let xc = if let Some(ref lg) = list_gt {
                self.coerce(xs_v.clone(), Some(lg))
            } else {
                self.to_value(xs_v.clone())
            };
            (ic, xc)
        } else {
            let pair = self.ordered_into_spilled(&[fold.init, fold.xs], &[None, list_gt.clone()]);
            (pair[0], pair[1])
        };
        let (t_in, elem_gt) = self.emit_fold_input_slice(xs_code, list_gt.as_ref());
        let col_ty = e.ty.as_deref().or(fold.init.ty.as_deref());
        let effectful = self.fiber.is_some() && fold.stage != Stage::Pure;
        let out = if effectful && self.in_go_loop {
            let init_spilled = self.spill(init_code).doc;
            self.wrap_loop_iife(|g| {
                g.emit_fold_session_loop(
                    &plan,
                    col_ty,
                    init_spilled,
                    t_in,
                    elem_gt.as_ref(),
                    elem_param,
                    body,
                    effectful,
                )
            })
        } else {
            self.emit_fold_session_loop(
                &plan,
                col_ty,
                init_code.doc,
                t_in,
                elem_gt.as_ref(),
                elem_param,
                body,
                effectful,
            )
        };
        Some(Typed {
            code: out,
            ty: None,
        })
    }

    fn emit_fold_input_slice(
        &mut self,
        xs_code: Code<'a>,
        list_gt: Option<&GoType>,
    ) -> (&'a str, Option<GoType>) {
        let a = self.a;
        let t_in = self.temp();
        if let Some(GoType::List(el)) = list_gt {
            self.register_go_type(el);
            let elem_ty = el.go_type();
            self.emit(docvec![
                a,
                "var ",
                t_in,
                " []",
                a.alloc_str(&elem_ty),
                " = ",
                xs_code.doc
            ]);
            (t_in, Some((**el).clone()))
        } else {
            self.emit(docvec![
                a,
                "var ",
                t_in,
                " []flickrt.Value = ",
                call(a, "flickrt.List", [xs_code.doc])
            ]);
            (t_in, None)
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "transient fold loop emission helper"
    )]
    fn emit_fold_session_loop(
        &mut self,
        plan: &FoldSessionPlan,
        col_ty: Option<&IrType>,
        init_doc: Document<'a>,
        t_in: &'a str,
        elem_gt: Option<&GoType>,
        elem_param: &Param,
        body: &Expr,
        effectful: bool,
    ) -> Code<'a> {
        let a = self.a;
        let sess = self.emit_begin_session(
            plan.collection,
            col_ty,
            init_doc,
            false,
            effectful && !self.in_go_loop,
        );
        let t_elem = self.temp();
        let prev_loop = self.in_go_loop;
        self.in_go_loop = true;
        let (mut stmts, ()) = self.in_loop_scope(elem_gt.is_none().then_some(t_elem), |g| {
            if effectful && let Some(fb) = g.fiber {
                g.emit(call(a, "flickrt.Check", [a.text(fb)]));
            }
            g.bind_fold_elem(elem_param, t_elem, elem_gt);
            g.emit_linear_step(&sess, body, &plan.acc_param, false);
        });
        self.in_go_loop = prev_loop;
        if plan.right {
            let t_idx = self.temp();
            stmts.insert(
                0,
                statement(a, docvec![a, t_elem, " := ", t_in, "[", t_idx, "]"]).into(),
            );
            self.emit(docvec![
                a,
                "for ",
                t_idx,
                " := len(",
                t_in,
                ") - 1; ",
                t_idx,
                " >= 0; ",
                t_idx,
                "-- ",
                block(a, stmts)
            ]);
        } else {
            self.emit(docvec![
                a,
                "for _, ",
                t_elem,
                " := range ",
                t_in,
                " ",
                block(a, stmts)
            ]);
        }
        self.emit_finish_call(&sess)
    }

    fn bind_fold_elem(&mut self, param: &Param, raw_var: &'a str, elem_gt: Option<&GoType>) {
        match &param.pat {
            Pat::Wild | Pat::Lit(flick_ir::Lit::Unit) => {}
            Pat::Bind(n) => {
                let want = self.go_type_of(param.ty.as_deref());
                let code = self.coerce(
                    Typed {
                        code: self.code(raw_var),
                        ty: elem_gt.cloned(),
                    },
                    want.as_ref(),
                );
                self.bind_typed(n, code, want);
            }
            pat => {
                self.destructure_with_types(
                    pat,
                    self.a.text(raw_var),
                    elem_gt.cloned(),
                    &param.binder_types,
                );
            }
        }
    }

    /// Emits an approved nested pipeline (`m |> insert ... |> insert ...` or
    /// `insert k2 v2 (insert k1 v1 m)`) in one transient session, preserving
    /// exact Flick operand evaluation order.
    pub(super) fn try_transient_pipeline(&mut self, e: &Expr) -> Option<Typed<'a>> {
        let coll = *self.transient_plan.nested_pipelines.get(&expr_key(e))?;
        let mut steps = Vec::new();
        let mut cur = e;
        while let Some(upd) = match_update_call(cur, self.input.builtins, self.module) {
            if upd.collection != coll {
                break;
            }
            cur = upd.target;
            steps.push(upd);
        }
        let base = cur;
        let repr = self.resolve_session_repr(coll, e.ty.as_deref().or(base.ty.as_deref()));
        let mut evald_before: Vec<Option<_>> = (0..steps.len()).map(|_| None).collect();
        // Evaluate outer non-piped arguments first in exact left-to-right order.
        for (idx, step) in steps.iter().enumerate() {
            if !step.piped {
                evald_before[idx] = Some(self.eval_update_args(&repr, step, true));
            }
        }
        let base_code = self.expr(base);
        let col_ty = e.ty.as_deref().or(base.ty.as_deref());
        let effectful = self.fiber.is_some();
        let mut run_chain = |g: &mut Self, base_doc| -> Code<'a> {
            let sess =
                g.emit_begin_session(coll, col_ty, base_doc, false, effectful && !g.in_go_loop);
            for idx in (0..steps.len()).rev() {
                let evald = match evald_before[idx].take() {
                    Some(pre) => pre,
                    None => g.eval_update_args(&sess.repr, &steps[idx], false),
                };
                g.emit_session_call(&sess, steps[idx].op, evald);
            }
            g.emit_finish_call(&sess)
        };
        let out = if effectful && self.in_go_loop {
            let base_spilled = self.spill(base_code).doc;
            self.wrap_loop_iife(|g| run_chain(g, base_spilled))
        } else {
            run_chain(self, base_code.doc)
        };
        Some(Typed {
            code: out,
            ty: None,
        })
    }

    /// Emits an approved single-use `Stmt::Let` chain starting at `stmts[start]`,
    /// returning `(next_stmt_idx, optional_result_session)` where `Some(sess)`
    /// means the block's final `result` expression is the closing update step.
    pub(super) fn emit_let_chain_session(
        &mut self,
        stmts: &[Stmt],
        plan: &LetChainPlan,
    ) -> (usize, Option<(ActiveSession<'a>, String)>) {
        let Stmt::Let {
            pat: Pat::Bind(first_name),
            value: first_val,
            ..
        } = &stmts[plan.start_stmt]
        else {
            unreachable!("approved let chain starts with Bind");
        };
        self.line(first_val.span);
        let first_upd = match_update_call(first_val, self.input.builtins, self.module)
            .expect("approved let chain step");
        let repr = self.resolve_session_repr(
            plan.collection,
            first_val.ty.as_deref().or(first_upd.target.ty.as_deref()),
        );
        let (first_args, base_code) = if first_upd.piped {
            let base = self.expr(first_upd.target);
            let args = self.eval_update_args(&repr, &first_upd, false);
            (args, base)
        } else {
            let args = self.eval_update_args(&repr, &first_upd, true);
            let base = self.expr(first_upd.target);
            (args, base)
        };
        let effectful = self.fiber.is_some();
        let sess = self.emit_begin_session(
            plan.collection,
            first_val.ty.as_deref().or(first_upd.target.ty.as_deref()),
            base_code.doc,
            false,
            effectful && !self.in_go_loop,
        );
        self.emit_session_call(&sess, first_upd.op, first_args);
        let mut last_name = first_name.clone();
        let mut step_cursor = 1usize;
        let mut idx = plan.start_stmt + 1;
        while idx <= plan.end_stmt {
            if step_cursor < plan.step_stmts.len() && plan.step_stmts[step_cursor] == idx {
                let Stmt::Let {
                    pat: Pat::Bind(next_name),
                    value: next_val,
                    ..
                } = &stmts[idx]
                else {
                    unreachable!("approved let chain step");
                };
                self.line(next_val.span);
                let upd = match_update_call(next_val, self.input.builtins, self.module)
                    .expect("approved let chain step");
                let evald = self.eval_update_args(&sess.repr, &upd, false);
                self.emit_session_call(&sess, upd.op, evald);
                last_name.clone_from(next_name);
                step_cursor += 1;
            } else {
                self.stmt(&stmts[idx]);
            }
            idx += 1;
        }
        if plan.result_is_step {
            (plan.end_stmt + 1, Some((sess, last_name)))
        } else {
            let finished = self.emit_finish_call(&sess);
            self.bind_typed(&last_name, finished, None);
            (plan.end_stmt + 1, None)
        }
    }

    /// Consumes a block's final `result` expression into a pending `let`-chain
    /// session and returns `<sess>.Finish()`.
    pub(super) fn finish_let_chain_result(
        &mut self,
        sess: &ActiveSession<'a>,
        result: &Expr,
        last_name: &str,
    ) -> Typed<'a> {
        self.line(result.span);
        self.emit_linear_step(sess, result, last_name, false);
        Typed {
            code: self.emit_finish_call(sess),
            ty: None,
        }
    }

    /// Handles `Stmt::Var` when `block_key` + `name` is an approved `let mut`
    /// transient session, opening the session instead of declaring a Go `var`.
    pub(super) fn try_open_let_mut_session(
        &mut self,
        block_key: usize,
        var_idx: usize,
        name: &str,
        ty: Option<&IrType>,
        value: &Expr,
    ) -> Option<(String, Option<usize>)> {
        let plan = self
            .transient_plan
            .let_muts
            .get(&(block_key, name.to_owned()))?
            .clone();
        if plan.var_idx != var_idx {
            return None;
        }
        let init = self.expr(value);
        let sess = self.emit_begin_session(
            plan.collection,
            ty.or(value.ty.as_deref()),
            init.doc,
            true,
            self.fiber.is_some() && !self.in_go_loop,
        );
        self.active_sessions.insert(name.to_owned(), sess);
        Some((name.to_owned(), plan.end_stmt_idx))
    }

    /// Materializes `var l_<name> flickrt.Value = <sess>.Finish()` for an active
    /// `let mut` session before it is read persistently.
    pub(super) fn finish_let_mut_session(&mut self, name: &str) {
        if let Some(sess) = self.active_sessions.remove(name) {
            let finished = self.emit_finish_call(&sess);
            self.bind_typed(name, finished, None);
        }
    }

    /// Intercepts `let alias = <linear step using active let mut>` inside a loop
    /// body, registering `alias` as a zero-cost handle to the same session.
    pub(super) fn try_transient_let_alias(&mut self, alias: &str, value: &Expr) -> bool {
        let owner = self
            .active_sessions
            .iter()
            .find(|(k, s)| expr_uses_binding(value, k, s.is_var))
            .map(|(k, s)| (k.clone(), s.clone()));
        let Some((src_name, src_sess)) = owner else {
            return false;
        };
        self.emit_linear_step(&src_sess, value, &src_name, src_sess.is_var);
        let root_owner = src_sess.alias_of.clone().unwrap_or(src_name.clone());
        if !src_sess.is_var {
            self.active_sessions.remove(&src_name);
        }
        self.active_sessions.insert(
            alias.to_owned(),
            ActiveSession {
                sess_var: src_sess.sess_var,
                repr: src_sess.repr,
                collection: src_sess.collection,
                is_var: false,
                alias_of: Some(root_owner),
            },
        );
        true
    }

    /// Intercepts `Stmt::Assign(lhs, rhs)` when `lhs` is an active `let mut`
    /// transient session, emitting in-place updates directly on the session.
    pub(super) fn try_transient_assign(&mut self, lhs: &str, rhs: &Expr) -> bool {
        let Some(var_sess) = self.active_sessions.get(lhs).filter(|s| s.is_var).cloned() else {
            return false;
        };
        let alias = self
            .active_sessions
            .iter()
            .find(|(_, s)| s.alias_of.as_deref() == Some(lhs))
            .map(|(k, _)| k.clone());
        if let Some(a_name) = alias {
            self.emit_linear_step(&var_sess, rhs, &a_name, false);
            self.active_sessions.remove(&a_name);
        } else {
            self.emit_linear_step(&var_sess, rhs, lhs, true);
        }
        true
    }

    /// Finishes an active self-tail loop session on a non-recursive tail exit,
    /// binds its current lexical name to `<sess>.Finish()`, emits `e`, and
    /// restores loop state for sibling branches.
    pub(super) fn try_exit_tail_session(&mut self, e: &Expr) -> bool {
        let Some((acc_name, sess)) = self
            .tail
            .as_ref()
            .and_then(|t| t.exit_session_if_no_jump(e))
        else {
            return false;
        };
        let cur_name = self
            .active_sessions
            .iter()
            .find(|(_, s)| s.sess_var == sess.sess_var)
            .map_or_else(|| acc_name.clone(), |(k, _)| k.clone());
        let saved_entry = self.active_sessions.remove(&cur_name);
        let saved_tail = self.tail.take();
        let finished = self.emit_finish_call(&sess);
        self.bind_typed(&cur_name, finished, None);
        self.tail_expr(e);
        self.tail = saved_tail;
        if let Some(entry) = saved_entry {
            self.active_sessions.insert(cur_name, entry);
        }
        true
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "self-tail loop transient jump emission helper"
    )]
    pub(super) fn emit_tail_session_jump(
        &mut self,
        sess: &ActiveSession<'a>,
        acc_name: &str,
        sess_idx: usize,
        args: &[&Expr],
        vars: &[&'a str],
        tail_types: &[Option<GoType>],
        before: &[usize],
        after: &[usize],
        state: Option<&'a str>,
        target_state: usize,
    ) {
        let cur_alias = self
            .active_sessions
            .iter()
            .find(|(_, s)| s.sess_var == sess.sess_var)
            .map_or_else(|| acc_name.to_owned(), |(k, _)| k.clone());
        let before_exprs: Vec<&Expr> = before.iter().map(|&i| args[i]).collect();
        let before_wants: Vec<Option<GoType>> =
            before.iter().map(|&i| tail_types[i].clone()).collect();
        let before_vals: Vec<_> = self
            .ordered_into(&before_exprs, &before_wants)
            .into_iter()
            .zip(&before_wants)
            .map(|(c, w)| {
                self.spill_typed(Typed {
                    code: c,
                    ty: w.clone(),
                })
                .code
            })
            .collect();
        self.emit_linear_step(sess, args[sess_idx], &cur_alias, false);
        let after_exprs: Vec<&Expr> = after.iter().map(|&i| args[i]).collect();
        let after_wants: Vec<Option<GoType>> =
            after.iter().map(|&i| tail_types[i].clone()).collect();
        let after_vals = self.ordered_into(&after_exprs, &after_wants);
        let changed: Vec<usize> = before.iter().chain(after.iter()).copied().collect();
        let values: Vec<_> = before_vals.into_iter().chain(after_vals).collect();
        if !changed.is_empty() {
            let a = self.a;
            let targets = a.join(changed.iter().map(|&i| a.text(vars[i])), a.text(", "));
            let rhs_docs = a.join(values.iter().map(|v| v.doc), a.text(", "));
            self.emit(docvec![a, targets, " = ", rhs_docs]);
        }
        if let Some(state) = state {
            self.emit(docvec![self.a, state, " = ", target_state]);
        }
        self.emit("continue");
    }
}

fn peel_fold_elem_param(cb: &Expr, right: bool) -> Option<(&Param, &Expr)> {
    let ExprKind::Lambda { params, body } = &cb.kind else {
        return None;
    };
    if params.len() == 2 && params[0].stage == Stage::Pure {
        let elem = if right { &params[0] } else { &params[1] };
        return Some((elem, body.as_ref()));
    }
    if params.len() == 1
        && params[0].stage == Stage::Pure
        && let ExprKind::Lambda {
            params: inner_params,
            body: inner_body,
        } = &body.kind
        && inner_params.len() == 1
    {
        let elem = if right { &params[0] } else { &inner_params[0] };
        return Some((elem, inner_body.as_ref()));
    }
    None
}

#[allow(dead_code)]
fn _keep_names() {
    let _ = names::local;
}
