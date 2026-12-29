//! Session emitters for folds, nested pipelines, and `let` chains (`#2563`).

use crate::ir::{Expr, ExprKind, Lang, Param, Pat, Span, Stage, Stmt};

use super::materialize::{Rewriter, let_bind, let_bind_typed, local_expr, marker_call, unit_expr};
use super::ops::{match_fold_call, match_update_call};
use super::session::SessionMarker;
use super::{CollectionKind, FoldSessionPlan, LetChainPlan};

impl Rewriter<'_> {
    pub(super) fn emit_fold_session(&mut self, e: &Expr, plan: &FoldSessionPlan) -> Expr {
        let Some(fold) = match_fold_call(e, self.lang) else {
            return e.clone();
        };
        let Some((elem_param, body)) = peel_fold_elem_param(fold.cb, plan.right) else {
            return e.clone();
        };
        // The public List module can re-export reverse. Lowering needs
        // its defining global, and cannot use a user module in its place.
        let reverse = if plan.right {
            let Some(binding) = self.lang.get(Lang::ListReverse) else {
                return e.clone();
            };
            Some(binding)
        } else {
            None
        };
        self.changed = true;
        let span = e.span;
        let xs_name = self.next_name("xs");
        let init_name = self.next_name("init");
        let sess_name = self.next_name("sess");
        let mut stmts = Vec::new();
        if fold.piped {
            let xs_val = self.rewrite_expr(fold.xs);
            let init_val = self.rewrite_expr(fold.init);
            stmts.push(let_bind(&xs_name, xs_val));
            stmts.push(let_bind(&init_name, init_val));
        } else {
            let init_val = self.rewrite_expr(fold.init);
            let xs_val = self.rewrite_expr(fold.xs);
            stmts.push(let_bind(&init_name, init_val));
            stmts.push(let_bind(&xs_name, xs_val));
        }
        stmts.push(let_bind(
            &sess_name,
            marker_call(
                SessionMarker::begin(plan.collection),
                vec![local_expr(&init_name, span)],
                span,
                None,
            ),
        ));
        let source = if let Some((module, name)) = reverse {
            Expr::new(
                ExprKind::App {
                    func: Box::new(Expr::new(
                        ExprKind::Global {
                            module: module.to_owned(),
                            name: name.to_owned(),
                            type_args: Vec::new(),
                        },
                        span,
                    )),
                    arg: Box::new(local_expr(&xs_name, span)),
                    stage: Stage::Pure,
                    arg_first: false,
                },
                span,
            )
        } else {
            local_expr(&xs_name, span)
        };
        let mut loop_stmts = Vec::new();
        self.emit_linear_step(
            &sess_name,
            plan.collection,
            body,
            &plan.acc_param,
            false,
            &mut loop_stmts,
        );
        let loop_body = Expr::new(ExprKind::Block(loop_stmts, Box::new(unit_expr(span))), span);
        stmts.push(Stmt::Expr(Expr::new(
            ExprKind::Each {
                stop: None,
                pat: elem_param.pat.clone(),
                binder_types: elem_param.binder_types.clone(),
                source: Box::new(source),
                body: Box::new(loop_body),
            },
            span,
        )));
        let freeze = marker_call(
            SessionMarker::freeze(plan.collection),
            vec![local_expr(&sess_name, span)],
            span,
            e.ty.as_ref(),
        );
        Expr::with_ty(ExprKind::Block(stmts, Box::new(freeze)), span, e.ty.clone())
    }

    pub(super) fn emit_nested_pipeline(&mut self, e: &Expr, coll: CollectionKind) -> Expr {
        let mut steps = Vec::new();
        let mut cur = e;
        while let Some(upd) = match_update_call(cur, self.builtins, self.module_name) {
            if upd.collection != coll {
                break;
            }
            cur = upd.target;
            steps.push(upd);
        }
        if steps.len() < 2 {
            return e.clone();
        }
        self.changed = true;
        let span = e.span;
        let mut stmts = Vec::new();
        let mut pre_evald: Vec<Option<Vec<String>>> = vec![None; steps.len()];
        for (idx, step) in steps.iter().enumerate() {
            if !step.piped {
                let mut names = Vec::with_capacity(step.args.len());
                for arg in &step.args {
                    let aname = self.next_name("arg");
                    let aexpr = self.rewrite_expr(arg);
                    stmts.push(let_bind(&aname, aexpr));
                    names.push(aname);
                }
                pre_evald[idx] = Some(names);
            }
        }
        let sess_name = self.next_name("sess");
        let base_expr = self.rewrite_expr(cur);
        stmts.push(let_bind(
            &sess_name,
            marker_call(SessionMarker::begin(coll), vec![base_expr], span, None),
        ));
        for idx in (0..steps.len()).rev() {
            let step = &steps[idx];
            let mut call_args: Vec<Expr> = if let Some(names) = pre_evald[idx].take() {
                names.into_iter().map(|n| local_expr(&n, span)).collect()
            } else {
                step.args.iter().map(|a| self.rewrite_expr(a)).collect()
            };
            call_args.push(local_expr(&sess_name, span));
            stmts.push(Stmt::Expr(marker_call(
                SessionMarker::from_update(coll, step.op),
                call_args,
                span,
                None,
            )));
        }
        let freeze = marker_call(
            SessionMarker::freeze(coll),
            vec![local_expr(&sess_name, span)],
            span,
            e.ty.as_ref(),
        );
        Expr::with_ty(ExprKind::Block(stmts, Box::new(freeze)), span, e.ty.clone())
    }

    pub(super) fn emit_let_chain(
        &mut self,
        stmts: &[Stmt],
        plan: &LetChainPlan,
        out_stmts: &mut Vec<Stmt>,
        span: Span,
    ) -> (usize, Option<(String, CollectionKind, String)>) {
        let Stmt::Let {
            pat: Pat::Bind(first_name),
            value: first_val,
            ..
        } = &stmts[plan.start_stmt]
        else {
            unreachable!("approved let chain starts with Bind");
        };
        let first_upd = match_update_call(first_val, self.builtins, self.module_name)
            .expect("approved let chain first step");
        self.changed = true;
        let sess_name = self.next_name("sess");
        let coll = plan.collection;
        let mut step_args = if first_upd.piped {
            let base = self.rewrite_expr(first_upd.target);
            out_stmts.push(let_bind(
                &sess_name,
                marker_call(SessionMarker::begin(coll), vec![base], first_val.span, None),
            ));
            first_upd
                .args
                .iter()
                .map(|a| self.rewrite_expr(a))
                .collect::<Vec<_>>()
        } else {
            let mut names = Vec::with_capacity(first_upd.args.len());
            for a in &first_upd.args {
                let n = self.next_name("arg");
                let v = self.rewrite_expr(a);
                out_stmts.push(let_bind(&n, v));
                names.push(n);
            }
            let base = self.rewrite_expr(first_upd.target);
            out_stmts.push(let_bind(
                &sess_name,
                marker_call(SessionMarker::begin(coll), vec![base], first_val.span, None),
            ));
            names
                .into_iter()
                .map(|n| local_expr(&n, first_val.span))
                .collect()
        };
        step_args.push(local_expr(&sess_name, first_val.span));
        out_stmts.push(Stmt::Expr(marker_call(
            SessionMarker::from_update(coll, first_upd.op),
            step_args,
            first_val.span,
            None,
        )));

        let mut last_name = first_name.clone();
        let mut last_ty = first_val.ty.clone();
        let mut cursor = 1usize;
        for (idx, stmt) in stmts
            .iter()
            .enumerate()
            .take(plan.end_stmt + 1)
            .skip(plan.start_stmt + 1)
        {
            if cursor < plan.step_stmts.len() && plan.step_stmts[cursor] == idx {
                let Stmt::Let {
                    pat: Pat::Bind(next_name),
                    value: next_val,
                    ..
                } = stmt
                else {
                    unreachable!("approved let chain step");
                };
                let upd = match_update_call(next_val, self.builtins, self.module_name)
                    .expect("approved let chain step");
                let mut args: Vec<Expr> = upd.args.iter().map(|a| self.rewrite_expr(a)).collect();
                args.push(local_expr(&sess_name, next_val.span));
                out_stmts.push(Stmt::Expr(marker_call(
                    SessionMarker::from_update(coll, upd.op),
                    args,
                    next_val.span,
                    None,
                )));
                last_name.clone_from(next_name);
                last_ty.clone_from(&next_val.ty);
                cursor += 1;
            } else {
                out_stmts.push(self.rewrite_stmt(stmt));
            }
        }
        if plan.result_is_step {
            (plan.end_stmt + 1, Some((sess_name, coll, last_name)))
        } else {
            out_stmts.push(let_bind_typed(
                &last_name,
                marker_call(
                    SessionMarker::freeze(coll),
                    vec![local_expr(&sess_name, span)],
                    span,
                    last_ty.as_ref(),
                ),
                last_ty,
            ));
            (plan.end_stmt + 1, None)
        }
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
