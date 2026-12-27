//! Fold, pipeline, and linear-step emitters over [`super::super::SpecExpr`].

use flick_ir::TypeRef;

use crate::opt::transient::{CollectionKind, DeclineReason, SessionMarker};

use super::super::{SpecArm, SpecExpr, SpecExprKind, SpecPat, SpecStmt, ValueRep};
use super::escape::check_spec_no_mention;
use super::ops::{match_spec_fold_call, match_spec_update_call, peel_spec_fold_lambda};
use super::safety::check_spec_linear_step;
use super::{SpecRewriter, spec_let, spec_local, spec_marker_call, spec_unit};

type SavedArg = (String, Option<TypeRef>, ValueRep);

impl SpecRewriter<'_> {
    pub(super) fn try_rewrite_fold(&mut self, e: &SpecExpr) -> Option<SpecExpr> {
        let fold = match_spec_fold_call(e, self.defs, self.lang)?;
        if fold.right {
            return None;
        }
        let (acc_param, elem_param, body) = peel_spec_fold_lambda(fold.cb, false)?;
        let coll = self.infer_collection(body, acc_param, false)?;
        if !self.caps.supports(coll) {
            self.record_decline(DeclineReason::DisabledByTarget);
            return None;
        }
        match check_spec_linear_step(body, acc_param, false, coll, self.defs, self.module_name) {
            Ok(true) => {}
            Ok(false) => return None,
            Err(reason) => {
                self.record_decline(reason);
                return None;
            }
        }
        self.stats.fold_left_sessions += 1;
        let span = e.span;
        let xs_name = self.next_name("xs");
        let init_name = self.next_name("init");
        let sess_name = self.next_name("sess");
        let mut stmts = Vec::new();
        let xs_ty = fold.xs.ty.clone();
        let xs_rep = fold.xs.rep.clone();
        let init_ty = fold.init.ty.clone();
        let init_rep = fold.init.rep.clone();
        if fold.piped {
            let xs_val = self.rewrite_expr(fold.xs);
            let init_val = self.rewrite_expr(fold.init);
            stmts.push(spec_let(&xs_name, xs_val, xs_rep.clone()));
            stmts.push(spec_let(&init_name, init_val, init_rep.clone()));
        } else {
            let init_val = self.rewrite_expr(fold.init);
            let xs_val = self.rewrite_expr(fold.xs);
            stmts.push(spec_let(&init_name, init_val, init_rep.clone()));
            stmts.push(spec_let(&xs_name, xs_val, xs_rep.clone()));
        }
        let begin = spec_marker_call(
            SessionMarker::begin(coll),
            vec![spec_local(&init_name, span, init_ty, init_rep)],
            span,
            None,
            &ValueRep::Boxed,
        );
        stmts.push(spec_let(&sess_name, begin, ValueRep::Boxed));

        let mut loop_stmts = Vec::new();
        self.emit_linear_step(&sess_name, coll, body, acc_param, false, &mut loop_stmts);
        let loop_body = SpecExpr::boxed(
            SpecExprKind::Block(loop_stmts, Box::new(spec_unit(span))),
            span,
            None,
        );
        stmts.push(SpecStmt::Expr(SpecExpr::boxed(
            SpecExprKind::Each {
                stop: None,
                pat: elem_param.pat.clone(),
                binder_types: elem_param.binder_reps.clone(),
                source: Box::new(spec_local(&xs_name, span, xs_ty, xs_rep)),
                body: Box::new(loop_body),
            },
            span,
            None,
        )));
        let freeze = spec_marker_call(
            SessionMarker::freeze(coll),
            vec![spec_local(&sess_name, span, None, ValueRep::Boxed)],
            span,
            e.ty.as_ref(),
            &e.rep,
        );
        Some(SpecExpr {
            kind: SpecExprKind::Block(stmts, Box::new(freeze)),
            span,
            ty: e.ty.clone(),
            rep: e.rep.clone(),
        })
    }

    pub(super) fn try_rewrite_nested_pipeline(&mut self, e: &SpecExpr) -> Option<SpecExpr> {
        let outer = match_spec_update_call(e, self.defs, self.module_name)?;
        let coll = outer.collection;
        let mut steps = vec![outer];
        let mut cur = steps[0].target;
        while let Some(inner) = match_spec_update_call(cur, self.defs, self.module_name) {
            if inner.collection != coll {
                self.record_decline(DeclineReason::MixedCollection);
                break;
            }
            cur = inner.target;
            steps.push(inner);
        }
        if steps.len() < 2 {
            return None;
        }
        if !self.caps.supports(coll) {
            self.record_decline(DeclineReason::DisabledByTarget);
            return None;
        }
        self.stats.pipeline_sessions += 1;
        let span = e.span;
        let mut stmts = Vec::new();
        let mut pre: Vec<Option<Vec<SavedArg>>> = vec![None; steps.len()];
        for (idx, step) in steps.iter().enumerate() {
            if !step.piped {
                let mut names = Vec::with_capacity(step.args.len());
                for arg in &step.args {
                    let an = self.next_name("arg");
                    let av = self.rewrite_expr(arg);
                    let rep = av.rep.clone();
                    let ty = av.ty.clone();
                    stmts.push(spec_let(&an, av, rep.clone()));
                    names.push((an, ty, rep));
                }
                pre[idx] = Some(names);
            }
        }
        let sess_name = self.next_name("sess");
        let base_val = self.rewrite_expr(cur);
        stmts.push(spec_let(
            &sess_name,
            spec_marker_call(
                SessionMarker::begin(coll),
                vec![base_val],
                span,
                None,
                &ValueRep::Boxed,
            ),
            ValueRep::Boxed,
        ));
        for idx in (0..steps.len()).rev() {
            let step = &steps[idx];
            let mut call_args: Vec<SpecExpr> = if let Some(saved) = pre[idx].take() {
                saved
                    .into_iter()
                    .map(|(n, t, r)| spec_local(&n, span, t, r))
                    .collect()
            } else {
                step.args.iter().map(|a| self.rewrite_expr(a)).collect()
            };
            call_args.push(spec_local(&sess_name, span, None, ValueRep::Boxed));
            stmts.push(SpecStmt::Expr(spec_marker_call(
                SessionMarker::from_update(coll, step.op),
                call_args,
                span,
                None,
                &ValueRep::Boxed,
            )));
        }
        let freeze = spec_marker_call(
            SessionMarker::freeze(coll),
            vec![spec_local(&sess_name, span, None, ValueRep::Boxed)],
            span,
            e.ty.as_ref(),
            &e.rep,
        );
        Some(SpecExpr {
            kind: SpecExprKind::Block(stmts, Box::new(freeze)),
            span,
            ty: e.ty.clone(),
            rep: e.rep.clone(),
        })
    }

    #[expect(
        clippy::too_many_lines,
        reason = "emits piped, direct, branch, match, and block linear SpecExpr steps"
    )]
    pub(super) fn emit_linear_step(
        &mut self,
        sess_name: &str,
        coll: CollectionKind,
        e: &SpecExpr,
        name: &str,
        is_var: bool,
        out: &mut Vec<SpecStmt>,
    ) {
        match &e.kind {
            SpecExprKind::Local(n) if !is_var && n == name => return,
            SpecExprKind::Var(n) if is_var && n == name => return,
            _ => {}
        }
        if let Some(upd) = match_spec_update_call(e, self.defs, self.module_name) {
            let span = e.span;
            if upd.piped {
                self.emit_linear_step(sess_name, coll, upd.target, name, is_var, out);
                let mut args: Vec<SpecExpr> =
                    upd.args.iter().map(|a| self.rewrite_expr(a)).collect();
                args.push(spec_local(sess_name, span, None, ValueRep::Boxed));
                out.push(SpecStmt::Expr(spec_marker_call(
                    SessionMarker::from_update(coll, upd.op),
                    args,
                    span,
                    None,
                    &ValueRep::Boxed,
                )));
            } else {
                let leaf = match &upd.target.kind {
                    SpecExprKind::Local(n) => !is_var && n == name,
                    SpecExprKind::Var(n) => is_var && n == name,
                    _ => false,
                };
                let mut args = Vec::with_capacity(upd.args.len() + 1);
                if leaf {
                    for a in &upd.args {
                        args.push(self.rewrite_expr(a));
                    }
                } else {
                    for a in &upd.args {
                        let tmp = self.next_name("arg");
                        let v = self.rewrite_expr(a);
                        let rep = v.rep.clone();
                        let ty = v.ty.clone();
                        out.push(spec_let(&tmp, v, rep.clone()));
                        args.push(spec_local(&tmp, span, ty, rep));
                    }
                    self.emit_linear_step(sess_name, coll, upd.target, name, is_var, out);
                }
                args.push(spec_local(sess_name, span, None, ValueRep::Boxed));
                out.push(SpecStmt::Expr(spec_marker_call(
                    SessionMarker::from_update(coll, upd.op),
                    args,
                    span,
                    None,
                    &ValueRep::Boxed,
                )));
            }
            return;
        }
        match &e.kind {
            SpecExprKind::If(c, t, f) => {
                let cond = self.rewrite_expr(c);
                let (mut ts, mut fs) = (Vec::new(), Vec::new());
                self.emit_linear_step(sess_name, coll, t, name, is_var, &mut ts);
                self.emit_linear_step(sess_name, coll, f, name, is_var, &mut fs);
                out.push(SpecStmt::Expr(SpecExpr::boxed(
                    SpecExprKind::If(
                        Box::new(cond),
                        Box::new(SpecExpr::boxed(
                            SpecExprKind::Block(ts, Box::new(spec_unit(t.span))),
                            t.span,
                            None,
                        )),
                        Box::new(SpecExpr::boxed(
                            SpecExprKind::Block(fs, Box::new(spec_unit(f.span))),
                            f.span,
                            None,
                        )),
                    ),
                    e.span,
                    None,
                )));
            }
            SpecExprKind::Match(s, arms) => {
                let scrut = self.rewrite_expr(s);
                let mut new_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let mut stmts = Vec::new();
                    self.emit_linear_step(sess_name, coll, &arm.body, name, is_var, &mut stmts);
                    new_arms.push(SpecArm {
                        pat: arm.pat.clone(),
                        binder_reps: arm.binder_reps.clone(),
                        guard: arm.guard.as_ref().map(|g| self.rewrite_expr(g)),
                        body: SpecExpr::boxed(
                            SpecExprKind::Block(stmts, Box::new(spec_unit(arm.body.span))),
                            arm.body.span,
                            None,
                        ),
                    });
                }
                out.push(SpecStmt::Expr(SpecExpr::boxed(
                    SpecExprKind::Match(Box::new(scrut), new_arms),
                    e.span,
                    None,
                )));
            }
            SpecExprKind::Block(stmts, res) => {
                let mut cur = name.to_owned();
                let mut cur_var = is_var;
                for stmt in stmts {
                    if let SpecStmt::Let {
                        pat: SpecPat::Bind(alias),
                        value,
                        ..
                    } = stmt
                        && check_spec_no_mention(value, &cur, cur_var).is_err()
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
