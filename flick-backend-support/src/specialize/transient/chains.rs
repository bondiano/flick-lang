//! Block-level (`let mut` and `let` chain) rewriting over [`super::super::SpecExpr`].

use std::collections::BTreeMap;

use flick_ir::{Lit, Span};

use crate::opt::transient::{CollectionKind, DeclineReason, SessionMarker};

use super::super::{SpecArm, SpecExpr, SpecExprKind, SpecPat, SpecStmt, ValueRep};
use super::escape::{check_spec_no_mention, check_spec_no_mention_stmt, spec_stmt_shadows};
use super::ops::match_spec_update_call;
use super::safety::check_spec_mut_stmt;
use super::{ActiveSpecMut, SpecRewriter, freeze_spec_var, spec_let, spec_local, spec_marker_call};

type TailChainSess = (String, CollectionKind, String);
type LetChainRewrite = (usize, Option<TailChainSess>);

impl SpecRewriter<'_> {
    pub(super) fn rewrite_block(
        &mut self,
        whole: &SpecExpr,
        stmts: &[SpecStmt],
        res: &SpecExpr,
    ) -> SpecExpr {
        let mut out_stmts = Vec::with_capacity(stmts.len());
        let mut active_muts: BTreeMap<String, ActiveSpecMut> = BTreeMap::new();
        let mut idx = 0usize;
        let mut pending_tail: Option<(String, CollectionKind, String)> = None;

        while idx < stmts.len() {
            let ending: Vec<String> = active_muts
                .iter()
                .filter(|(_, a)| a.end_stmt_idx == Some(idx))
                .map(|(k, _)| k.clone())
                .collect();
            for name in ending {
                if let Some(a) = active_muts.remove(&name) {
                    out_stmts.push(freeze_spec_var(&name, &a, whole.span));
                }
            }

            if let Some((next_idx, tail_sess)) =
                self.try_rewrite_let_chain(stmts, res, idx, &mut out_stmts, whole.span)
            {
                pending_tail = tail_sess;
                idx = next_idx;
                continue;
            }

            if let SpecStmt::Var { name, rep, value } = &stmts[idx]
                && let Some((coll, end_idx)) = self.try_plan_let_mut(stmts, idx, name)
            {
                let sess_name = self.next_name("sess");
                let init_val = self.rewrite_expr(value);
                out_stmts.push(spec_let(
                    &sess_name,
                    spec_marker_call(
                        SessionMarker::begin(coll),
                        vec![init_val],
                        value.span,
                        None,
                        &ValueRep::Boxed,
                    ),
                    ValueRep::Boxed,
                ));
                active_muts.insert(
                    name.clone(),
                    ActiveSpecMut {
                        sess_name,
                        collection: coll,
                        var_rep: rep.clone(),
                        var_ty: value.ty.clone(),
                        end_stmt_idx: end_idx,
                    },
                );
                self.stats.let_mut_sessions += 1;
                idx += 1;
                continue;
            }

            if let Some(rewritten) = self.try_rewrite_mut_stmt(&stmts[idx], &active_muts) {
                out_stmts.extend(rewritten);
                idx += 1;
                continue;
            }

            out_stmts.push(self.rewrite_stmt(&stmts[idx]));
            idx += 1;
        }

        for (name, a) in active_muts {
            out_stmts.push(freeze_spec_var(&name, &a, whole.span));
        }

        let next_res = if let Some((sess_name, coll, last_name)) = pending_tail {
            let mut step_stmts = Vec::new();
            self.emit_linear_step(&sess_name, coll, res, &last_name, false, &mut step_stmts);
            out_stmts.extend(step_stmts);
            spec_marker_call(
                SessionMarker::freeze(coll),
                vec![spec_local(&sess_name, res.span, None, ValueRep::Boxed)],
                res.span,
                res.ty.as_ref(),
                &res.rep,
            )
        } else {
            self.rewrite_expr(res)
        };
        SpecExpr {
            kind: SpecExprKind::Block(out_stmts, Box::new(next_res)),
            span: whole.span,
            ty: whole.ty.clone(),
            rep: whole.rep.clone(),
        }
    }

    fn try_plan_let_mut(
        &mut self,
        stmts: &[SpecStmt],
        var_idx: usize,
        var_name: &str,
    ) -> Option<(CollectionKind, Option<usize>)> {
        let coll = stmts[var_idx + 1..]
            .iter()
            .find_map(|s| self.infer_mut_stmt_collection(s, var_name))?;
        if !self.caps.supports(coll) {
            self.record_decline(DeclineReason::DisabledByTarget);
            return None;
        }
        let mut updates = 0u32;
        let mut in_loop = false;
        let mut end_idx = None;
        for (off, stmt) in stmts[var_idx + 1..].iter().enumerate() {
            let j = var_idx + 1 + off;
            if check_spec_no_mention_stmt(stmt, var_name, true).is_ok() {
                continue;
            }
            match check_spec_mut_stmt(stmt, var_name, coll, self.defs, self.module_name) {
                Ok((u, l)) => {
                    updates += u;
                    in_loop |= l;
                }
                Err(reason) => {
                    if in_loop || updates >= 2 {
                        end_idx = Some(j);
                        break;
                    }
                    self.record_decline(reason);
                    return None;
                }
            }
        }
        if !in_loop && updates < 2 {
            if updates > 0 {
                self.record_decline(DeclineReason::TooShort);
            }
            return None;
        }
        Some((coll, end_idx))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "matches and rewrites single-use SpecStmt::Let chains in one pass"
    )]
    fn try_rewrite_let_chain(
        &mut self,
        stmts: &[SpecStmt],
        res: &SpecExpr,
        start: usize,
        out: &mut Vec<SpecStmt>,
        span: Span,
    ) -> Option<LetChainRewrite> {
        let SpecStmt::Let {
            pat: SpecPat::Bind(first_name),
            value: first_val,
            ..
        } = &stmts[start]
        else {
            return None;
        };
        let first_upd = match_spec_update_call(first_val, self.defs, self.module_name)?;
        let coll = first_upd.collection;
        if !self.caps.supports(coll) {
            self.record_decline(DeclineReason::DisabledByTarget);
            return None;
        }
        let mut step_stmts = vec![start];
        let mut cur_name = first_name.as_str();
        let mut end_stmt = start;
        let mut j = start + 1;
        let mut saw_external_use = false;
        while j < stmts.len() {
            if check_spec_no_mention_stmt(&stmts[j], cur_name, false).is_ok() {
                j += 1;
                continue;
            }
            let SpecStmt::Let {
                pat: SpecPat::Bind(next_name),
                value: next_val,
                ..
            } = &stmts[j]
            else {
                if step_stmts.len() >= 2 {
                    saw_external_use = true;
                    break;
                }
                if let Err(r) = check_spec_no_mention_stmt(&stmts[j], cur_name, false) {
                    self.record_decline(r);
                }
                return None;
            };
            let Some(next_upd) = match_spec_update_call(next_val, self.defs, self.module_name)
            else {
                if step_stmts.len() >= 2 {
                    saw_external_use = true;
                    break;
                }
                if let Err(r) = check_spec_no_mention(next_val, cur_name, false) {
                    self.record_decline(r);
                }
                return None;
            };
            if next_upd.collection != coll
                || !matches!(&next_upd.target.kind, SpecExprKind::Local(n) if n == cur_name)
                || next_upd
                    .args
                    .iter()
                    .any(|a| check_spec_no_mention(a, cur_name, false).is_err())
            {
                if step_stmts.len() >= 2 {
                    saw_external_use = true;
                    break;
                }
                self.record_decline(DeclineReason::MultiUse);
                return None;
            }
            let mut dead_after = true;
            for later in &stmts[j + 1..] {
                if let Err(r) = check_spec_no_mention_stmt(later, cur_name, false) {
                    if step_stmts.len() >= 2 {
                        saw_external_use = true;
                        dead_after = false;
                        break;
                    }
                    self.record_decline(r);
                    return None;
                }
                if spec_stmt_shadows(later, cur_name, false) {
                    break;
                }
            }
            if !dead_after {
                break;
            }
            if let Err(r) = check_spec_no_mention(res, cur_name, false) {
                if step_stmts.len() >= 2 {
                    saw_external_use = true;
                    break;
                }
                self.record_decline(r);
                return None;
            }
            step_stmts.push(j);
            end_stmt = j;
            cur_name = next_name.as_str();
            j += 1;
        }
        let result_is_step = !saw_external_use
            && match_spec_update_call(res, self.defs, self.module_name).is_some_and(|u| {
                u.collection == coll
                    && matches!(&u.target.kind, SpecExprKind::Local(n) if n == cur_name)
                    && u.args
                        .iter()
                        .all(|a| check_spec_no_mention(a, cur_name, false).is_ok())
            });
        if step_stmts.len() + usize::from(result_is_step) < 2 {
            return None;
        }
        self.stats.pipeline_sessions += 1;
        let sess_name = self.next_name("sess");
        let mut first_args: Vec<SpecExpr> = if first_upd.piped {
            let base = self.rewrite_expr(first_upd.target);
            out.push(spec_let(
                &sess_name,
                spec_marker_call(
                    SessionMarker::begin(coll),
                    vec![base],
                    first_val.span,
                    None,
                    &ValueRep::Boxed,
                ),
                ValueRep::Boxed,
            ));
            first_upd
                .args
                .iter()
                .map(|a| self.rewrite_expr(a))
                .collect()
        } else {
            let mut saved = Vec::with_capacity(first_upd.args.len());
            for a in &first_upd.args {
                let an = self.next_name("arg");
                let av = self.rewrite_expr(a);
                let rep = av.rep.clone();
                let ty = av.ty.clone();
                out.push(spec_let(&an, av, rep.clone()));
                saved.push((an, ty, rep));
            }
            let base = self.rewrite_expr(first_upd.target);
            out.push(spec_let(
                &sess_name,
                spec_marker_call(
                    SessionMarker::begin(coll),
                    vec![base],
                    first_val.span,
                    None,
                    &ValueRep::Boxed,
                ),
                ValueRep::Boxed,
            ));
            saved
                .into_iter()
                .map(|(n, t, r)| spec_local(&n, first_val.span, t, r))
                .collect()
        };
        first_args.push(spec_local(
            &sess_name,
            first_val.span,
            None,
            ValueRep::Boxed,
        ));
        out.push(SpecStmt::Expr(spec_marker_call(
            SessionMarker::from_update(coll, first_upd.op),
            first_args,
            first_val.span,
            None,
            &ValueRep::Boxed,
        )));

        let mut last_name = first_name.clone();
        let mut last_ty = first_val.ty.clone();
        let mut last_rep = first_val.rep.clone();
        let mut cursor = 1usize;
        for (idx, stmt) in stmts.iter().enumerate().take(end_stmt + 1).skip(start + 1) {
            if cursor < step_stmts.len() && step_stmts[cursor] == idx {
                let SpecStmt::Let {
                    pat: SpecPat::Bind(next_name),
                    value: next_val,
                    ..
                } = stmt
                else {
                    unreachable!();
                };
                let upd = match_spec_update_call(next_val, self.defs, self.module_name)
                    .expect("approved spec let chain step");
                let mut args: Vec<SpecExpr> =
                    upd.args.iter().map(|a| self.rewrite_expr(a)).collect();
                args.push(spec_local(&sess_name, next_val.span, None, ValueRep::Boxed));
                out.push(SpecStmt::Expr(spec_marker_call(
                    SessionMarker::from_update(coll, upd.op),
                    args,
                    next_val.span,
                    None,
                    &ValueRep::Boxed,
                )));
                last_name.clone_from(next_name);
                last_ty.clone_from(&next_val.ty);
                last_rep.clone_from(&next_val.rep);
                cursor += 1;
            } else {
                out.push(self.rewrite_stmt(stmt));
            }
        }
        if result_is_step {
            Some((end_stmt + 1, Some((sess_name, coll, last_name))))
        } else {
            out.push(spec_let(
                &last_name,
                spec_marker_call(
                    SessionMarker::freeze(coll),
                    vec![spec_local(&sess_name, span, None, ValueRep::Boxed)],
                    span,
                    last_ty.as_ref(),
                    &last_rep,
                ),
                last_rep,
            ));
            Some((end_stmt + 1, None))
        }
    }

    fn try_rewrite_mut_stmt(
        &mut self,
        stmt: &SpecStmt,
        active: &BTreeMap<String, ActiveSpecMut>,
    ) -> Option<Vec<SpecStmt>> {
        if active.is_empty() {
            return None;
        }
        match stmt {
            SpecStmt::Assign(lhs, rhs) => {
                let a = active.get(lhs)?;
                let mut out = Vec::new();
                self.emit_linear_step(&a.sess_name, a.collection, rhs, lhs, true, &mut out);
                Some(out)
            }
            SpecStmt::Expr(e)
            | SpecStmt::Let {
                pat: SpecPat::Wild | SpecPat::Lit(Lit::Unit),
                value: e,
                ..
            } => {
                let (vname, a) = active
                    .iter()
                    .find(|(k, _)| check_spec_no_mention(e, k, true).is_err())?;
                Some(vec![SpecStmt::Expr(self.rewrite_mut_expr(e, vname, a))])
            }
            _ => None,
        }
    }

    fn rewrite_mut_expr(&mut self, expr: &SpecExpr, var: &str, active: &ActiveSpecMut) -> SpecExpr {
        if check_spec_no_mention(expr, var, true).is_ok() {
            return self.rewrite_expr(expr);
        }
        let kind = match &expr.kind {
            SpecExprKind::Loop { condition, body } => SpecExprKind::Loop {
                condition: Box::new(self.rewrite_expr(condition)),
                body: Box::new(self.rewrite_mut_expr(body, var, active)),
            },
            SpecExprKind::ControlLoop {
                id,
                condition,
                body,
                iterable,
            } => SpecExprKind::ControlLoop {
                id: id.clone(),
                condition: condition
                    .as_ref()
                    .map(|cond| Box::new(self.rewrite_expr(cond))),
                body: Box::new(self.rewrite_mut_expr(body, var, active)),
                iterable: *iterable,
            },
            SpecExprKind::Each {
                stop,
                pat,
                binder_types,
                source,
                body,
            } => SpecExprKind::Each {
                stop: stop.as_ref().map(|st| Box::new(self.rewrite_expr(st))),
                pat: pat.clone(),
                binder_types: binder_types.clone(),
                source: Box::new(self.rewrite_expr(source)),
                body: Box::new(self.rewrite_mut_expr(body, var, active)),
            },
            SpecExprKind::If(cond, then_br, else_br) => SpecExprKind::If(
                Box::new(self.rewrite_expr(cond)),
                Box::new(self.rewrite_mut_expr(then_br, var, active)),
                Box::new(self.rewrite_mut_expr(else_br, var, active)),
            ),
            SpecExprKind::Match(scrut, arms) => SpecExprKind::Match(
                Box::new(self.rewrite_expr(scrut)),
                arms.iter()
                    .map(|arm| SpecArm {
                        pat: arm.pat.clone(),
                        binder_reps: arm.binder_reps.clone(),
                        guard: arm.guard.as_ref().map(|guard| self.rewrite_expr(guard)),
                        body: self.rewrite_mut_expr(&arm.body, var, active),
                    })
                    .collect(),
            ),
            SpecExprKind::Block(stmts, res) => self.rewrite_mut_block(stmts, res, var, active),
            SpecExprKind::Ignore(inner) => {
                SpecExprKind::Ignore(Box::new(self.rewrite_mut_expr(inner, var, active)))
            }
            _ => return self.rewrite_expr(expr),
        };
        SpecExpr {
            kind,
            span: expr.span,
            ty: expr.ty.clone(),
            rep: expr.rep.clone(),
        }
    }

    fn rewrite_mut_block(
        &mut self,
        stmts: &[SpecStmt],
        res: &SpecExpr,
        var: &str,
        active: &ActiveSpecMut,
    ) -> SpecExprKind {
        let mut out = Vec::with_capacity(stmts.len());
        let mut alias: Option<String> = None;
        for stmt in stmts {
            if let Some(al) = alias.clone()
                && let SpecStmt::Assign(lhs, rhs) = stmt
                && lhs == var
            {
                self.emit_linear_step(
                    &active.sess_name,
                    active.collection,
                    rhs,
                    &al,
                    false,
                    &mut out,
                );
                alias = None;
                continue;
            }
            if let SpecStmt::Let {
                pat: SpecPat::Bind(al),
                value,
                ..
            } = stmt
                && check_spec_no_mention(value, var, true).is_err()
            {
                self.emit_linear_step(
                    &active.sess_name,
                    active.collection,
                    value,
                    var,
                    true,
                    &mut out,
                );
                alias = Some(al.clone());
                continue;
            }
            if let SpecStmt::Assign(lhs, rhs) = stmt
                && lhs == var
            {
                self.emit_linear_step(
                    &active.sess_name,
                    active.collection,
                    rhs,
                    var,
                    true,
                    &mut out,
                );
                continue;
            }
            if let SpecStmt::Expr(e)
            | SpecStmt::Let {
                pat: SpecPat::Wild | SpecPat::Lit(Lit::Unit),
                value: e,
                ..
            } = stmt
                && check_spec_no_mention(e, var, true).is_err()
            {
                out.push(SpecStmt::Expr(self.rewrite_mut_expr(e, var, active)));
                continue;
            }
            out.push(self.rewrite_stmt(stmt));
        }
        SpecExprKind::Block(out, Box::new(self.rewrite_mut_expr(res, var, active)))
    }
}
