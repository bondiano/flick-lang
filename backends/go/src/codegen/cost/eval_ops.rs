//! Operator, record, block, conditional, and `match` cost evaluation for [`super::GoInlineCost`].

use flick_ir::{Arm, BinOp, Constructor, Expr, ExprKind, Lit, Param, Pat, Stmt};

use super::GoInlineCost;
use super::eval::{CostWant, coerce_cost, finish};
use super::scope::TypeEnv;
use crate::codegen::arith::Native;
use crate::codegen::go_type::GoType;
use crate::codegen::opt_repr::OptCon;
use crate::codegen::record::RecordShape;
use crate::codegen::tuple::ord_con_of;

impl GoInlineCost<'_> {
    pub(super) fn eval_binary(
        &self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> (Option<GoType>, u32) {
        match op {
            BinOp::Arith(_, num) => {
                let gt = GoType::Scalar(Native::of_num(num));
                let mut spine = vec![rhs];
                let mut cur = lhs;
                while let ExprKind::Binary(BinOp::Arith(_, m), l, r) = &cur.kind
                    && *m == num
                {
                    spine.push(r.as_ref());
                    cur = l.as_ref();
                }
                let mut cost = self.eval_expr(cur, CostWant::Exact(Some(&gt)), env).1;
                while let Some(r) = spine.pop() {
                    cost += self.eval_expr(r, CostWant::Exact(Some(&gt)), env).1;
                }
                finish(Some(gt), cost, want)
            }
            BinOp::And | BinOp::Or => {
                let b = GoType::Scalar(Native::Bool);
                let mut spine = vec![rhs];
                let mut cur = lhs;
                while let ExprKind::Binary(BinOp::And | BinOp::Or, l, r) = &cur.kind {
                    spine.push(r.as_ref());
                    cur = l.as_ref();
                }
                let mut cost = self.eval_expr(cur, CostWant::Exact(Some(&b)), env).1;
                while let Some(r) = spine.pop() {
                    cost += self.eval_expr(r, CostWant::Exact(Some(&b)), env).1;
                }
                finish(Some(b), cost, want)
            }
            BinOp::ListConcat => {
                let (lt, c1) = self.eval_any(lhs, env);
                let (rt, c2) = self.eval_any(rhs, env);
                if let Some(gt @ GoType::List(_)) = lt.clone().or_else(|| rt.clone()) {
                    let extra =
                        coerce_cost(lt.as_ref(), Some(&gt)) + coerce_cost(rt.as_ref(), Some(&gt));
                    finish(Some(gt), c1 + c2 + extra, want)
                } else {
                    let extra = coerce_cost(lt.as_ref(), None) + coerce_cost(rt.as_ref(), None);
                    finish(None, c1 + c2 + extra, want)
                }
            }
            BinOp::Concat => {
                let s = GoType::Scalar(Native::String);
                let (lt, c1) = self.eval_any(lhs, env);
                let (rt, c2) = self.eval_any(rhs, env);
                if lt.as_ref() == Some(&s) && rt.as_ref() == Some(&s) {
                    finish(Some(s), c1 + c2, want)
                } else {
                    let extra = coerce_cost(lt.as_ref(), None) + coerce_cost(rt.as_ref(), None);
                    finish(None, c1 + c2 + extra, want)
                }
            }
            BinOp::Eq
            | BinOp::NotEq
            | BinOp::Same
            | BinOp::NotSame
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge => {
                if matches!(op, BinOp::Same | BinOp::NotSame)
                    && let ExprKind::Field(li, ll) = &lhs.kind
                    && let ExprKind::Field(ri, rl) = &rhs.kind
                    && ll.label == "_tag"
                    && rl.label == "_tag"
                {
                    let (lt, c1) = self.eval_any(li, env);
                    let (rt, c2) = self.eval_any(ri, env);
                    if matches!(lt, Some(GoType::Ordering | GoType::Adt(_))) && lt == rt {
                        return finish(Some(GoType::Scalar(Native::Bool)), c1 + c2, want);
                    }
                }
                let (lt, c1) = self.eval_any(lhs, env);
                let (rt, c2) = self.eval_any(rhs, env);
                let extra = if lt == rt {
                    0
                } else {
                    coerce_cost(lt.as_ref(), None) + coerce_cost(rt.as_ref(), None)
                };
                finish(Some(GoType::Scalar(Native::Bool)), c1 + c2 + extra, want)
            }
        }
    }

    pub(super) fn eval_record(
        &self,
        e: &Expr,
        fields: &[(String, Expr)],
        want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> (Option<GoType>, u32) {
        if let Some(shape) = RecordShape::of(self.lang, &self.decls, e.ty.as_deref())
            && shape.matches_literal(fields)
        {
            let cost: u32 = fields
                .iter()
                .map(|(l, v)| {
                    let ft = shape.index_of(l).and_then(|i| shape.field_go_type(i));
                    self.eval_expr(v, CostWant::Exact(ft.as_ref()), env).1
                })
                .sum();
            return finish(Some(GoType::Record(shape)), cost, want);
        }
        let cost: u32 = fields
            .iter()
            .map(|(_, v)| self.eval_expr(v, CostWant::Exact(None), env).1)
            .sum();
        finish(None, cost, want)
    }

    pub(super) fn eval_update(
        &self,
        e: &Expr,
        base: &Expr,
        fields: &[(String, Expr)],
        want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> (Option<GoType>, u32) {
        let (bt, mut cost) = self.eval_any(base, env);
        let shape = RecordShape::of(self.lang, &self.decls, e.ty.as_deref())
            .or_else(|| match bt {
                Some(GoType::Record(ref s)) => Some(s.clone()),
                _ => None,
            })
            .filter(|s| s.matches_update(fields));
        if let Some(shape) = shape {
            let target = GoType::Record(shape.clone());
            cost += coerce_cost(bt.as_ref(), Some(&target));
            for (l, v) in fields {
                let ft = shape.index_of(l).and_then(|i| shape.field_go_type(i));
                cost += self.eval_expr(v, CostWant::Exact(ft.as_ref()), env).1;
            }
            return finish(Some(target), cost, want);
        }
        cost += coerce_cost(bt.as_ref(), None);
        for (_, v) in fields {
            cost += self.eval_expr(v, CostWant::Exact(None), env).1;
        }
        finish(None, cost, want)
    }

    pub(super) fn eval_block(
        &self,
        stmts: &[Stmt],
        result: &Expr,
        want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> (Option<GoType>, u32) {
        let mark = env.mark();
        let mut cost = 0;
        for stmt in stmts {
            match stmt {
                Stmt::Let {
                    pat: Pat::Bind(name),
                    value,
                    ..
                } => {
                    let (vt, cv) = self.eval_any(value, env);
                    cost += cv;
                    env.push(name.clone(), vt);
                }
                Stmt::Let {
                    pat: Pat::Wild | Pat::Lit(Lit::Unit),
                    value,
                    ..
                }
                | Stmt::Expr(value) => {
                    cost += self.eval_any(value, env).1;
                }
                Stmt::Let { pat, value, .. } => {
                    let (vt, cv) = self.eval_any(value, env);
                    cost += cv;
                    env.push_pat(pat, vt.as_ref());
                }
                Stmt::Var { name, ty, value } => {
                    if let Some(gt) = self.go_type_of(ty.as_deref().or(value.ty.as_deref())) {
                        cost += self.eval_expr(value, CostWant::Exact(Some(&gt)), env).1;
                        env.push(name.clone(), Some(gt));
                    } else {
                        let (vt, cv) = self.eval_any(value, env);
                        cost += cv;
                        env.push(name.clone(), vt);
                    }
                }
                Stmt::Assign(name, value) => {
                    let slot = env.lookup(name);
                    cost += self.eval_expr(value, CostWant::Exact(slot.as_ref()), env).1;
                }
                Stmt::Fun { name, value, .. } => {
                    env.push(name.clone(), None);
                    cost += self.eval_expr(value, CostWant::Exact(None), env).1;
                }
            }
        }
        let (rt, cr) = self.eval_expr(result, want, env);
        env.restore(mark);
        (rt, cost + cr)
    }

    pub(super) fn eval_if(
        &self,
        e: &Expr,
        cond: &Expr,
        then_br: &Expr,
        else_br: &Expr,
        want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> (Option<GoType>, u32) {
        let b = GoType::Scalar(Native::Bool);
        let (_, cc) = self.eval_expr(cond, CostWant::Exact(Some(&b)), env);
        if let CostWant::Exact(exp) = want {
            let (_, c1) = self.eval_expr(then_br, CostWant::Exact(exp), env);
            let (_, c2) = self.eval_expr(else_br, CostWant::Exact(exp), env);
            return (exp.cloned(), cc + c1.max(c2));
        }
        let (t1, c1) = self.eval_any(then_br, env);
        let (t2, c2) = self.eval_any(else_br, env);
        let agreed = if t1.is_some() && t1 == t2 {
            t1.clone()
        } else if let Some(gt) = self.go_type_of(e.ty.as_deref())
            && matches!(
                gt,
                GoType::Ordering
                    | GoType::Opt(_)
                    | GoType::Record(_)
                    | GoType::Adt(_)
                    | GoType::Tuple(_)
            )
            && (t1.as_ref() == Some(&gt) || t2.as_ref() == Some(&gt))
        {
            Some(gt)
        } else {
            None
        };
        let b1 = c1 + coerce_cost(t1.as_ref(), agreed.as_ref());
        let b2 = c2 + coerce_cost(t2.as_ref(), agreed.as_ref());
        (agreed, cc + b1.max(b2))
    }

    pub(super) fn eval_match(
        &self,
        e: &Expr,
        scrut: &Expr,
        arms: &[Arm],
        want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> (Option<GoType>, u32) {
        let (st, mut cs) = self.eval_any(scrut, env);
        if st.is_none() && arms.iter().any(|a| pat_tests_con(&a.pat)) {
            cs += 1;
        }
        let bool_ty = GoType::Scalar(Native::Bool);
        if let CostWant::Exact(exp) = want {
            let mut max_arm = 0;
            for arm in arms {
                let mark = env.mark();
                env.push_pat(&arm.pat, st.as_ref());
                let cg = arm.guard.as_ref().map_or(0, |g| {
                    self.eval_expr(g, CostWant::Exact(Some(&bool_ty)), env).1
                });
                let cb = self.eval_expr(&arm.body, CostWant::Exact(exp), env).1;
                env.restore(mark);
                max_arm = max_arm.max(cg + cb);
            }
            return (exp.cloned(), cs + max_arm);
        }
        let mut arm_outs = Vec::with_capacity(arms.len());
        for arm in arms {
            let mark = env.mark();
            env.push_pat(&arm.pat, st.as_ref());
            let cg = arm.guard.as_ref().map_or(0, |g| {
                self.eval_expr(g, CostWant::Exact(Some(&bool_ty)), env).1
            });
            let (bt, cb) = self.eval_any(&arm.body, env);
            env.restore(mark);
            arm_outs.push((bt, cg + cb));
        }
        let agreed = arm_outs
            .first()
            .and_then(|(first, _)| {
                first
                    .as_ref()
                    .filter(|gt| arm_outs.iter().all(|(t, _)| t.as_ref() == Some(*gt)))
                    .cloned()
            })
            .or_else(|| {
                let gt = self.go_type_of(e.ty.as_deref())?;
                (matches!(
                    gt,
                    GoType::Ordering
                        | GoType::Opt(_)
                        | GoType::Record(_)
                        | GoType::Adt(_)
                        | GoType::Tuple(_)
                ) && arm_outs.iter().any(|(t, _)| t.as_ref() == Some(&gt)))
                .then_some(gt)
            });
        let max_arm = arm_outs
            .iter()
            .map(|(t, c)| c + coerce_cost(t.as_ref(), agreed.as_ref()))
            .max()
            .unwrap_or(0);
        (agreed, cs + max_arm)
    }

    pub(super) fn eval_con_atom(
        &self,
        e: &Expr,
        c: &Constructor,
        want: CostWant<'_>,
    ) -> (Option<GoType>, u32) {
        if ord_con_of(self.lang, c).is_some() {
            return if matches!(want, CostWant::Exact(None)) {
                (None, 0)
            } else {
                finish(Some(GoType::Ordering), 0, want)
            };
        }
        if self.opt_con(c) == Some(OptCon::None) {
            return if matches!(want, CostWant::Exact(None)) {
                (None, 0)
            } else {
                finish(self.opt_repr_of(e.ty.as_deref()).map(GoType::Opt), 0, want)
            };
        }
        if c.arity == 0 {
            return if matches!(want, CostWant::Exact(None)) {
                (None, 0)
            } else {
                let gt = self
                    .adt_shape_of(c, e.ty.as_deref())
                    .map(|(s, _)| GoType::Adt(s));
                finish(gt, 0, want)
            };
        }
        let w = if matches!(want, CostWant::Exact(None)) {
            self.wrapper_cost(e)
        } else {
            0
        };
        finish(None, w, want)
    }

    pub(super) fn eval_field(
        &self,
        rec: &Expr,
        label: &str,
        want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> (Option<GoType>, u32) {
        let (rt, cr) = self.eval_any(rec, env);
        let actual = match rt {
            Some(GoType::Record(s)) => s.index_of(label).and_then(|i| s.field_go_type(i)),
            Some(GoType::Adt(_) | GoType::Ordering) if label == "_tag" => {
                Some(GoType::Scalar(Native::String))
            }
            _ => None,
        };
        finish(actual, cr, want)
    }

    pub(super) fn eval_lambda(
        &self,
        params: &[Param],
        body: &Expr,
        want: CostWant<'_>,
        env: &mut TypeEnv<'_, '_>,
    ) -> (Option<GoType>, u32) {
        let mark = env.mark();
        for p in params {
            let mut binders = Vec::new();
            p.pat.binders(&mut binders);
            for b in binders {
                env.push(b, None);
            }
        }
        let (_, cb) = self.eval_expr(body, CostWant::Exact(None), env);
        env.restore(mark);
        finish(None, cb, want)
    }
}

fn pat_tests_con(pat: &Pat) -> bool {
    match pat {
        Pat::Con(..) => true,
        Pat::Tuple(items) => items.iter().any(pat_tests_con),
        Pat::List(items, rest) => {
            items.iter().any(pat_tests_con) || rest.as_deref().is_some_and(pat_tests_con)
        }
        Pat::Record(fields) => fields.iter().any(|(_, p)| pat_tests_con(p)),
        Pat::Or(alts) => alts.iter().any(pat_tests_con),
        Pat::As(inner, _) => pat_tests_con(inner),
        Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => false,
    }
}
