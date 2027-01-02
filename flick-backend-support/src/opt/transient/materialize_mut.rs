//! Expression tree recursion and `let mut` session body rewriting for
//! transient-session materialization (`#2563`).

use crate::ir::{Arm, Expr, ExprKind, Handled, Handler, Lit, OpArm, Pat, Stmt};

use super::expr_key;
use super::materialize::{ActiveMut, Rewriter};
use super::safety_escape::check_no_mention;

impl Rewriter<'_> {
    pub(super) fn rewrite_expr(&mut self, e: &Expr) -> Expr {
        if let Some(fplan) = self.plan.folds.get(&expr_key(e)).cloned() {
            return self.emit_fold_session(e, &fplan);
        }
        if let Some(&coll) = self.plan.nested_pipelines.get(&expr_key(e)) {
            return self.emit_nested_pipeline(e, coll);
        }
        if let ExprKind::Block(stmts, res) = &e.kind {
            return self.rewrite_block(e, stmts, res);
        }
        self.rewrite_expr_children(e)
    }

    #[expect(clippy::too_many_lines, reason = "exhaustive ExprKind child rewriter")]
    fn rewrite_expr_children(&mut self, e: &Expr) -> Expr {
        match &e.kind {
            ExprKind::App {
                func,
                arg,
                stage,
                arg_first,
            } => Expr::with_ty(
                ExprKind::App {
                    func: Box::new(self.rewrite_expr(func)),
                    arg: Box::new(self.rewrite_expr(arg)),
                    stage: *stage,
                    arg_first: *arg_first,
                },
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Lambda { params, body } => Expr::with_ty(
                ExprKind::Lambda {
                    params: params.clone(),
                    body: Box::new(self.rewrite_expr(body)),
                },
                e.span,
                e.ty.clone(),
            ),
            ExprKind::If(c, t, f) => Expr::with_ty(
                ExprKind::If(
                    Box::new(self.rewrite_expr(c)),
                    Box::new(self.rewrite_expr(t)),
                    Box::new(self.rewrite_expr(f)),
                ),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Match(s, arms) => Expr::with_ty(
                ExprKind::Match(
                    Box::new(self.rewrite_expr(s)),
                    arms.iter().map(|a| self.rewrite_arm(a)).collect(),
                ),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Loop { condition, body } => Expr::with_ty(
                ExprKind::Loop {
                    condition: Box::new(self.rewrite_expr(condition)),
                    body: Box::new(self.rewrite_expr(body)),
                },
                e.span,
                e.ty.clone(),
            ),
            ExprKind::ControlLoop {
                id,
                condition,
                body,
                iterable,
            } => Expr::with_ty(
                ExprKind::ControlLoop {
                    id: id.clone(),
                    condition: condition.as_ref().map(|c| Box::new(self.rewrite_expr(c))),
                    body: Box::new(self.rewrite_expr(body)),
                    iterable: *iterable,
                },
                e.span,
                e.ty.clone(),
            ),
            ExprKind::LoopExit { id, value } => Expr::with_ty(
                ExprKind::LoopExit {
                    id: id.clone(),
                    value: value.as_ref().map(|v| Box::new(self.rewrite_expr(v))),
                },
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Each {
                stop,
                pat,
                binder_types,
                source,
                body,
            } => Expr::with_ty(
                ExprKind::Each {
                    stop: stop.as_ref().map(|s| Box::new(self.rewrite_expr(s))),
                    pat: pat.clone(),
                    binder_types: binder_types.clone(),
                    source: Box::new(self.rewrite_expr(source)),
                    body: Box::new(self.rewrite_expr(body)),
                },
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Generate {
                body,
                strict,
                sync,
                limit,
            } => Expr::with_ty(
                ExprKind::Generate {
                    body: Box::new(self.rewrite_expr(body)),
                    strict: *strict,
                    sync: *sync,
                    limit: limit.as_ref().map(|l| Box::new(self.rewrite_expr(l))),
                },
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Handle(h) => Expr::with_ty(
                ExprKind::Handle(Box::new(self.rewrite_handler(h))),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Tuple(xs) => Expr::with_ty(
                ExprKind::Tuple(xs.iter().map(|x| self.rewrite_expr(x)).collect()),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::List(xs) => Expr::with_ty(
                ExprKind::List(xs.iter().map(|x| self.rewrite_expr(x)).collect()),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Record(fs) => Expr::with_ty(
                ExprKind::Record(
                    fs.iter()
                        .map(|(k, v)| (k.clone(), self.rewrite_expr(v)))
                        .collect(),
                ),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Update(r, fs) => Expr::with_ty(
                ExprKind::Update(
                    Box::new(self.rewrite_expr(r)),
                    fs.iter()
                        .map(|(k, v)| (k.clone(), self.rewrite_expr(v)))
                        .collect(),
                ),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::RecordOverlay(a, b) => Expr::with_ty(
                ExprKind::RecordOverlay(
                    Box::new(self.rewrite_expr(a)),
                    Box::new(self.rewrite_expr(b)),
                ),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Binary(op, a, b) => Expr::with_ty(
                ExprKind::Binary(
                    *op,
                    Box::new(self.rewrite_expr(a)),
                    Box::new(self.rewrite_expr(b)),
                ),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Field(r, f) => Expr::with_ty(
                ExprKind::Field(Box::new(self.rewrite_expr(r)), f.clone()),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Not(x) => Expr::with_ty(
                ExprKind::Not(Box::new(self.rewrite_expr(x))),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Unwrap(x) => Expr::with_ty(
                ExprKind::Unwrap(Box::new(self.rewrite_expr(x))),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Neg(n, x) => Expr::with_ty(
                ExprKind::Neg(*n, Box::new(self.rewrite_expr(x))),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Ignore(x) => Expr::with_ty(
                ExprKind::Ignore(Box::new(self.rewrite_expr(x))),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Yield(x) => Expr::with_ty(
                ExprKind::Yield(Box::new(self.rewrite_expr(x))),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Await(x) => Expr::with_ty(
                ExprKind::Await(Box::new(self.rewrite_expr(x))),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Task(x) => Expr::with_ty(
                ExprKind::Task(Box::new(self.rewrite_expr(x))),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Within(s, x) => Expr::with_ty(
                ExprKind::Within(s.clone(), Box::new(self.rewrite_expr(x))),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::WithOwnerEvidence(o, x) => Expr::with_ty(
                ExprKind::WithOwnerEvidence(
                    Box::new(self.rewrite_expr(o)),
                    Box::new(self.rewrite_expr(x)),
                ),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Lift(x, l) => Expr::with_ty(
                ExprKind::Lift(Box::new(self.rewrite_expr(x)), l.clone()),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Dicts(x, ds) => Expr::with_ty(
                ExprKind::Dicts(Box::new(self.rewrite_expr(x)), ds.clone()),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Abstract(ds, x) => Expr::with_ty(
                ExprKind::Abstract(ds.clone(), Box::new(self.rewrite_expr(x))),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Dictionary(ms) => Expr::with_ty(
                ExprKind::Dictionary(
                    ms.iter()
                        .map(|(k, v)| (k.clone(), self.rewrite_expr(v)))
                        .collect(),
                ),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Storage(s) => {
                let mut cloned = (**s).clone();
                cloned.operands = cloned
                    .operands
                    .iter()
                    .map(|x| self.rewrite_expr(x))
                    .collect();
                Expr::with_ty(ExprKind::Storage(Box::new(cloned)), e.span, e.ty.clone())
            }
            _ => e.clone(),
        }
    }

    fn rewrite_arm(&mut self, arm: &Arm) -> Arm {
        Arm {
            pat: arm.pat.clone(),
            guard: arm.guard.as_ref().map(|g| self.rewrite_expr(g)),
            body: self.rewrite_expr(&arm.body),
            binder_types: arm.binder_types.clone(),
        }
    }

    fn rewrite_handler(&mut self, h: &Handler) -> Handler {
        Handler {
            effects: h
                .effects
                .iter()
                .map(|eff| Handled {
                    effect: eff.effect.clone(),
                    record: eff.record,
                    operations: eff
                        .operations
                        .iter()
                        .map(|op| OpArm {
                            name: op.name.clone(),
                            class: op.class,
                            dicts: op.dicts,
                            arity: op.arity,
                            covers: op.covers,
                            function: self.rewrite_expr(&op.function),
                        })
                        .collect(),
                })
                .collect(),
            body: self.rewrite_expr(&h.body),
            ret: h.ret.as_ref().map(|r| self.rewrite_expr(r)),
            errors: h.errors.iter().map(|a| self.rewrite_arm(a)).collect(),
        }
    }

    pub(super) fn try_rewrite_active_mut_stmt(&mut self, stmt: &Stmt) -> Option<Vec<Stmt>> {
        if self.active_muts.is_empty() {
            return None;
        }
        match stmt {
            Stmt::Assign(lhs, rhs) => {
                let active = self.active_muts.get(lhs)?.clone();
                let mut stmts = Vec::new();
                self.emit_linear_step(
                    &active.sess_name,
                    active.collection,
                    rhs,
                    lhs,
                    true,
                    &mut stmts,
                );
                Some(stmts)
            }
            Stmt::Expr(e)
            | Stmt::Let {
                pat: Pat::Wild | Pat::Lit(Lit::Unit),
                value: e,
                ..
            } => {
                let (var_name, active) = self
                    .active_muts
                    .iter()
                    .find(|(k, _)| check_no_mention(e, k, true).is_err())
                    .map(|(k, a)| (k.clone(), a.clone()))?;
                let next_e = self.rewrite_mut_expr(e, &var_name, &active);
                Some(vec![Stmt::Expr(next_e)])
            }
            _ => None,
        }
    }

    fn rewrite_mut_expr(&mut self, e: &Expr, var: &str, active: &ActiveMut) -> Expr {
        if check_no_mention(e, var, true).is_ok() {
            return self.rewrite_expr(e);
        }
        match &e.kind {
            ExprKind::Loop { condition, body } => Expr::with_ty(
                ExprKind::Loop {
                    condition: Box::new(self.rewrite_expr(condition)),
                    body: Box::new(self.rewrite_mut_expr(body, var, active)),
                },
                e.span,
                e.ty.clone(),
            ),
            ExprKind::ControlLoop {
                id,
                condition,
                body,
                iterable,
            } => Expr::with_ty(
                ExprKind::ControlLoop {
                    id: id.clone(),
                    condition: condition.as_ref().map(|c| Box::new(self.rewrite_expr(c))),
                    body: Box::new(self.rewrite_mut_expr(body, var, active)),
                    iterable: *iterable,
                },
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Each {
                stop,
                pat,
                binder_types,
                source,
                body,
            } => Expr::with_ty(
                ExprKind::Each {
                    stop: stop.as_ref().map(|s| Box::new(self.rewrite_expr(s))),
                    pat: pat.clone(),
                    binder_types: binder_types.clone(),
                    source: Box::new(self.rewrite_expr(source)),
                    body: Box::new(self.rewrite_mut_expr(body, var, active)),
                },
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Generate {
                body,
                strict: true,
                sync,
                limit,
            } => Expr::with_ty(
                ExprKind::Generate {
                    body: Box::new(self.rewrite_mut_expr(body, var, active)),
                    strict: true,
                    sync: *sync,
                    limit: limit.as_ref().map(|l| Box::new(self.rewrite_expr(l))),
                },
                e.span,
                e.ty.clone(),
            ),
            ExprKind::If(c, t, f) => Expr::with_ty(
                ExprKind::If(
                    Box::new(self.rewrite_expr(c)),
                    Box::new(self.rewrite_mut_expr(t, var, active)),
                    Box::new(self.rewrite_mut_expr(f, var, active)),
                ),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Match(s, arms) => Expr::with_ty(
                ExprKind::Match(
                    Box::new(self.rewrite_expr(s)),
                    arms.iter()
                        .map(|a| Arm {
                            pat: a.pat.clone(),
                            guard: a.guard.as_ref().map(|g| self.rewrite_expr(g)),
                            body: self.rewrite_mut_expr(&a.body, var, active),
                            binder_types: a.binder_types.clone(),
                        })
                        .collect(),
                ),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Ignore(inner) => Expr::with_ty(
                ExprKind::Ignore(Box::new(self.rewrite_mut_expr(inner, var, active))),
                e.span,
                e.ty.clone(),
            ),
            ExprKind::Block(stmts, res) => self.rewrite_mut_block(e, stmts, res, var, active),
            _ => self.rewrite_expr(e),
        }
    }

    fn rewrite_mut_block(
        &mut self,
        e: &Expr,
        stmts: &[Stmt],
        res: &Expr,
        var: &str,
        active: &ActiveMut,
    ) -> Expr {
        let mut out = Vec::with_capacity(stmts.len());
        let mut alias: Option<String> = None;
        for stmt in stmts {
            if let Some(a) = alias.clone() {
                match stmt {
                    Stmt::Assign(lhs, rhs) if lhs == var => {
                        self.emit_linear_step(
                            &active.sess_name,
                            active.collection,
                            rhs,
                            &a,
                            false,
                            &mut out,
                        );
                        alias = None;
                        continue;
                    }
                    Stmt::Let {
                        pat: Pat::Bind(next_a),
                        value,
                        ..
                    } if check_no_mention(value, &a, false).is_err() => {
                        self.emit_linear_step(
                            &active.sess_name,
                            active.collection,
                            value,
                            &a,
                            false,
                            &mut out,
                        );
                        alias = Some(next_a.clone());
                        continue;
                    }
                    _ => {
                        out.push(self.rewrite_stmt(stmt));
                        continue;
                    }
                }
            }
            if let Stmt::Let {
                pat: Pat::Bind(a),
                value,
                ..
            } = stmt
                && check_no_mention(value, var, true).is_err()
            {
                self.emit_linear_step(
                    &active.sess_name,
                    active.collection,
                    value,
                    var,
                    true,
                    &mut out,
                );
                alias = Some(a.clone());
                continue;
            }
            if let Stmt::Assign(lhs, rhs) = stmt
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
            if let Stmt::Expr(inner) = stmt
                && check_no_mention(inner, var, true).is_err()
            {
                out.push(Stmt::Expr(self.rewrite_mut_expr(inner, var, active)));
                continue;
            }
            out.push(self.rewrite_stmt(stmt));
        }
        let next_res = self.rewrite_mut_expr(res, var, active);
        Expr::with_ty(
            ExprKind::Block(out, Box::new(next_res)),
            e.span,
            e.ty.clone(),
        )
    }
}
