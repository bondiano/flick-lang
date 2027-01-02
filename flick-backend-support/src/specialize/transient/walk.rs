//! Collection-kind inference and generic child recursion over
//! [`super::super::SpecExpr`].

use flick_ir::Lit;

use crate::opt::transient::CollectionKind;

use super::super::{
    SpecArm, SpecExpr, SpecExprKind, SpecHandled, SpecHandler, SpecOpArm, SpecPat, SpecStmt,
};
use super::SpecRewriter;
use super::escape::check_spec_no_mention;
use super::ops::match_spec_update_call;

impl SpecRewriter<'_> {
    pub(super) fn infer_collection(
        &self,
        e: &SpecExpr,
        name: &str,
        is_var: bool,
    ) -> Option<CollectionKind> {
        if let Some(u) = match_spec_update_call(e, self.defs, self.module_name)
            && check_spec_no_mention(u.target, name, is_var).is_err()
        {
            return Some(u.collection);
        }
        match &e.kind {
            SpecExprKind::If(_, t, f) => self
                .infer_collection(t, name, is_var)
                .or_else(|| self.infer_collection(f, name, is_var)),
            SpecExprKind::Match(_, arms) => arms
                .iter()
                .find_map(|a| self.infer_collection(&a.body, name, is_var)),
            SpecExprKind::Block(stmts, res) => {
                let mut cur = name;
                let mut cur_var = is_var;
                for s in stmts {
                    if let SpecStmt::Let {
                        pat: SpecPat::Bind(a),
                        value,
                        ..
                    } = s
                    {
                        if let Some(c) = self.infer_collection(value, cur, cur_var) {
                            return Some(c);
                        }
                        if matches!(&value.kind, SpecExprKind::Local(n) if !cur_var && n == cur)
                            || matches!(&value.kind, SpecExprKind::Var(n) if cur_var && n == cur)
                        {
                            cur = a.as_str();
                            cur_var = false;
                        }
                    }
                }
                self.infer_collection(res, cur, cur_var)
            }
            _ => None,
        }
    }

    pub(super) fn infer_mut_stmt_collection(
        &self,
        stmt: &SpecStmt,
        var: &str,
    ) -> Option<CollectionKind> {
        match stmt {
            SpecStmt::Assign(lhs, rhs) if lhs == var => self.infer_collection(rhs, var, true),
            SpecStmt::Expr(e)
            | SpecStmt::Let {
                pat: SpecPat::Wild | SpecPat::Lit(Lit::Unit),
                value: e,
                ..
            } => self.infer_mut_expr_collection(e, var),
            _ => None,
        }
    }

    fn infer_mut_expr_collection(&self, e: &SpecExpr, var: &str) -> Option<CollectionKind> {
        match &e.kind {
            SpecExprKind::Loop { body, .. }
            | SpecExprKind::ControlLoop { body, .. }
            | SpecExprKind::Each { body, .. }
            | SpecExprKind::Ignore(body) => self.infer_mut_expr_collection(body, var),
            SpecExprKind::If(_, t, f) => self
                .infer_mut_expr_collection(t, var)
                .or_else(|| self.infer_mut_expr_collection(f, var)),
            SpecExprKind::Match(_, arms) => arms
                .iter()
                .find_map(|a| self.infer_mut_expr_collection(&a.body, var)),
            SpecExprKind::Block(stmts, res) => {
                let mut alias: Option<&str> = None;
                for s in stmts {
                    if let Some(a) = alias
                        && let SpecStmt::Assign(lhs, rhs) = s
                        && lhs == var
                    {
                        return self.infer_collection(rhs, a, false);
                    }
                    if let SpecStmt::Let {
                        pat: SpecPat::Bind(a),
                        value,
                        ..
                    } = s
                    {
                        if let Some(c) = self.infer_collection(value, var, true) {
                            return Some(c);
                        }
                        if matches!(&value.kind, SpecExprKind::Var(n) if n == var) {
                            alias = Some(a.as_str());
                            continue;
                        }
                    }
                    if let Some(c) = self.infer_mut_stmt_collection(s, var) {
                        return Some(c);
                    }
                }
                self.infer_mut_expr_collection(res, var)
            }
            _ => None,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive SpecExprKind child rewriter"
    )]
    pub(super) fn rewrite_children(&mut self, e: &SpecExpr) -> SpecExpr {
        let kind = match &e.kind {
            SpecExprKind::Box { expr, from_ty } => SpecExprKind::Box {
                expr: Box::new(self.rewrite_expr(expr)),
                from_ty: from_ty.clone(),
            },
            SpecExprKind::Unbox { expr, to_ty } => SpecExprKind::Unbox {
                expr: Box::new(self.rewrite_expr(expr)),
                to_ty: to_ty.clone(),
            },
            SpecExprKind::App {
                func,
                arg,
                stage,
                arg_first,
            } => SpecExprKind::App {
                func: Box::new(self.rewrite_expr(func)),
                arg: Box::new(self.rewrite_expr(arg)),
                stage: *stage,
                arg_first: *arg_first,
            },
            SpecExprKind::Lambda { params, body } => SpecExprKind::Lambda {
                params: params.clone(),
                body: Box::new(self.rewrite_expr(body)),
            },
            SpecExprKind::If(c, t, f) => SpecExprKind::If(
                Box::new(self.rewrite_expr(c)),
                Box::new(self.rewrite_expr(t)),
                Box::new(self.rewrite_expr(f)),
            ),
            SpecExprKind::Match(s, arms) => SpecExprKind::Match(
                Box::new(self.rewrite_expr(s)),
                arms.iter()
                    .map(|a| SpecArm {
                        pat: a.pat.clone(),
                        binder_reps: a.binder_reps.clone(),
                        guard: a.guard.as_ref().map(|g| self.rewrite_expr(g)),
                        body: self.rewrite_expr(&a.body),
                    })
                    .collect(),
            ),
            SpecExprKind::Loop { condition, body } => SpecExprKind::Loop {
                condition: Box::new(self.rewrite_expr(condition)),
                body: Box::new(self.rewrite_expr(body)),
            },
            SpecExprKind::ControlLoop {
                id,
                condition,
                body,
                iterable,
            } => SpecExprKind::ControlLoop {
                id: id.clone(),
                condition: condition.as_ref().map(|c| Box::new(self.rewrite_expr(c))),
                body: Box::new(self.rewrite_expr(body)),
                iterable: *iterable,
            },
            SpecExprKind::LoopExit { id, value } => SpecExprKind::LoopExit {
                id: id.clone(),
                value: value.as_ref().map(|v| Box::new(self.rewrite_expr(v))),
            },
            SpecExprKind::Each {
                stop,
                pat,
                binder_types,
                source,
                body,
            } => SpecExprKind::Each {
                stop: stop.as_ref().map(|s| Box::new(self.rewrite_expr(s))),
                pat: pat.clone(),
                binder_types: binder_types.clone(),
                source: Box::new(self.rewrite_expr(source)),
                body: Box::new(self.rewrite_expr(body)),
            },
            SpecExprKind::Generate {
                body,
                strict,
                sync,
                limit,
            } => SpecExprKind::Generate {
                body: Box::new(self.rewrite_expr(body)),
                strict: *strict,
                sync: *sync,
                limit: limit.as_ref().map(|l| Box::new(self.rewrite_expr(l))),
            },
            SpecExprKind::Tuple(xs) => {
                SpecExprKind::Tuple(xs.iter().map(|x| self.rewrite_expr(x)).collect())
            }
            SpecExprKind::List(xs) => {
                SpecExprKind::List(xs.iter().map(|x| self.rewrite_expr(x)).collect())
            }
            SpecExprKind::Record { fields, boxed } => SpecExprKind::Record {
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), self.rewrite_expr(v)))
                    .collect(),
                boxed: *boxed,
            },
            SpecExprKind::Binary(op, a, b) => SpecExprKind::Binary(
                *op,
                Box::new(self.rewrite_expr(a)),
                Box::new(self.rewrite_expr(b)),
            ),
            SpecExprKind::Handle(h) => SpecExprKind::Handle(Box::new(SpecHandler {
                effects: h
                    .effects
                    .iter()
                    .map(|eff| SpecHandled {
                        effect: eff.effect.clone(),
                        record: eff.record,
                        operations: eff
                            .operations
                            .iter()
                            .map(|op| SpecOpArm {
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
                errors: h
                    .errors
                    .iter()
                    .map(|a| SpecArm {
                        pat: a.pat.clone(),
                        binder_reps: a.binder_reps.clone(),
                        guard: a.guard.as_ref().map(|g| self.rewrite_expr(g)),
                        body: self.rewrite_expr(&a.body),
                    })
                    .collect(),
            })),
            _ => return e.clone(),
        };
        SpecExpr {
            kind,
            span: e.span,
            ty: e.ty.clone(),
            rep: e.rep.clone(),
        }
    }
}
