//! Translates `?` on `Option` (`ExprKind::Unwrap`) inside a function body into
//! explicit `Option` matching that short-circuits to `None` while preserving
//! left-to-right call-by-value evaluation order.

use std::rc::Rc;

use flick_core::ir::{self, BinOp, ExprKind, Stmt};
use flick_core::types::lang::Lang;
use flick_ir::StorageOp;

use super::{
    Tr,
    expr::{binary, cond, is_lang, layer_run, pat, stuck, under_block},
    loops::{none, option, some},
    mutation::modified,
};
use crate::syntax::{Arm, Name, Pat, Prim, Term};

/// Whether `e` contains an `Option` unwrap targeting the enclosing function.
pub(super) fn contains_unwrap(e: &ir::Expr) -> bool {
    match &e.kind {
        ExprKind::Unwrap(_) => true,
        ExprKind::Lambda { .. }
        | ExprKind::Abstract(..)
        | ExprKind::Task(_)
        | ExprKind::Generate { .. } => false,
        ExprKind::Handle(h) => h
            .errors
            .iter()
            .any(|a| contains_unwrap(&a.body) || a.guard.as_ref().is_some_and(contains_unwrap)),
        ExprKind::App { func, .. } if layer_run(func).is_some() => {
            layer_run(func).is_some_and(contains_unwrap)
        }
        ExprKind::App { func, .. } if is_lang(func, Lang::ScopeRun) => false,
        _ => {
            let mut found = false;
            e.each_child(&mut |child| found |= contains_unwrap(child));
            found
        }
    }
}

fn is_pure_callee(e: &ir::Expr) -> bool {
    match &e.kind {
        ExprKind::Con(_) | ExprKind::Global { .. } | ExprKind::Local(_) => true,
        ExprKind::Dicts(inner, _) | ExprKind::Lift(inner, _) => is_pure_callee(inner),
        _ => false,
    }
}

impl Tr<'_> {
    /// Translates the body of a function containing `?` on `Option`.
    pub(super) fn unwrap_body(&mut self, e: &ir::Expr) -> Term {
        self.unwrap_return(e, false)
    }

    fn unwrap_match(&mut self, opt: Term, k: &dyn Fn(&mut Self, Term) -> Term) -> Term {
        let x = self.fresh("unwrap");
        let rest = k(self, Term::Var(x.clone()));
        Term::Match(
            Rc::new(opt),
            Rc::from([
                Arm {
                    pat: none(),
                    guard: None,
                    body: option(None),
                },
                Arm {
                    pat: some(Pat::Var(x)),
                    guard: None,
                    body: rest,
                },
            ]),
        )
    }

    /// Evaluates `e` in return position of an `Option`-returning block.
    /// When `wrap_some` is true, normal completion wraps the result in `Some`.
    fn unwrap_return(&mut self, e: &ir::Expr, wrap_some: bool) -> Term {
        let finish = |v: Term| if wrap_some { option(Some(v)) } else { v };
        if !contains_unwrap(e) {
            return finish(self.expr(e));
        }
        match &e.kind {
            ExprKind::Block(stmts, tail) => self.unwrap_block(stmts, tail, wrap_some),
            ExprKind::If(c, a, b) if modified(e).is_empty() => self.unwrap_with(c, &|tr, cv| {
                cond(
                    cv,
                    tr.unwrap_return(a, wrap_some),
                    tr.unwrap_return(b, wrap_some),
                )
            }),
            ExprKind::Match(s, arms) if modified(e).is_empty() => {
                if arms
                    .iter()
                    .any(|a| a.guard.as_ref().is_some_and(contains_unwrap))
                {
                    self.unwrap_with(s, &|tr, sv| {
                        let name = tr.fresh("scrutinee");
                        let body = tr.unwrap_guarded_arms(&name, arms, wrap_some);
                        Term::Let(name, None, Rc::new(sv), Rc::new(body))
                    })
                } else {
                    self.unwrap_with(s, &|tr, sv| {
                        let arms = arms
                            .iter()
                            .map(|a| Arm {
                                pat: pat(&a.pat),
                                guard: a.guard.as_ref().map(|g| tr.expr(g)),
                                body: tr.unwrap_return(&a.body, wrap_some),
                            })
                            .collect();
                        Term::Match(Rc::new(sv), arms)
                    })
                }
            }
            ExprKind::Handle(h)
                if h.is_try()
                    && !contains_unwrap(&h.body)
                    && modified(&h.body).is_empty()
                    && !h
                        .errors
                        .iter()
                        .any(|a| a.guard.as_ref().is_some_and(contains_unwrap)) =>
            {
                let body = finish(self.expr(&h.body));
                let arms = h
                    .errors
                    .iter()
                    .map(|a| Arm {
                        pat: pat(&a.pat),
                        guard: a.guard.as_ref().map(|g| self.expr(g)),
                        body: self.unwrap_return(&a.body, wrap_some),
                    })
                    .collect();
                Term::Try(Rc::new(body), arms)
            }
            ExprKind::Storage(storage)
                if let StorageOp::Region { region } = &storage.op
                    && let [body] = storage.operands.as_slice()
                    && modified(body).is_empty() =>
            {
                under_block(
                    region,
                    self.with_pure_local(|tr| tr.unwrap_return(body, wrap_some)),
                )
            }
            ExprKind::Storage(storage)
                if matches!(storage.op, StorageOp::AtOnce)
                    && let [body] = storage.operands.as_slice() =>
            {
                self.unwrap_return(body, wrap_some)
            }
            ExprKind::Lift(inner, _) => self.unwrap_return(inner, wrap_some),
            ExprKind::Within(owner, inner) => Term::ActivateOwner(
                Rc::new(Term::Var(owner.as_str().into())),
                Rc::new(self.unwrap_return(inner, wrap_some)),
            ),
            ExprKind::WithOwnerEvidence(owner, inner) if !contains_unwrap(owner) => {
                Term::WithOwnerEvidence(
                    Rc::new(self.expr(owner)),
                    Rc::new(self.unwrap_return(inner, wrap_some)),
                )
            }
            _ => self.unwrap_with(e, &|_, v| finish(v)),
        }
    }

    fn unwrap_guarded_arms(&mut self, scrutinee: &Name, arms: &[ir::Arm], wrap_some: bool) -> Term {
        let Some((arm, rest)) = arms.split_first() else {
            return Term::Die("unmatched match arm".into());
        };
        let fallback = self.unwrap_guarded_arms(scrutinee, rest, wrap_some);
        let matched = if let Some(guard) = &arm.guard {
            self.unwrap_with(guard, &|tr, ok| {
                cond(ok, tr.unwrap_return(&arm.body, wrap_some), fallback.clone())
            })
        } else {
            self.unwrap_return(&arm.body, wrap_some)
        };
        Term::Match(
            Rc::new(Term::Var(scrutinee.clone())),
            Rc::from([
                Arm {
                    pat: pat(&arm.pat),
                    guard: None,
                    body: matched,
                },
                Arm {
                    pat: Pat::Wild,
                    guard: None,
                    body: fallback,
                },
            ]),
        )
    }

    fn unwrap_block(&mut self, stmts: &[Stmt], tail: &ir::Expr, wrap_some: bool) -> Term {
        self.unwrap_stmts(stmts, &|tr| tr.unwrap_return(tail, wrap_some))
    }

    fn unwrap_stmts(&mut self, stmts: &[Stmt], tail: &dyn Fn(&mut Self) -> Term) -> Term {
        let Some((first, rest)) = stmts.split_first() else {
            return tail(self);
        };
        match first {
            Stmt::Let {
                pat: ir::Pat::Bind(x),
                value,
                ..
            } => self.unwrap_with(value, &|tr, v| {
                let body = tr.unwrap_stmts(rest, tail);
                if let Some(sig) = tr.local_scheme(x) {
                    Term::Let(x.as_str().into(), Some(sig), Rc::new(v), Rc::new(body))
                } else {
                    tr.value_let(x.as_str().into(), v, body)
                }
            }),
            Stmt::Let {
                pat: ir::Pat::Wild,
                value,
                ..
            }
            | Stmt::Expr(value) => self.unwrap_with(value, &|tr, v| {
                let body = tr.unwrap_stmts(rest, tail);
                Term::Let("_".into(), None, Rc::new(v), Rc::new(body))
            }),
            Stmt::Let { pat: p, value, .. } => self.unwrap_with(value, &|tr, v| {
                let body = tr.unwrap_stmts(rest, tail);
                Term::Match(
                    Rc::new(v),
                    Rc::from([Arm {
                        pat: pat(p),
                        guard: None,
                        body,
                    }]),
                )
            }),
            Stmt::Var { name, value, .. } | Stmt::Assign(name, value) => {
                self.unwrap_with(value, &|tr, v| {
                    let fresh = tr.fresh(name);
                    tr.versions.push((name.clone(), fresh.clone()));
                    let body = tr.unwrap_stmts(rest, tail);
                    tr.versions.pop();
                    Term::Let(fresh, None, Rc::new(v), Rc::new(body))
                })
            }
            Stmt::Fun { .. } => {
                let body = self.unwrap_stmts(rest, tail);
                self.stmt(first, body)
            }
        }
    }

    /// Evaluates `e`, passing its value to `k` (which returns an `Option`),
    /// short-circuiting immediately to `None` if an inner `?` sees `None`.
    #[allow(clippy::too_many_lines)]
    fn unwrap_with(&mut self, e: &ir::Expr, k: &dyn Fn(&mut Self, Term) -> Term) -> Term {
        if !contains_unwrap(e) {
            let v = self.expr(e);
            return k(self, v);
        }
        match &e.kind {
            ExprKind::Unwrap(inner) => self.unwrap_with(inner, &|tr, opt| tr.unwrap_match(opt, k)),
            ExprKind::Block(stmts, tail) => self.unwrap_stmts(stmts, &|tr| tr.unwrap_with(tail, k)),
            ExprKind::If(c, a, b) if !contains_unwrap(a) && !contains_unwrap(b) => self
                .unwrap_with(c, &|tr, cv| {
                    let a = tr.expr(a);
                    let b = tr.expr(b);
                    k(tr, cond(cv, a, b))
                }),
            ExprKind::Match(s, arms)
                if !arms.iter().any(|a| {
                    contains_unwrap(&a.body) || a.guard.as_ref().is_some_and(contains_unwrap)
                }) =>
            {
                self.unwrap_with(s, &|tr, sv| {
                    let arms = tr.arms(arms);
                    k(tr, Term::Match(Rc::new(sv), arms))
                })
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) if !contains_unwrap(b) => self
                .unwrap_with(a, &|tr, av| {
                    let bv = tr.expr(b);
                    k(tr, binary(*op, av, bv))
                }),
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
                self.unwrap_with(a, &|tr, av| {
                    let res = if *op == BinOp::And {
                        cond(
                            av,
                            tr.unwrap_return(b, true),
                            option(Some(Term::bool(false))),
                        )
                    } else {
                        cond(
                            av,
                            option(Some(Term::bool(true))),
                            tr.unwrap_return(b, true),
                        )
                    };
                    tr.unwrap_match(res, k)
                })
            }
            ExprKind::If(..) | ExprKind::Match(..) => {
                if !modified(e).is_empty() {
                    return stuck("`?` on an `Option` inside a mutable branch,");
                }
                let res = self.unwrap_return(e, true);
                self.unwrap_match(res, k)
            }
            ExprKind::Handle(h)
                if h.is_try()
                    && !contains_unwrap(&h.body)
                    && modified(&h.body).is_empty()
                    && !h
                        .errors
                        .iter()
                        .any(|a| a.guard.as_ref().is_some_and(contains_unwrap)) =>
            {
                let res = self.unwrap_return(e, true);
                self.unwrap_match(res, k)
            }
            ExprKind::Handle(_) => stuck("`?` on an `Option` inside a handler arm,"),
            ExprKind::Storage(storage)
                if matches!(storage.op, StorageOp::Region { .. })
                    && storage.operands.len() == 1 =>
            {
                if !modified(&storage.operands[0]).is_empty() {
                    return stuck("`?` on an `Option` inside a mutable local block,");
                }
                let res = self.unwrap_return(e, true);
                self.unwrap_match(res, k)
            }
            ExprKind::Storage(storage)
                if matches!(storage.op, StorageOp::AtOnce)
                    && let [body] = storage.operands.as_slice() =>
            {
                self.unwrap_with(body, k)
            }
            ExprKind::Within(_, inner) => {
                if contains_unwrap(inner) {
                    let res = self.unwrap_return(e, true);
                    self.unwrap_match(res, k)
                } else {
                    let v = self.expr(e);
                    k(self, v)
                }
            }
            ExprKind::WithOwnerEvidence(owner, inner) if contains_unwrap(inner) => {
                if contains_unwrap(owner) {
                    let mut parts = Vec::new();
                    e.each_child(&mut |c| parts.push(c.clone()));
                    self.unwrap_parts(e, &parts, &[], k)
                } else {
                    let res = self.unwrap_return(e, true);
                    self.unwrap_match(res, k)
                }
            }
            ExprKind::App { func, arg, .. } if layer_run(func).is_some() => {
                self.unwrap_with(layer_run(func).expect("layer"), &|tr, layer| {
                    let value = tr.provide_value(layer, arg, &|tr, body| tr.expr(body));
                    k(tr, value)
                })
            }
            ExprKind::App { func, arg, .. } if is_lang(func, Lang::AwaitEff) => {
                self.unwrap_with(arg, &|tr, a| k(tr, Term::Await(Rc::new(a))))
            }
            ExprKind::App {
                func,
                arg,
                arg_first,
                ..
            } => {
                if *arg_first {
                    self.unwrap_with(arg, &|tr, a| {
                        let x = tr.fresh("arg");
                        let rest = tr
                            .unwrap_with(func, &|tr, f| k(tr, Term::app(f, Term::Var(x.clone()))));
                        if contains_unwrap(func) {
                            Term::Let(x, None, Rc::new(a), Rc::new(rest))
                        } else {
                            tr.value_let(x, a, rest)
                        }
                    })
                } else if !contains_unwrap(func) && is_pure_callee(func) {
                    self.unwrap_with(arg, &|tr, a| {
                        let f = tr.expr(func);
                        k(tr, Term::app(f, a))
                    })
                } else {
                    self.unwrap_with(func, &|tr, f| {
                        let x = tr.fresh("callee");
                        let rest =
                            tr.unwrap_with(arg, &|tr, a| k(tr, Term::app(Term::Var(x.clone()), a)));
                        Term::Let(x, None, Rc::new(f), Rc::new(rest))
                    })
                }
            }
            ExprKind::Binary(op, a, b) => {
                if contains_unwrap(b) {
                    self.unwrap_with(a, &|tr, av| {
                        let x = tr.fresh("lhs");
                        let rest = tr
                            .unwrap_with(b, &|tr, bv| k(tr, binary(*op, Term::Var(x.clone()), bv)));
                        Term::Let(x, None, Rc::new(av), Rc::new(rest))
                    })
                } else {
                    self.unwrap_with(a, &|tr, av| {
                        let bv = tr.expr(b);
                        k(tr, binary(*op, av, bv))
                    })
                }
            }
            ExprKind::Lift(inner, _) => self.unwrap_with(inner, k),
            ExprKind::Not(x) => {
                self.unwrap_with(x, &|tr, v| k(tr, Term::app(Term::prim(Prim::Not), v)))
            }
            ExprKind::Neg(num, x) => {
                self.unwrap_with(x, &|tr, v| k(tr, Term::app(Term::prim(Prim::Neg(*num)), v)))
            }
            ExprKind::Ignore(x) => self.unwrap_with(x, &|tr, v| {
                Term::Let("_".into(), None, Rc::new(v), Rc::new(k(tr, Term::unit())))
            }),
            ExprKind::Await(x) => self.unwrap_with(x, &|tr, v| k(tr, Term::Await(Rc::new(v)))),
            ExprKind::Field(x, l) => self.unwrap_with(x, &|tr, v| {
                let projected = if l.label == "_tag" {
                    Term::app(Term::prim(Prim::TagOf), v)
                } else {
                    Term::Field(Rc::new(v), l.label.as_str().into())
                };
                k(tr, projected)
            }),
            ExprKind::ControlLoop { .. } | ExprKind::Loop { .. } => {
                stuck("`?` on an `Option` inside a loop,")
            }
            _ => {
                let mut parts = Vec::new();
                e.each_child(&mut |c| parts.push(c.clone()));
                self.unwrap_parts(e, &parts, &[], k)
            }
        }
    }

    fn unwrap_parts(
        &mut self,
        e: &ir::Expr,
        parts: &[ir::Expr],
        names: &[String],
        k: &dyn Fn(&mut Self, Term) -> Term,
    ) -> Term {
        let Some((first, rest)) = parts.split_first() else {
            let mut rebuilt = e.clone();
            let mut names = names.iter();
            rebuilt.each_child_mut(&mut |c| {
                *c = ir::Expr::new(ExprKind::Local(names.next().expect("part").clone()), c.span);
            });
            let value = self.expr(&rebuilt);
            return k(self, value);
        };
        self.unwrap_with(first, &|tr, value| {
            let name = tr.fresh("operand");
            let mut next_names = names.to_vec();
            next_names.push(name.to_string());
            let body = tr.unwrap_parts(e, rest, &next_names, k);
            Term::Let(name, None, Rc::new(value), Rc::new(body))
        })
    }
}
