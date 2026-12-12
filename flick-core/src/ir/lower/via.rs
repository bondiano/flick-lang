//! Synthesizing ordinary IR instance methods for `deriving ... via Strategy`.
//!
//! All lambda parameters bind plain variables (`Pat::Bind`) and unwrap wrapper
//! constructors via explicit `ExprKind::Match` arms, keeping pure derived
//! methods directly admissible by `logic::term` for law certificates as well as
//! every runtime backend and `flick-model`.

use crate::ir::{Arm, Expr, ExprKind, Param, Pat, Stage, Stmt};
use crate::source::Span;
use crate::types::{Constructor, Dict, ViaDirection, ViaInstance, ViaTransport};

struct Builder<'a> {
    via: &'a ViaInstance,
    span: Span,
    next_id: usize,
}

impl Builder<'_> {
    fn of(&self, kind: ExprKind) -> Expr {
        Expr::new(kind, self.span)
    }

    fn fresh(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("$via_{prefix}{id}")
    }

    fn local(&self, name: &str) -> Expr {
        self.of(ExprKind::Local(name.to_owned()))
    }

    fn app(&self, func: Expr, arg: Expr, stage: Stage) -> Expr {
        self.of(ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage,
            arg_first: false,
        })
    }

    fn apply_transport(&mut self, transport: &ViaTransport, expr: Expr) -> Expr {
        match transport {
            ViaTransport::Identity => expr,
            ViaTransport::Coerce(dir) => {
                let (unwrap, wrap) = match dir {
                    ViaDirection::ToStrategy => (
                        self.via.target_ctors.as_slice(),
                        self.via.strategy_ctors.as_slice(),
                    ),
                    ViaDirection::FromStrategy => (
                        self.via.strategy_ctors.as_slice(),
                        self.via.target_ctors.as_slice(),
                    ),
                };
                self.unwrap_then_wrap(expr, unwrap, wrap)
            }
            ViaTransport::Fun { .. } => self.wrap_fun(transport, expr),
            ViaTransport::Tuple(plans) => {
                let names: Vec<String> = (0..plans.len()).map(|_| self.fresh("t")).collect();
                let pat = Pat::Tuple(names.iter().cloned().map(Pat::Bind).collect());
                let items = names
                    .iter()
                    .zip(plans)
                    .map(|(n, plan)| self.apply_transport(plan, self.local(n)))
                    .collect();
                self.of(ExprKind::Match(
                    Box::new(expr),
                    vec![arm(pat, self.of(ExprKind::Tuple(items)))],
                ))
            }
            ViaTransport::Record(fields) => {
                let names: Vec<(String, String)> = fields
                    .iter()
                    .map(|(label, _)| (label.clone(), self.fresh("r")))
                    .collect();
                let pat = Pat::Record(
                    names
                        .iter()
                        .map(|(label, n)| (label.clone(), Pat::Bind(n.clone())))
                        .collect(),
                );
                let rebuilt = names
                    .iter()
                    .zip(fields)
                    .map(|((_, n), (label, plan))| {
                        (label.clone(), self.apply_transport(plan, self.local(n)))
                    })
                    .collect();
                self.of(ExprKind::Match(
                    Box::new(expr),
                    vec![arm(pat, self.of(ExprKind::Record(rebuilt)))],
                ))
            }
            ViaTransport::Option { none, some, inner } => {
                let v = self.fresh("v");
                let arg = self.apply_transport(inner, self.local(&v));
                let some_body = self.app(self.of(ExprKind::Con(some.clone())), arg, Stage::Pure);
                self.of(ExprKind::Match(
                    Box::new(expr),
                    vec![
                        arm(
                            Pat::Con(none.clone(), Vec::new()),
                            self.of(ExprKind::Con(none.clone())),
                        ),
                        arm(Pat::Con(some.clone(), vec![Pat::Bind(v)]), some_body),
                    ],
                ))
            }
            ViaTransport::Result {
                err_ctor,
                ok_ctor,
                err,
                ok,
            } => {
                let e_var = self.fresh("e");
                let o_var = self.fresh("o");
                let err_arg = self.apply_transport(err, self.local(&e_var));
                let err_body = self.app(
                    self.of(ExprKind::Con(err_ctor.clone())),
                    err_arg,
                    Stage::Pure,
                );
                let ok_arg = self.apply_transport(ok, self.local(&o_var));
                let ok_body =
                    self.app(self.of(ExprKind::Con(ok_ctor.clone())), ok_arg, Stage::Pure);
                self.of(ExprKind::Match(
                    Box::new(expr),
                    vec![
                        arm(Pat::Con(err_ctor.clone(), vec![Pat::Bind(e_var)]), err_body),
                        arm(Pat::Con(ok_ctor.clone(), vec![Pat::Bind(o_var)]), ok_body),
                    ],
                ))
            }
        }
    }

    fn unwrap_then_wrap(
        &mut self,
        expr: Expr,
        unwrap: &[Constructor],
        wrap: &[Constructor],
    ) -> Expr {
        let Some((first, rest)) = unwrap.split_first() else {
            return wrap.iter().rev().fold(expr, |acc, ctor| {
                self.app(self.of(ExprKind::Con(ctor.clone())), acc, Stage::Pure)
            });
        };
        let u = self.fresh("u");
        let inner = self.unwrap_then_wrap(self.local(&u), rest, wrap);
        self.of(ExprKind::Match(
            Box::new(expr),
            vec![arm(Pat::Con(first.clone(), vec![Pat::Bind(u)]), inner)],
        ))
    }

    /// Wraps a function expression, coalescing consecutive pure parameters with
    /// at most one trailing effectful parameter so intermediate non-pure stages
    /// run at their own stage rather than being delayed.
    fn wrap_fun(&mut self, transport: &ViaTransport, expr: Expr) -> Expr {
        let mut steps: Vec<(Stage, &ViaTransport)> = Vec::new();
        let mut rest = transport;
        while let ViaTransport::Fun {
            stage,
            param,
            result,
        } = rest
        {
            steps.push((*stage, param));
            rest = result;
            if *stage != Stage::Pure {
                break;
            }
        }
        let inline_callee = is_pure_callee(&expr);
        let (bind_stmt, callee) = if inline_callee {
            (None, expr)
        } else {
            let f = self.fresh("f");
            (
                Some(Stmt::let_bind(Pat::Bind(f.clone()), expr)),
                self.local(&f),
            )
        };
        let mut params = Vec::with_capacity(steps.len());
        let mut call = callee;
        for (stage, param_plan) in steps {
            let x = self.fresh("x");
            params.push(Param {
                pat: Pat::Bind(x.clone()),
                stage,
                ty: None,
                binder_types: Vec::new(),
            });
            let arg = self.apply_transport(param_plan, self.local(&x));
            call = self.app(call, arg, stage);
        }
        let body = self.apply_transport(rest, call);
        let lambda = self.of(ExprKind::Lambda {
            params,
            body: Box::new(body),
        });
        match bind_stmt {
            Some(stmt) => self.of(ExprKind::Block(vec![stmt], Box::new(lambda))),
            None => lambda,
        }
    }
}

/// Whether `expr` can safely stand directly inside a wrapper lambda without
/// changing evaluation order or duplicating work.
fn is_pure_callee(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Local(_) | ExprKind::Method { .. } => true,
        ExprKind::Dicts(inner, _) => is_pure_callee(inner),
        _ => false,
    }
}

fn arm(pat: Pat, body: Expr) -> Arm {
    Arm {
        pat,
        binder_types: Vec::new(),
        guard: None,
        body,
    }
}

/// Synthesizes all methods of a `via`-derived instance.
pub fn methods(via: &ViaInstance, span: Span) -> Vec<(String, Expr)> {
    via.methods
        .iter()
        .map(|method| {
            let mut builder = Builder {
                via,
                span,
                next_id: 0,
            };
            let mut base = builder.of(ExprKind::Method {
                dict: via.strategy_dict.clone(),
                name: method.name.clone(),
                type_args: Vec::new(),
            });
            if !method.own_dicts.is_empty() {
                let dicts = method
                    .own_dicts
                    .iter()
                    .map(|name| Dict::Given(name.clone()))
                    .collect();
                base = builder.of(ExprKind::Dicts(Box::new(base), dicts));
            }
            let mut body = builder.apply_transport(&method.transport, base);
            if !method.own_dicts.is_empty() {
                body = builder.of(ExprKind::Abstract(method.own_dicts.clone(), Box::new(body)));
            }
            (method.name.clone(), body)
        })
        .collect()
}
