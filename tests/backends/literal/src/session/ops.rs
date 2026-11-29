//! Application, task/scope execution, and binary operators for the literal session evaluator.

use std::collections::BTreeMap;

use flick_ir::{Arith, BinOp, Expr};

use super::eval::{EvalCtx, Signal};
use super::val::{BuiltinFn, Val, match_pat, vals_equal};

impl EvalCtx<'_> {
    pub(super) fn resolve_global(&self, module: &str, name: &str) -> Result<Val, Signal> {
        if let Some(val) = self
            .globals
            .get(&(module.to_owned(), name.to_owned()))
            .cloned()
        {
            return Ok(val);
        }
        match (module, name) {
            ("Fail", "fail") => Ok(Val::Builtin(BuiltinFn::Fail)),
            ("Platform", "stdout_line") => Ok(Val::Builtin(BuiltinFn::StdoutLine)),
            ("Scope", "run") => Ok(Val::Builtin(BuiltinFn::ScopeRun)),
            ("Scope", "add_finalizer") => Ok(Val::Builtin(BuiltinFn::ScopeAddFinalizer)),
            ("Scope", "defer") => Ok(Val::Builtin(BuiltinFn::ScopeDefer)),
            ("Prelude", "Some" | "Ok" | "Err") => Ok(Val::ConBuilder {
                name: name.to_owned(),
                arity: 1,
                collected: Vec::new(),
            }),
            ("Prelude", "None") => Ok(Val::Con {
                name: "None".to_owned(),
                fields: Vec::new(),
            }),
            _ => Err(Signal::Fault(format!("unbound global `{module}.{name}`"))),
        }
    }

    pub(super) fn resolve_perform(effect: &str, op: &str) -> Val {
        match (effect, op) {
            ("Fail" | "Prelude.Fail", "fail") => Val::Builtin(BuiltinFn::Fail),
            ("Host.Console" | "Console", "stdout_line") => Val::Builtin(BuiltinFn::StdoutLine),
            _ => Val::UnhandledEffect {
                effect: effect.to_owned(),
                op: op.to_owned(),
            },
        }
    }

    pub(super) fn apply(&mut self, func: Val, arg: Val) -> Result<Val, Signal> {
        match func {
            Val::ConBuilder {
                name,
                arity,
                mut collected,
            } => {
                collected.push(arg);
                if collected.len() >= arity {
                    Ok(Val::Con {
                        name,
                        fields: collected,
                    })
                } else {
                    Ok(Val::ConBuilder {
                        name,
                        arity,
                        collected,
                    })
                }
            }
            Val::Closure {
                module,
                params,
                body,
                mut env,
            } => {
                let Some((first, rest)) = params.split_first() else {
                    return self.eval_expr(&module, &body, &env);
                };
                if !match_pat(first, &arg, &mut env) {
                    return Err(Signal::Fault(
                        "function argument pattern mismatch".to_owned(),
                    ));
                }
                if rest.is_empty() {
                    self.eval_expr(&module, &body, &env)
                } else {
                    Ok(Val::Closure {
                        module,
                        params: rest.to_vec(),
                        body,
                        env,
                    })
                }
            }
            Val::Builtin(BuiltinFn::Fail) => Err(Signal::TypedError(arg)),
            Val::Builtin(BuiltinFn::StdoutLine) => match arg {
                Val::Str(line) => {
                    self.stdout.push_str(&line);
                    self.stdout.push('\n');
                    Ok(Val::Unit)
                }
                _ => Err(Signal::Fault(
                    "Platform.stdout_line expects String".to_owned(),
                )),
            },
            Val::Builtin(BuiltinFn::ScopeAddFinalizer | BuiltinFn::ScopeDefer) => {
                if let Some(frame) = self.scopes.last_mut() {
                    frame.push(arg);
                }
                Ok(Val::Unit)
            }
            Val::UnhandledEffect { effect, op } => Err(Signal::UnhandledEffect { effect, op }),
            Val::Builtin(BuiltinFn::ScopeRun) => {
                self.scopes.push(Vec::new());
                let body_result = self.apply(arg, Val::Unit);
                let finalizers = self.scopes.pop().unwrap_or_default();
                let mut ran = false;
                for fin in finalizers.into_iter().rev() {
                    ran = true;
                    let _ = self.run_finalizer(fin);
                }
                if ran {
                    self.finalized_any = true;
                }
                match body_result {
                    Err(Signal::Interrupted { finalized }) => Err(Signal::Interrupted {
                        finalized: finalized || ran,
                    }),
                    other => other,
                }
            }
            other => Err(Signal::Fault(format!(
                "cannot call non-function: {other:?}"
            ))),
        }
    }

    pub(super) fn run_task(&mut self, task: Val) -> Result<Val, Signal> {
        match task {
            Val::Task { module, body, env } => self.eval_expr(&module, &body, &env),
            other => Ok(other),
        }
    }

    fn run_finalizer(&mut self, fin: Val) -> Result<(), Signal> {
        let prev = self.ignore_interrupt;
        self.ignore_interrupt = true;
        let res = match fin {
            Val::Closure { .. } => self.apply(fin, Val::Unit).map(|_| ()),
            other => self.run_task(other).map(|_| ()),
        };
        self.ignore_interrupt = prev;
        res
    }

    pub(super) fn eval_binary(
        &mut self,
        module: &str,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        env: &BTreeMap<String, Val>,
    ) -> Result<Val, Signal> {
        if matches!(op, BinOp::And) {
            return match self.eval_expr(module, lhs, env)? {
                Val::Bool(false) => Ok(Val::Bool(false)),
                Val::Bool(true) => self.eval_expr(module, rhs, env),
                other => Err(Signal::Fault(format!("&& on {other:?}"))),
            };
        }
        if matches!(op, BinOp::Or) {
            return match self.eval_expr(module, lhs, env)? {
                Val::Bool(true) => Ok(Val::Bool(true)),
                Val::Bool(false) => self.eval_expr(module, rhs, env),
                other => Err(Signal::Fault(format!("|| on {other:?}"))),
            };
        }
        let a = self.eval_expr(module, lhs, env)?;
        let b = self.eval_expr(module, rhs, env)?;
        match (op, a, b) {
            (BinOp::Arith(Arith::Add, _), Val::Int(x), Val::Int(y)) => {
                Ok(Val::Int(x.wrapping_add(y)))
            }
            (BinOp::Arith(Arith::Sub, _), Val::Int(x), Val::Int(y)) => {
                Ok(Val::Int(x.wrapping_sub(y)))
            }
            (BinOp::Arith(Arith::Mul, _), Val::Int(x), Val::Int(y)) => {
                Ok(Val::Int(x.wrapping_mul(y)))
            }
            (BinOp::Arith(Arith::Div, _), Val::Int(x), Val::Int(y)) if y != 0 => {
                Ok(Val::Int(x / y))
            }
            (BinOp::Arith(Arith::Rem, _), Val::Int(x), Val::Int(y)) if y != 0 => {
                Ok(Val::Int(x % y))
            }
            (BinOp::Arith(Arith::Add, _), Val::Float(x), Val::Float(y)) => Ok(Val::Float(x + y)),
            (BinOp::Arith(Arith::Sub, _), Val::Float(x), Val::Float(y)) => Ok(Val::Float(x - y)),
            (BinOp::Arith(Arith::Mul, _), Val::Float(x), Val::Float(y)) => Ok(Val::Float(x * y)),
            (BinOp::Arith(Arith::Div, _), Val::Float(x), Val::Float(y)) => Ok(Val::Float(x / y)),
            (BinOp::Concat, Val::Str(mut x), Val::Str(y)) => {
                x.push_str(&y);
                Ok(Val::Str(x))
            }
            (BinOp::ListConcat, Val::List(mut x), Val::List(y)) => {
                x.extend(y);
                Ok(Val::List(x))
            }
            (BinOp::Eq | BinOp::Same, x, y) => Ok(Val::Bool(vals_equal(&x, &y))),
            (BinOp::NotEq | BinOp::NotSame, x, y) => Ok(Val::Bool(!vals_equal(&x, &y))),
            (BinOp::Lt, Val::Int(x), Val::Int(y)) => Ok(Val::Bool(x < y)),
            (BinOp::Le, Val::Int(x), Val::Int(y)) => Ok(Val::Bool(x <= y)),
            (BinOp::Gt, Val::Int(x), Val::Int(y)) => Ok(Val::Bool(x > y)),
            (BinOp::Ge, Val::Int(x), Val::Int(y)) => Ok(Val::Bool(x >= y)),
            (op, x, y) => Err(Signal::Fault(format!(
                "unsupported binary op {op:?} on {x:?}, {y:?}"
            ))),
        }
    }
}
