//! Deterministic portable-IR evaluator for the `test/literal` REPL session
//! runner (`live` and `replay` modes), supporting lexical closures, shadowing,
//! typed errors, `Platform.stdout_line`, `Scope` finalizers, and interruption.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use flick_backend::session::protocol::{EvalResult, TypeDescriptor};
use flick_ir::{Expr, ExprKind, ItemKind, Module, Num, Stmt, StorageOp};

use super::val::{Val, eval_lit, match_pat};

pub(super) enum Signal {
    TypedError(Val),
    UnhandledEffect { effect: String, op: String },
    Interrupted { finalized: bool },
    LoopBreak { id: String, value: Val },
    LoopContinue { id: String },
    Fault(String),
}

/// Execution state shared across phrases (`live`) or reset per phrase (`replay`).
#[derive(Default)]
pub struct SessionState {
    pub globals: BTreeMap<(String, String), Val>,
}

pub(super) struct EvalCtx<'a> {
    pub(super) globals: &'a mut BTreeMap<(String, String), Val>,
    pub(super) stdout: String,
    pub(super) scopes: Vec<Vec<Val>>,
    pub(super) interrupt: &'a Arc<AtomicBool>,
    pub(super) ignore_interrupt: bool,
    pub(super) finalized_any: bool,
}

pub struct EvalOutput {
    pub outcome: EvalResult,
    pub stdout: String,
    pub interrupted: bool,
    pub finalized: bool,
}

impl SessionState {
    /// Evaluates one phrase module against persistent `self.globals` (`live`).
    pub fn eval_live(
        &mut self,
        module: &Module,
        entry: Option<&str>,
        is_task: bool,
        expected_type: Option<&TypeDescriptor>,
        interrupt: &Arc<AtomicBool>,
        ignore_interrupt: bool,
    ) -> EvalOutput {
        let snapshot = self.globals.clone();
        let out = self.run_module(
            module,
            entry,
            is_task,
            expected_type,
            interrupt,
            ignore_interrupt,
        );
        if out.interrupted
            || !matches!(
                out.outcome,
                EvalResult::Value { .. } | EvalResult::Declaration
            )
        {
            self.globals = snapshot;
        }
        out
    }

    /// Replays all earlier `Repl.P*` modules from scratch and evaluates `target_module`.
    pub fn eval_replay(
        modules: &[Module],
        target_module: &str,
        entry: Option<&str>,
        is_task: bool,
        expected_type: Option<&TypeDescriptor>,
        interrupt: &Arc<AtomicBool>,
        ignore_interrupt: bool,
    ) -> EvalOutput {
        let mut fresh = Self::default();
        let mut ordered: Vec<&Module> = modules.iter().collect();
        ordered.sort_by_key(|m| phrase_order(&m.name));
        for m in ordered {
            if m.name == target_module {
                return fresh.run_module(
                    m,
                    entry,
                    is_task,
                    expected_type,
                    interrupt,
                    ignore_interrupt,
                );
            }
            let step = fresh.run_module(m, None, false, None, interrupt, ignore_interrupt);
            if step.interrupted || !matches!(step.outcome, EvalResult::Declaration) {
                return step;
            }
        }
        EvalOutput {
            outcome: EvalResult::Fault {
                message: format!("target module `{target_module}` not found in replay program"),
            },
            stdout: String::new(),
            interrupted: false,
            finalized: false,
        }
    }

    fn run_module(
        &mut self,
        module: &Module,
        entry: Option<&str>,
        is_task: bool,
        expected_type: Option<&TypeDescriptor>,
        interrupt: &Arc<AtomicBool>,
        ignore_interrupt: bool,
    ) -> EvalOutput {
        let mut ctx = EvalCtx {
            globals: &mut self.globals,
            stdout: String::new(),
            scopes: Vec::new(),
            interrupt,
            ignore_interrupt,
            finalized_any: false,
        };
        match ctx.eval_module_items(module, entry, is_task) {
            Ok(Some(val)) => EvalOutput {
                outcome: EvalResult::Value {
                    value: val.to_wire(expected_type),
                },
                stdout: ctx.stdout,
                interrupted: false,
                finalized: false,
            },
            Ok(None) => EvalOutput {
                outcome: EvalResult::Declaration,
                stdout: ctx.stdout,
                interrupted: false,
                finalized: false,
            },
            Err(Signal::TypedError(err_val)) => EvalOutput {
                outcome: EvalResult::TypedError {
                    rendered: err_val.render_error(),
                    error_type: expected_type.and_then(|t| t.error_display.clone()),
                },
                stdout: ctx.stdout,
                interrupted: false,
                finalized: false,
            },
            Err(Signal::UnhandledEffect { effect, op }) => EvalOutput {
                outcome: EvalResult::UnhandledEffect { effect, op },
                stdout: ctx.stdout,
                interrupted: false,
                finalized: false,
            },
            Err(Signal::Interrupted { finalized }) => EvalOutput {
                outcome: EvalResult::Declaration,
                stdout: ctx.stdout,
                interrupted: true,
                finalized: finalized || ctx.finalized_any,
            },
            Err(Signal::Fault(message)) => EvalOutput {
                outcome: EvalResult::Fault { message },
                stdout: ctx.stdout,
                interrupted: false,
                finalized: false,
            },
            Err(Signal::LoopBreak { .. } | Signal::LoopContinue { .. }) => EvalOutput {
                outcome: EvalResult::Fault {
                    message: "unhandled loop exit outside loop".to_owned(),
                },
                stdout: ctx.stdout,
                interrupted: false,
                finalized: false,
            },
        }
    }
}

impl EvalCtx<'_> {
    fn eval_module_items(
        &mut self,
        module: &Module,
        entry: Option<&str>,
        is_task: bool,
    ) -> Result<Option<Val>, Signal> {
        let local_env = BTreeMap::new();
        for item in &module.items {
            match &item.kind {
                ItemKind::Value { name, body, .. } => {
                    if name == "__repl_let_bang_unwrap" {
                        continue;
                    }
                    let val = if name == "__repl_let_bang_val"
                        && let Some(rhs) = self
                            .globals
                            .get(&(module.name.clone(), "__repl_let_bang_rhs".to_owned()))
                            .cloned()
                    {
                        if is_task { self.run_task(rhs)? } else { rhs }
                    } else {
                        self.eval_expr(&module.name, body, &local_env)?
                    };
                    self.globals
                        .insert((module.name.clone(), name.clone()), val);
                }
                ItemKind::Destructure { pattern, body, .. } => {
                    let val = self.eval_expr(&module.name, body, &local_env)?;
                    let mut bound = BTreeMap::new();
                    if !match_pat(pattern, &val, &mut bound) {
                        return Err(Signal::Fault("irrefutable pattern mismatch".to_owned()));
                    }
                    for (k, v) in bound {
                        self.globals.insert((module.name.clone(), k), v);
                    }
                }
                ItemKind::Constructor(con) => {
                    let val = if con.arity == 0 {
                        Val::Con {
                            name: con.name.clone(),
                            fields: Vec::new(),
                        }
                    } else {
                        Val::ConBuilder {
                            name: con.name.clone(),
                            arity: con.arity,
                            collected: Vec::new(),
                        }
                    };
                    self.globals
                        .insert((module.name.clone(), con.name.clone()), val);
                }
                ItemKind::Foreign(_) | ItemKind::Service { .. } | ItemKind::Instance { .. } => {}
            }
        }
        let Some(entry_name) = entry else {
            return Ok(None);
        };
        if entry_name == "__repl_let_bang_rhs" {
            return Ok(None);
        }
        let Some(val) = self
            .globals
            .get(&(module.name.clone(), entry_name.to_owned()))
            .cloned()
        else {
            return Err(Signal::Fault(format!(
                "entry symbol `{}.{entry_name}` not found",
                module.name
            )));
        };
        if is_task {
            Ok(Some(self.run_task(val)?))
        } else {
            Ok(Some(val))
        }
    }

    #[allow(clippy::too_many_lines)]
    pub(super) fn eval_expr(
        &mut self,
        module: &str,
        expr: &Expr,
        env: &BTreeMap<String, Val>,
    ) -> Result<Val, Signal> {
        self.check_interrupt()?;
        match &expr.kind {
            ExprKind::Lit(lit) => Ok(eval_lit(lit)),
            ExprKind::Local(name) | ExprKind::Var(name) => env
                .get(name)
                .cloned()
                .ok_or_else(|| Signal::Fault(format!("unbound local `{name}`"))),
            ExprKind::Global {
                module: gm,
                name: gn,
                ..
            } => self.resolve_global(gm, gn),
            ExprKind::Perform { effect, op, .. } => Ok(Self::resolve_perform(effect, op)),
            ExprKind::Con(con) if con.arity == 0 => Ok(Val::Con {
                name: con.name.clone(),
                fields: Vec::new(),
            }),
            ExprKind::Con(con) => Ok(Val::ConBuilder {
                name: con.name.clone(),
                arity: con.arity,
                collected: Vec::new(),
            }),
            ExprKind::Lambda { params, body } => Ok(Val::Closure {
                module: module.to_owned(),
                params: params.iter().map(|p| p.pat.clone()).collect(),
                body: body.clone(),
                env: env.clone(),
            }),
            ExprKind::App {
                func,
                arg,
                arg_first,
                ..
            } => {
                let (fval, aval) = if *arg_first {
                    let a = self.eval_expr(module, arg, env)?;
                    let f = self.eval_expr(module, func, env)?;
                    (f, a)
                } else {
                    let f = self.eval_expr(module, func, env)?;
                    let a = self.eval_expr(module, arg, env)?;
                    (f, a)
                };
                self.apply(fval, aval)
            }
            ExprKind::Block(stmts, tail) => self.eval_block(module, stmts, tail, env),
            ExprKind::If(cond, then_e, else_e) => match self.eval_expr(module, cond, env)? {
                Val::Bool(true) => self.eval_expr(module, then_e, env),
                Val::Bool(false) => self.eval_expr(module, else_e, env),
                other => Err(Signal::Fault(format!("non-bool if condition: {other:?}"))),
            },
            ExprKind::Match(scrut, arms) => {
                let val = self.eval_expr(module, scrut, env)?;
                for arm in arms {
                    let mut arm_env = env.clone();
                    if match_pat(&arm.pat, &val, &mut arm_env) {
                        if let Some(guard) = &arm.guard
                            && !matches!(self.eval_expr(module, guard, &arm_env)?, Val::Bool(true))
                        {
                            continue;
                        }
                        return self.eval_expr(module, &arm.body, &arm_env);
                    }
                }
                Err(Signal::Fault("non-exhaustive match".to_owned()))
            }
            ExprKind::Tuple(items) => Ok(Val::Tuple(self.eval_list(module, items, env)?)),
            ExprKind::List(items) => Ok(Val::List(self.eval_list(module, items, env)?)),
            ExprKind::Record(fields) => {
                let mut out = Vec::with_capacity(fields.len());
                for (name, e) in fields {
                    out.push((name.clone(), self.eval_expr(module, e, env)?));
                }
                Ok(Val::Record(out))
            }
            ExprKind::Update(base, updates) => {
                let Val::Record(mut fields) = self.eval_expr(module, base, env)? else {
                    return Err(Signal::Fault("record update on non-record".to_owned()));
                };
                for (name, e) in updates {
                    let v = self.eval_expr(module, e, env)?;
                    if let Some((_, existing)) = fields.iter_mut().find(|(k, _)| k == name) {
                        *existing = v;
                    } else {
                        fields.push((name.clone(), v));
                    }
                }
                Ok(Val::Record(fields))
            }
            ExprKind::RecordOverlay(left, right) => {
                let left = self.eval_expr(module, left, env)?;
                let right = self.eval_expr(module, right, env)?;
                let (Val::Record(left), Val::Record(right)) = (left, right) else {
                    return Err(Signal::Fault("record spread on non-record".to_owned()));
                };
                let mut fields: BTreeMap<_, _> = left.into_iter().collect();
                fields.extend(right);
                let mut fields: Vec<_> = fields.into_iter().collect();
                flick_ir::sort_by_utf16(&mut fields, |field| &field.0);
                Ok(Val::Record(fields))
            }
            ExprKind::Field(base, name) => match self.eval_expr(module, base, env)? {
                Val::Record(fields) => fields
                    .into_iter()
                    .find(|(k, _)| k == &name.label)
                    .map(|(_, v)| v)
                    .ok_or_else(|| Signal::Fault(format!("missing record field `{}`", name.label))),
                other => Err(Signal::Fault(format!("field access on {other:?}"))),
            },
            ExprKind::Binary(op, lhs, rhs) => self.eval_binary(module, *op, lhs, rhs, env),
            ExprKind::Not(inner) => match self.eval_expr(module, inner, env)? {
                Val::Bool(b) => Ok(Val::Bool(!b)),
                other => Err(Signal::Fault(format!("not on non-bool: {other:?}"))),
            },
            ExprKind::Neg(num, inner) => match (num, self.eval_expr(module, inner, env)?) {
                (Num::Float | Num::Float32, Val::Float(f)) => Ok(Val::Float(-f)),
                (_, Val::Int(n)) => Ok(Val::Int(n.wrapping_neg())),
                (_, other) => Err(Signal::Fault(format!("neg on {other:?}"))),
            },
            ExprKind::Ignore(inner) => {
                let _ = self.eval_expr(module, inner, env)?;
                Ok(Val::Unit)
            }
            ExprKind::Task(body) => Ok(Val::Task {
                module: module.to_owned(),
                body: body.clone(),
                env: env.clone(),
            }),
            ExprKind::Await(inner) => {
                let task = self.eval_expr(module, inner, env)?;
                self.run_task(task)
            }
            ExprKind::Loop { condition, body } => loop {
                self.check_interrupt()?;
                match self.eval_expr(module, condition, env)? {
                    Val::Bool(true) => {
                        let _ = self.eval_expr(module, body, env)?;
                    }
                    Val::Bool(false) => return Ok(Val::Unit),
                    other => return Err(Signal::Fault(format!("non-bool loop cond: {other:?}"))),
                }
            },
            ExprKind::ControlLoop {
                id,
                condition,
                body,
                ..
            } => loop {
                self.check_interrupt()?;
                if let Some(cond) = condition
                    && !matches!(self.eval_expr(module, cond, env)?, Val::Bool(true))
                {
                    return Ok(Val::Unit);
                }
                match self.eval_expr(module, body, env) {
                    Ok(_) => {}
                    Err(Signal::LoopContinue { id: cid }) if cid == *id => {}
                    Err(Signal::LoopBreak { id: bid, value }) if bid == *id => return Ok(value),
                    Err(other) => return Err(other),
                }
            },
            ExprKind::LoopExit { id, value } => match value {
                Some(e) => Err(Signal::LoopBreak {
                    id: id.clone(),
                    value: self.eval_expr(module, e, env)?,
                }),
                None => Err(Signal::LoopContinue { id: id.clone() }),
            },
            ExprKind::Lift(inner, _)
            | ExprKind::Within(_, inner)
            | ExprKind::WithOwnerEvidence(_, inner)
            | ExprKind::Dicts(inner, _)
            | ExprKind::Abstract(_, inner) => self.eval_expr(module, inner, env),
            ExprKind::ReadOwnerEvidence => Ok(Val::Unit),
            // a runtime computation in a pure stage runs at once
            ExprKind::Storage(s) if s.op == StorageOp::AtOnce => {
                self.eval_expr(module, &s.operands[0], env)
            }
            other => Err(Signal::Fault(format!(
                "unsupported IR expression in literal session evaluator: {other:?}"
            ))),
        }
    }

    fn eval_list(
        &mut self,
        module: &str,
        items: &[Expr],
        env: &BTreeMap<String, Val>,
    ) -> Result<Vec<Val>, Signal> {
        let mut out = Vec::with_capacity(items.len());
        for item in items {
            out.push(self.eval_expr(module, item, env)?);
        }
        Ok(out)
    }

    fn eval_block(
        &mut self,
        module: &str,
        stmts: &[Stmt],
        tail: &Expr,
        env: &BTreeMap<String, Val>,
    ) -> Result<Val, Signal> {
        let mut block_env = env.clone();
        for stmt in stmts {
            match stmt {
                Stmt::Let { pat, value, .. } => {
                    let v = self.eval_expr(module, value, &block_env)?;
                    if !match_pat(pat, &v, &mut block_env) {
                        return Err(Signal::Fault("let pattern mismatch".to_owned()));
                    }
                }
                Stmt::Var { name, value, .. }
                | Stmt::Assign(name, value)
                | Stmt::Fun { name, value, .. } => {
                    let v = self.eval_expr(module, value, &block_env)?;
                    block_env.insert(name.clone(), v);
                }
                Stmt::Expr(e) => {
                    let _ = self.eval_expr(module, e, &block_env)?;
                }
            }
        }
        self.eval_expr(module, tail, &block_env)
    }

    fn check_interrupt(&self) -> Result<(), Signal> {
        if !self.ignore_interrupt && self.interrupt.load(Ordering::Acquire) {
            return Err(Signal::Interrupted { finalized: false });
        }
        Ok(())
    }
}

fn phrase_order(module: &str) -> u32 {
    module
        .strip_prefix("Repl.P")
        .and_then(|n| n.parse::<u32>().ok())
        .unwrap_or(u32::MAX)
}
