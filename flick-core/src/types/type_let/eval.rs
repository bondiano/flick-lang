//! Reducing type-level computations. A value is a `Type`. The argument of a
//! call stays an unevaluated thunk until the body needs it, so an argument
//! no branch selects costs nothing. A match tries its arms in order: the
//! first that matches is taken, one that cannot match is skipped, and one
//! that cannot be decided yet leaves the call waiting, as a value of its
//! own, for what it needs to be known. A call in tail position continues the
//! loop of its caller, so a long recursion takes steps, not stack.

use std::sync::Arc;

use crate::logic::conversion::Step;
use crate::types::Checker;
use crate::types::env::Form;
use crate::types::lang;
use crate::types::ty::{Body, Builtin, Fun, Index, Lit, Pat, Term, Type};
pub(super) use fuel::STEPS;
pub use fuel::{BudgetKind, EvalBudget, EvalStats};
pub(in crate::types) use fuel::{DiagTrace, Fuel, Stop};
use matching::Matched;
use memo::{MemoKey, MemoProbe, store_memo};
pub(in crate::types) use ops::NAT;
use ops::truth;
use profile::Frame;
pub use profile::{CallCost, CostPlace, CostReport, MAX_CALLS};

mod env;
mod fuel;
mod matching;
mod memo;
mod profile;

impl Checker<'_> {
    /// The checked body of a `type let`, of this module or from the
    /// interface of the module that declares it.
    pub(self) fn let_body(&self, module: &str, name: &str) -> Option<Arc<Body>> {
        match &self.env.type_def(module, name)?.form {
            Form::TypeLet { body, .. } => body.clone(),
            _ => None,
        }
    }

    /// The normal form of `ty` within the budget of one reduction.
    pub(in crate::types) fn index_normal(&self, ty: &Type) -> Result<Type, Stop> {
        self.normalize_index(ty, &mut Fuel::new(STEPS))
    }

    /// `ty` reduced as far as it goes now, or `None` when it does not move
    /// or cannot reduce.
    pub(in crate::types) fn reduce_head(&self, ty: &Type) -> Option<Type> {
        match self.index_normal(ty) {
            Ok(reduced) if reduced != *ty => Some(reduced),
            _ => None,
        }
    }

    /// `ty` normalized, with its aliases expanded at the head: what an
    /// operation on records reads.
    pub(in crate::types) fn index_unfolded(
        &self,
        ty: &Type,
        fuel: &mut Fuel<'_>,
    ) -> Result<Type, Stop> {
        let mut ty = self.normalize_index(ty, fuel)?;
        loop {
            let expanded = self.unfold_aliases(&ty);
            if expanded == ty {
                return Ok(ty);
            }
            fuel.step()?;
            ty = self.normalize_index(&expanded, fuel)?;
        }
    }

    /// The normal form of `ty`: reduced at its head and in every part.
    pub(in crate::types) fn normalize_index(
        &self,
        ty: &Type,
        fuel: &mut Fuel<'_>,
    ) -> Result<Type, Stop> {
        fuel.enter_depth()?;
        let outer = fuel.enter_frame();
        let result = self.index_normal_parts(ty, fuel);
        fuel.leave_frame(outer);
        fuel.leave_depth();
        result
    }

    fn index_normal_parts(&self, ty: &Type, fuel: &mut Fuel<'_>) -> Result<Type, Stop> {
        fuel.check_cancelled()?;
        let mut memo_key = None;
        let head = self.index_forced_with_memo(ty.clone(), fuel, &mut memo_key)?;
        fuel.run_parts();
        let mut stop = None;
        let mut part = |t: &Type| {
            if stop.is_some() {
                return Type::Error;
            }
            match self.normalize_index(t, fuel) {
                Ok(t) => t,
                Err(e) => {
                    stop.get_or_insert(e);
                    Type::Error
                }
            }
        };
        let normal = match head {
            Type::Index(index) => match *index {
                Index::Cons(head, tail) => {
                    let h = part(&head);
                    let t = part(&tail);
                    if stop.is_none() {
                        match cons(h, t, fuel) {
                            Ok(v) => v,
                            Err(e) => {
                                stop.get_or_insert(e);
                                Type::Error
                            }
                        }
                    } else {
                        Type::Error
                    }
                }
                Index::Succ(inner) => {
                    let inner = part(&inner);
                    if stop.is_none() {
                        succ(inner, fuel).unwrap_or_else(|e| {
                            stop.get_or_insert(e);
                            Type::Error
                        })
                    } else {
                        Type::Error
                    }
                }
                // a function or a call that waits keeps its arguments as
                // they are: one it never uses is never computed
                apply @ Index::Apply { .. } => Type::Index(Box::new(apply)),
                other => Type::Index(Box::new(other.map_types(&mut part))),
            },
            other => other.map_children(&mut part),
        };
        if let Some(err) = stop {
            return Err(err);
        }
        if let Some(key) = memo_key {
            store_memo(key, &normal, fuel);
        }
        Ok(normal)
    }

    /// `ty` reduced at its head, nested within the depth budget.
    pub(self) fn index_forced(&self, ty: Type, fuel: &mut Fuel<'_>) -> Result<Type, Stop> {
        self.index_forced_with_memo(ty, fuel, &mut None)
    }

    fn index_forced_with_memo(
        &self,
        ty: Type,
        fuel: &mut Fuel<'_>,
        memo_key: &mut Option<MemoKey>,
    ) -> Result<Type, Stop> {
        fuel.enter_depth()?;
        let outer = fuel.enter_frame();
        let result = self.index_head(ty, outer, fuel, memo_key);
        fuel.leave_frame(outer);
        fuel.leave_depth();
        result
    }

    /// Reduces the head of `ty` until it is a value: a call with all its
    /// arguments runs, in a loop, so a tail call runs in place.
    fn index_head(
        &self,
        mut ty: Type,
        outer: Frame,
        fuel: &mut Fuel<'_>,
        outer_memo: &mut Option<MemoKey>,
    ) -> Result<Type, Stop> {
        let mut local_memo: Option<MemoKey> = None;
        loop {
            // a rigid variable stands for what the branch being checked learned
            if let Type::Meta(_) | Type::Skolem(_) = ty {
                let resolved = self.store.resolve(&ty);
                if resolved == ty {
                    return Ok(ty);
                }
                ty = resolved;
                continue;
            }
            let Type::Index(index) = &ty else {
                break;
            };
            let Index::Apply { fun, args } = &**index else {
                break;
            };
            let Some(arity) = self.fun_arity(fun) else {
                // a body this module does not have waits for one
                return Ok(ty);
            };
            if args.len() < arity {
                return Ok(ty);
            }
            fuel.run_call(fun, outer);
            let (now, rest) = args.split_at(arity);
            if rest.is_empty() {
                match self.probe_memo(fun, now, local_memo.is_none(), fuel)? {
                    MemoProbe::Hit(value) => {
                        ty = value;
                        break;
                    }
                    MemoProbe::Miss(Some(key)) => {
                        local_memo = Some(key);
                    }
                    MemoProbe::Skip | MemoProbe::Miss(None) => {}
                }
            }
            fuel.step()?;
            let result = match self.index_call(fun, now, fuel) {
                Ok(result) => result,
                // the call waits for an unknown and stands for itself
                Err(Stop::Stuck) => return Ok(ty),
                Err(stop) => return Err(stop),
            };
            ty = rest.iter().cloned().fold(result, Type::app);
        }
        if let Some(key) = local_memo
            && let Some(key) = store_memo(key, &ty, fuel)
            && outer_memo.is_none()
        {
            *outer_memo = Some(key);
        }
        Ok(ty)
    }

    /// Number of arguments `fun` takes before it reduces, or `None` when a
    /// `type let` has no body in scope.
    pub(in crate::types) fn fun_arity(&self, fun: &Fun) -> Option<usize> {
        Some(match fun {
            Fun::Let { module, name } => self.let_body(module, name)?.params.len(),
            Fun::Closure { .. } | Fun::Builtin(Builtin::Succ) => 1,
            Fun::Thunk { .. } => 0,
            Fun::Builtin(Builtin::Cons) => 2,
            Fun::Builtin(Builtin::Row(op)) => lang::primitive_arity(*op)?,
        })
    }

    /// One call with exactly the arguments it takes.
    fn index_call(&self, fun: &Fun, args: &[Type], fuel: &mut Fuel<'_>) -> Result<Type, Stop> {
        #[cfg(not(target_arch = "wasm32"))]
        let pushed = fuel.diag.is_some() && matches!(fun, Fun::Let { .. });
        #[cfg(not(target_arch = "wasm32"))]
        if pushed {
            self.push_diag_call(fun, args, fuel);
        }
        let result = self.index_call_body(fun, args, fuel);
        #[cfg(not(target_arch = "wasm32"))]
        if fuel.diag.is_some() {
            self.finish_diag_call(fun, args, pushed, result.is_err(), fuel);
        }
        result
    }

    fn index_call_body(&self, fun: &Fun, args: &[Type], fuel: &mut Fuel<'_>) -> Result<Type, Stop> {
        match fun {
            Fun::Let { module, name } => {
                let body = self.let_body(module, name).ok_or(Stop::Stuck)?;
                fuel.run_body(module, name, &body, *module == self.env.module);
                if fuel.trace.is_some() {
                    fuel.push_step(Step::Call {
                        module: module.clone(),
                        name: name.clone(),
                    });
                }
                let mut env = Vec::new();
                for (pat, arg) in body.params.iter().zip(args) {
                    self.index_bind(pat, arg.clone(), &mut env, fuel)?;
                }
                self.index_eval(&body.term, &env, fuel)
            }
            Fun::Closure { lam, env } => {
                let mut env = env.to_vec();
                self.index_bind(&lam.pat, args[0].clone(), &mut env, fuel)?;
                self.index_eval(&lam.body, &env, fuel)
            }
            Fun::Thunk { term, env } => self.index_eval(term, env, fuel),
            Fun::Builtin(Builtin::Succ) => {
                let inner = self.index_forced(args[0].clone(), fuel)?;
                succ(inner, fuel)
            }
            Fun::Builtin(Builtin::Cons) => {
                let tail = self.index_forced(args[1].clone(), fuel)?;
                cons(args[0].clone(), tail, fuel)
            }
            Fun::Builtin(Builtin::Row(op)) => {
                let Some(value) = self.reduce_row_function(*op, args, fuel)? else {
                    return Err(Stop::Stuck);
                };
                if fuel.trace.is_some() {
                    fuel.push_step(Step::Prim(*op, value.clone()));
                }
                Ok(value)
            }
        }
    }

    /// The value of `term`, with `env` the values of its names; what an
    /// argument computes waits for its use.
    fn index_eval(&self, term: &Term, env: &[Type], fuel: &mut Fuel<'_>) -> Result<Type, Stop> {
        fuel.check_cancelled()?;
        fuel.made(None);
        if let Some(value) = at_hand(term, env, fuel)? {
            return Ok(value);
        }
        Ok(match term {
            Term::List(items) => {
                fuel.charge_nodes(
                    u32::try_from(items.len().saturating_add(1)).unwrap_or(u32::MAX),
                )?;
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.push(suspend(item, env, fuel)?);
                }
                index(Index::List(out))
            }
            Term::Tuple(items) => {
                fuel.charge_nodes(
                    u32::try_from(items.len().saturating_add(1)).unwrap_or(u32::MAX),
                )?;
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.push(suspend(item, env, fuel)?);
                }
                Type::Tuple(out)
            }
            Term::App(f, arg) => {
                let f = self.index_eval(f, env, fuel)?;
                let arg = suspend(arg, env, fuel)?;
                fuel.charge_nodes(1)?;
                fuel.made(Some(term));
                Type::app(f, arg)
            }
            Term::If(condition, yes, no) => {
                let condition = self.index_eval(condition, env, fuel)?;
                let forced = self.index_forced(condition, fuel)?;
                let taken = truth(&forced).ok_or_else(|| fuel.stuck(forced))?;
                if fuel.trace.is_some() {
                    fuel.push_step(Step::Branch(taken));
                }
                #[cfg(not(target_arch = "wasm32"))]
                self.record_branch(
                    term,
                    usize::from(!taken),
                    if taken {
                        "selected the `then` branch"
                    } else {
                        "selected the `else` branch"
                    },
                    fuel,
                );
                self.index_eval(if taken { yes } else { no }, env, fuel)?
            }
            Term::Match(subject, arms) => {
                let mut subject = self.index_eval(subject, env, fuel)?;
                let mut forced = false;
                for (i, (pat, body)) in arms.iter().enumerate() {
                    // computed once, by the first arm that takes it apart:
                    // each later arm would compute it again
                    if !forced && matches!(pat, Pat::Con(..)) {
                        subject = self.index_forced(subject, fuel)?;
                        forced = true;
                    }
                    let mut bound = env.to_vec();
                    match self.index_matches(pat, subject.clone(), &mut bound, fuel)? {
                        Matched::Yes => {
                            if fuel.trace.is_some() {
                                fuel.push_step(Step::Arm(i));
                            }
                            #[cfg(not(target_arch = "wasm32"))]
                            self.record_branch(term, i, "selected this `match` arm", fuel);
                            return self.index_eval(body, &bound, fuel);
                        }
                        Matched::Apart => {}
                        Matched::Unknown => return Err(Stop::Stuck),
                    }
                }
                return Err(Stop::Domain("no arm of the `match` matches".to_owned()));
            }
            Term::Local(pat, value, rest) => {
                let mut bound = env.to_vec();
                let value = suspend(value, env, fuel)?;
                self.index_bind(pat, value, &mut bound, fuel)?;
                self.index_eval(rest, &bound, fuel)?
            }
            Term::Op(op, a, b, kind) => {
                let value = self.index_op(*op, a, b, kind, env, fuel)?;
                if fuel.trace.is_some() {
                    fuel.push_step(Step::Op(*op, value.clone()));
                }
                value
            }
            // the forms `at_hand` takes
            _ => unreachable!("a value at hand"),
        })
    }
}

fn index(index: Index) -> Type {
    Type::Index(Box::new(index))
}

fn applied(fun: Fun) -> Type {
    index(Index::Apply {
        fun,
        args: Vec::new(),
    })
}

/// The value of a term that computes nothing: a name, a literal, a type
/// or a function.
fn at_hand(term: &Term, env: &[Type], fuel: &mut Fuel<'_>) -> Result<Option<Type>, Stop> {
    // a name no binder holds, as a forged interface may give, stays unknown
    let local = |i: &u32| {
        let at = env.len().checked_sub(1 + *i as usize);
        at.map_or(Type::Error, |k| env[k].clone())
    };
    let value = match term {
        Term::Var(i) => local(i),
        Term::Let { module, name } => {
            fuel.charge_nodes(1)?;
            applied(Fun::Let {
                module: module.clone(),
                name: name.clone(),
            })
        }
        Term::Builtin(builtin) => {
            fuel.charge_nodes(1)?;
            applied(Fun::Builtin(*builtin))
        }
        Term::Ty(ty, names) if names.is_empty() => {
            fuel.charge_nodes(1)?;
            ty.clone()
        }
        Term::Ty(ty, names) => {
            fuel.charge_nodes(u32::try_from(names.len().saturating_add(1)).unwrap_or(u32::MAX))?;
            let subst: Vec<(String, Type)> = names
                .iter()
                .map(|(name, i)| (name.clone(), local(i)))
                .collect();
            ty.substitute(&subst)
        }
        Term::Lit(Lit::Int(n)) => {
            let n = fuel.check_int_bits(*n)?;
            fuel.charge_nodes(1)?;
            index(Index::Int(n))
        }
        Term::Lit(Lit::Char(c)) => {
            fuel.charge_nodes(1)?;
            index(Index::Char(*c))
        }
        Term::Lit(Lit::Symbol(s)) => {
            fuel.charge_nodes(1)?;
            Type::Symbol(s.clone())
        }
        Term::Lam(lam) => {
            fuel.charge_nodes(1)?;
            applied(Fun::Closure {
                env: env::prune_env(&lam.body, lam.pat.binds(), env),
                lam: lam.clone(),
            })
        }
        _ => return Ok(None),
    };
    Ok(Some(value))
}

/// What `term` computes, when it is needed.
fn suspend(term: &Term, env: &[Type], fuel: &mut Fuel<'_>) -> Result<Type, Stop> {
    if let Some(value) = at_hand(term, env, fuel)? {
        return Ok(value);
    }
    fuel.charge_nodes(1)?;
    Ok(applied(Fun::Thunk {
        env: env::prune_env(term, 0, env),
        term: Arc::new(term.clone()),
    }))
}

fn succ(n: Type, fuel: &mut Fuel<'_>) -> Result<Type, Stop> {
    Ok(match n {
        Type::Index(i) if matches!(*i, Index::Int(_)) => {
            let Index::Int(n) = *i else {
                unreachable!("a number")
            };
            let next = n
                .checked_add(1)
                .ok_or_else(|| ops::too_large(&format!("Succ {n}")))?;
            let next = fuel.check_int_bits(next)?;
            fuel.charge_nodes(1)?;
            index(Index::Int(next))
        }
        other => {
            fuel.charge_nodes(1)?;
            index(Index::Succ(Box::new(other)))
        }
    })
}

fn cons(head: Type, tail: Type, fuel: &mut Fuel<'_>) -> Result<Type, Stop> {
    fuel.charge_nodes(1)?;
    Ok(match tail {
        Type::Index(i) if matches!(*i, Index::List(_)) => {
            let Index::List(mut items) = *i else {
                unreachable!("a list")
            };
            items.insert(0, head);
            index(Index::List(items))
        }
        other => index(Index::Cons(Box::new(head), Box::new(other))),
    })
}

/// A value that waits for an unknown: a variable, a call that cannot run
/// yet, or an application of one of them.
pub(in crate::types) fn is_neutral(value: &Type) -> bool {
    match value {
        Type::Var(_) | Type::Meta(_) | Type::Skolem(_) | Type::Error => true,
        Type::Index(i) => matches!(
            &**i,
            Index::Apply {
                fun: Fun::Let { .. } | Fun::Thunk { .. } | Fun::Builtin(Builtin::Row(_)),
                ..
            }
        ),
        Type::App { head, .. } => is_neutral(head),
        _ => false,
    }
}

/// Whether a normal form is data `==` can compare: nothing in it waits.
fn is_data(value: &Type) -> bool {
    !value.contains(&mut |t| {
        is_neutral(t) || matches!(t, Type::Index(i) if matches!(**i, Index::Apply { .. }))
    })
}

mod ops;
