//! Higher-order type-level reduction in the model (`docs/formal/type-level.md`).
//!
//! Call arguments, tuple elements, list elements, and local `let` bindings are
//! suspended (`Fun::Thunk`) unless already values at hand, so unselected
//! branches and unused parameters are never evaluated. `match` evaluates its
//! scrutinee once on the first constructor/data pattern and tries arms in
//! source order under three-valued matching (`Yes`, `Apart`, `Unknown`).
//! Distinct stops separate waiting neutrals (`Stop::Stuck`) from domain
//! errors (`Stop::Domain`), step/depth exhaustion (`Stop::Budget`), and 128-bit
//! or symbol-size limits (`Stop::Limit`).

use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use flick_core::types as fc;

use super::conversion::Step;
use super::matching::{Matched, is_data, is_neutral, needs_force};
use super::{Body, Expr, Fun, Pat, Stop, prims, row_var, substitute};
use crate::check::map_type_children;
use crate::syntax::{Name, Path};
use crate::translate::types::index::{GAP, INDEX};
use crate::types::{Row, Type};

/// Default step budget of one reduction (`docs/formal/type-level.md`).
pub const STEPS: u32 = 100_000;
/// Default non-tail forcing depth budget.
pub const DEPTH: u32 = 500;

pub(crate) struct Reducer<'a> {
    bodies: &'a HashMap<Path, Body>,
    pub(super) resolve: &'a dyn Fn(&Type) -> Type,
    steps: Cell<u32>,
    depth: Cell<u32>,
    max_depth: u32,
    trace: Option<RefCell<Vec<Step>>>,
}

impl<'a> Reducer<'a> {
    pub(crate) fn new(bodies: &'a HashMap<Path, Body>, resolve: &'a dyn Fn(&Type) -> Type) -> Self {
        Self::with_budget(bodies, resolve, STEPS, DEPTH, false)
    }

    pub(crate) fn with_budget(
        bodies: &'a HashMap<Path, Body>,
        resolve: &'a dyn Fn(&Type) -> Type,
        steps: u32,
        max_depth: u32,
        traced: bool,
    ) -> Self {
        Reducer {
            bodies,
            resolve,
            steps: Cell::new(steps),
            depth: Cell::new(0),
            max_depth,
            trace: traced.then(|| RefCell::new(Vec::new())),
        }
    }

    pub(crate) fn take_trace(&self) -> Vec<Step> {
        self.trace
            .as_ref()
            .map_or_else(Vec::new, |t| t.borrow_mut().drain(..).collect())
    }

    fn note(&self, step: impl FnOnce() -> Step) {
        if let Some(trace) = &self.trace {
            trace.borrow_mut().push(step());
        }
    }

    fn spend(&self) -> Result<(), Stop> {
        let next = self.steps.get().checked_sub(1).ok_or(Stop::Budget)?;
        self.steps.set(next);
        Ok(())
    }

    /// Reduces `t` at its head until it is a value or a waiting neutral call.
    pub(crate) fn head(&self, t: &Type) -> Result<Type, Stop> {
        let mut t = (self.resolve)(t);
        loop {
            if let Type::App(h, a) = &t {
                let h = self.force(h)?;
                if matches!(h, Type::Stuck(..)) {
                    t = Type::app(h, (**a).clone());
                    continue;
                }
            }
            let Type::Stuck(fun, args) = &t else {
                return Ok(t);
            };
            let arity = match fun {
                Fun::Named(path) => match self.bodies.get(path) {
                    Some(body) => body.params.len(),
                    None => match prims::primitive_by_path(path) {
                        Some(op) => fc::lang::primitive_arity(op).ok_or_else(|| {
                            Stop::Domain(format!(
                                "`{}` is not a type-level primitive",
                                fc::lang::item(op).label
                            ))
                        })?,
                        None => return Ok(t),
                    },
                },
                Fun::Closure(..) | Fun::Builtin(fc::Builtin::Succ) => 1,
                Fun::Thunk(..) => 0,
                Fun::Builtin(fc::Builtin::Cons) => 2,
                Fun::Builtin(fc::Builtin::Row(op)) => {
                    fc::lang::primitive_arity(*op).ok_or_else(|| {
                        Stop::Domain(format!(
                            "`{}` is not a type-level primitive",
                            fc::lang::item(*op).label
                        ))
                    })?
                }
            };
            if args.len() < arity {
                return Ok(t);
            }
            self.spend()?;
            let (now, rest) = args.split_at(arity);
            let value = match self.call(fun, now) {
                Ok(value) => value,
                Err(Stop::Stuck) => return Ok(t),
                Err(stop) => return Err(stop),
            };
            t = (self.resolve)(&rest.iter().cloned().fold(value, Type::app));
        }
    }

    /// Normalizes `t` at its head and recursively in every non-waiting child.
    pub(crate) fn normal(&self, t: &Type) -> Result<Type, Stop> {
        self.depth.set(self.depth.get() + 1);
        let res = self.normal_parts(t);
        self.depth.set(self.depth.get() - 1);
        res
    }

    fn normal_parts(&self, t: &Type) -> Result<Type, Stop> {
        if self.depth.get() > self.max_depth {
            return Err(Stop::Budget);
        }
        let head = self.force(t)?;
        // A waiting call or unsaturated function/closure keeps its arguments
        // and environment unevaluated until selected.
        if matches!(head, Type::Stuck(..)) {
            return Ok(head);
        }
        if let Type::App(h, inner) = &head
            && **h == Type::con(INDEX, "Succ")
        {
            let inner = self.normal(inner)?;
            return prims::succ(inner);
        }
        let stop: RefCell<Option<Stop>> = RefCell::new(None);
        let mapped = map_type_children(
            &head,
            &|child| {
                if stop.borrow().is_some() {
                    return child.clone();
                }
                match self.normal(child) {
                    Ok(norm) => norm,
                    Err(e) => {
                        *stop.borrow_mut() = Some(e);
                        child.clone()
                    }
                }
            },
            &Path::clone,
        );
        match stop.into_inner() {
            Some(err) => Err(err),
            None => Ok(mapped),
        }
    }

    /// Normalizes `t` and unfolds head aliases until stable.
    pub(crate) fn normal_unfolded(&self, t: &Type) -> Result<Type, Stop> {
        let mut ty = self.normal(t)?;
        loop {
            let expanded = (self.resolve)(&ty);
            if expanded == ty {
                return Ok(ty);
            }
            self.spend()?;
            ty = self.normal(&expanded)?;
        }
    }

    fn call(&self, fun: &Fun, args: &[Type]) -> Result<Type, Stop> {
        match fun {
            Fun::Named(path) => {
                if let Some(body) = self.bodies.get(path) {
                    self.note(|| Step::Call(path.clone()));
                    let mut env = Vec::new();
                    for (pat, arg) in body.params.iter().zip(args) {
                        self.bind(pat, arg, &mut env)?;
                    }
                    self.eval(&body.expr, &env)
                } else {
                    let op = prims::primitive_by_path(path).ok_or(Stop::Stuck)?;
                    let mut norm = |x: &Type| self.normal_unfolded(x);
                    let value = prims::primitive(op, args, &mut norm)?;
                    self.note(|| Step::Prim(op, value.clone()));
                    Ok(value)
                }
            }
            Fun::Closure(lam, env) => {
                let mut env = env.to_vec();
                self.bind(&lam.pat, &args[0], &mut env)?;
                self.eval(&lam.body, &env)
            }
            Fun::Thunk(expr, env) => self.eval(expr, env),
            Fun::Builtin(fc::Builtin::Succ) => {
                let n = self.force(&args[0])?;
                prims::succ(n)
            }
            Fun::Builtin(fc::Builtin::Cons) => {
                let tail = self.force(&args[1])?;
                Ok(prims::cons(args[0].clone(), tail))
            }
            Fun::Builtin(fc::Builtin::Row(op)) => {
                let mut norm = |x: &Type| self.normal_unfolded(x);
                let value = prims::primitive(*op, args, &mut norm)?;
                self.note(|| Step::Prim(*op, value.clone()));
                Ok(value)
            }
        }
    }

    fn bind(&self, pat: &Pat, value: &Type, env: &mut Vec<Type>) -> Result<(), Stop> {
        match self.matches(pat, value, env)? {
            Matched::Yes => Ok(()),
            Matched::Apart => Err(Stop::Domain(
                "an irrefutable pattern did not match its index".to_owned(),
            )),
            Matched::Unknown => Err(Stop::Stuck),
        }
    }

    fn eval(&self, e: &Expr, env: &[Type]) -> Result<Type, Stop> {
        if let Some(value) = at_hand(e, env) {
            return Ok(value);
        }
        Ok(match e {
            Expr::Ty(t, names) => {
                let mut map = Vec::with_capacity(names.len());
                for (n, i) in names {
                    map.push((n.clone(), self.row_value(t, n, local(env, *i))?));
                }
                substitute(t, &map)
            }
            Expr::App(f, a) => {
                let f = self.eval(f, env)?;
                Type::app(f, suspend(a, env))
            }
            Expr::Local(pat, value, rest) => {
                let mut bound = env.to_vec();
                self.bind(pat, &suspend(value, env), &mut bound)?;
                self.eval(rest, &bound)?
            }
            Expr::If(condition, yes, no) => {
                let condition = self.force(&self.eval(condition, env)?)?;
                let taken = match &condition {
                    Type::Con(p) if &*p.name == "Yes" => true,
                    Type::Con(p) if &*p.name == "No" => false,
                    _ => return Err(Stop::Stuck),
                };
                self.note(|| Step::Branch(taken));
                self.eval(if taken { yes } else { no }, env)?
            }
            Expr::Match(subject, arms) => {
                let mut subject = self.eval(subject, env)?;
                let mut forced = false;
                for (i, (pat, body)) in arms.iter().enumerate() {
                    if !forced && needs_force(pat) {
                        subject = self.force(&subject)?;
                        forced = true;
                    }
                    let mut bound = env.to_vec();
                    match self.matches(pat, &subject, &mut bound)? {
                        Matched::Yes => {
                            self.note(|| Step::Arm(i));
                            return self.eval(body, &bound);
                        }
                        Matched::Apart => {}
                        Matched::Unknown => return Err(Stop::Stuck),
                    }
                }
                return Err(Stop::Domain("no arm of the `match` matches".to_owned()));
            }
            Expr::Tuple(items) => Type::Tuple(items.iter().map(|i| suspend(i, env)).collect()),
            Expr::List(items) => items
                .iter()
                .rev()
                .fold(Type::con(INDEX, "Nil"), |tail, head| {
                    prims::cons(suspend(head, env), tail)
                }),
            Expr::Op(op, a, b, kind) => {
                let value = self.op(*op, a, b, kind, env)?;
                self.note(|| Step::Op(*op, value.clone()));
                value
            }
            Expr::Eff(r, e, a) => {
                let r = self.row(&self.eval(r, env)?)?;
                let e = self.row(&self.eval(e, env)?)?;
                Type::Eff(r, e, Rc::new(suspend(a, env)))
            }
            Expr::Union(a, b) => {
                let a = self.row(&self.eval(a, env)?)?;
                let b = self.row(&self.eval(b, env)?)?;
                Type::Errors(
                    a.sum(&b)
                        .ok_or_else(|| Stop::Domain("conflicting row arguments".to_owned()))?,
                )
            }
            Expr::Without(inner, gone) => {
                let inner = self.row(&self.eval(inner, env)?)?;
                let mut out = Row::none();
                out.add_less(&inner, gone);
                Type::Errors(out)
            }
            Expr::Var(_) | Expr::Let(_) | Expr::Builtin(_) | Expr::Lam(_) => {
                unreachable!("handled by at_hand")
            }
        })
    }

    fn op(&self, op: fc::Op, a: &Expr, b: &Expr, kind: &str, env: &[Type]) -> Result<Type, Stop> {
        let truth = |yes: bool| Type::con(kind, if yes { "Yes" } else { "No" });
        let truth_of = |t: &Type| match t {
            Type::Con(p) if &*p.name == "Yes" => Ok(true),
            Type::Con(p) if &*p.name == "No" => Ok(false),
            _ => Err(Stop::Stuck),
        };
        let a = self.force(&self.eval(a, env)?)?;
        if matches!(op, fc::Op::And | fc::Op::Or) {
            return if truth_of(&a)? == (op == fc::Op::Or) {
                Ok(a)
            } else {
                self.eval(b, env)
            };
        }
        let b = self.force(&self.eval(b, env)?)?;
        if matches!(op, fc::Op::Eq | fc::Op::Ne) {
            let (a, b) = (self.normal(&a)?, self.normal(&b)?);
            if !is_data(&a) || !is_data(&b) {
                return Err(Stop::Stuck);
            }
            return Ok(truth((a == b) == (op == fc::Op::Eq)));
        }
        let (Some(x), Some(y)) = (prims::number(&a), prims::number(&b)) else {
            return Err(Stop::Stuck);
        };
        Ok(match op {
            fc::Op::Lt => truth(x < y),
            fc::Op::Le => truth(x <= y),
            fc::Op::Gt => truth(x > y),
            fc::Op::Ge => truth(x >= y),
            _ => prims::constant(&prims::arithmetic(op, &x, &y, kind == "Nat")?),
        })
    }

    fn row(&self, value: &Type) -> Result<Row, Stop> {
        match self.force(value)? {
            Type::Errors(row) => Ok(row),
            Type::Var(v) => {
                let mut row = Row::default();
                row.add_var(&v, &BTreeSet::new());
                Ok(row)
            }
            other if is_neutral(&other) => Err(Stop::Stuck),
            other => Err(Stop::Domain(format!("expected a row, found `{other}`"))),
        }
    }

    fn row_value(&self, t: &Type, n: &Name, value: Type) -> Result<Type, Stop> {
        if matches!(value, Type::Errors(_)) || !row_var(t, n) {
            return Ok(value);
        }
        match self.force(&value)? {
            row @ Type::Errors(_) => Ok(row),
            Type::Var(v) => {
                let mut row = Row::default();
                row.add_var(&v, &BTreeSet::new());
                Ok(Type::Errors(row))
            }
            other if is_neutral(&other) => Err(Stop::Stuck),
            other => Err(Stop::Domain(format!("expected a row, found `{other}`"))),
        }
    }

    pub(crate) fn force(&self, t: &Type) -> Result<Type, Stop> {
        self.nested(|| self.head(t))
    }

    /// `step` one frame deeper.
    pub(super) fn nested<T>(&self, step: impl FnOnce() -> Result<T, Stop>) -> Result<T, Stop> {
        let next = self.depth.get() + 1;
        if next > self.max_depth {
            return Err(Stop::Budget);
        }
        self.depth.set(next);
        let res = step();
        self.depth.set(next - 1);
        res
    }

    /// How deep the reduction is nested now.
    pub(super) fn level(&self) -> u32 {
        self.depth.get()
    }
}

fn local(env: &[Type], i: u32) -> Type {
    env.len()
        .checked_sub(1 + i as usize)
        .map_or_else(|| Type::con(GAP, "unbound index local"), |k| env[k].clone())
}

fn at_hand(e: &Expr, env: &[Type]) -> Option<Type> {
    Some(match e {
        Expr::Var(i) => local(env, *i),
        Expr::Let(path) => Type::Stuck(Fun::Named(path.clone()), Rc::from([])),
        Expr::Builtin(b) => Type::Stuck(Fun::Builtin(*b), Rc::from([])),
        Expr::Lam(lam) => Type::Stuck(Fun::Closure(lam.clone(), Rc::from(env)), Rc::from([])),
        Expr::Ty(t, names) if names.is_empty() => t.clone(),
        Expr::Ty(t, names) if !names.iter().any(|(n, _)| row_var(t, n)) => {
            let map: Vec<(Name, Type)> = names
                .iter()
                .map(|(n, i)| (n.clone(), local(env, *i)))
                .collect();
            substitute(t, &map)
        }
        _ => return None,
    })
}

/// Suspends `e` as a thunk unless it is already a value at hand.
pub(crate) fn suspend(e: &Expr, env: &[Type]) -> Type {
    at_hand(e, env)
        .unwrap_or_else(|| Type::Stuck(Fun::Thunk(Rc::new(e.clone()), Rc::from(env)), Rc::from([])))
}
