//! Reducing calls of `type let`s. A call with its body and all its
//! arguments runs: a `match` tries its arms in order, takes the first that
//! matches and skips one that can never match; an arm that cannot be told
//! yet, as its value is a variable or a call that waits, leaves the whole
//! call waiting, and the call stands for itself. An argument is computed
//! only when a pattern or a condition needs it. A call in tail position
//! continues the loop of its caller, so a long recursion takes steps, not
//! stack; a reduction past its budget of steps waits too.

use std::cell::Cell;
use std::collections::HashMap;

use super::{Body, Expr, Pat, apply, substitute};
use crate::check::map_type_children;
use crate::syntax::Path;
use crate::translate::types::index::GAP;
use crate::types::Type;

/// The calls one reduction may run, as flick-core allows.
const STEPS: u32 = 100_000;
/// How deeply a reduction may need a value outside tail position.
const DEPTH: u32 = 500;

/// Why a call gives no value now.
struct Wait;

enum Matched {
    Yes,
    /// The value can never match.
    Apart,
    /// The value is not known enough to tell.
    Unknown,
}

pub(crate) struct Reducer<'a> {
    bodies: &'a HashMap<Path, Body>,
    /// The type a variable or an alias at the head of a type stands for.
    resolve: &'a dyn Fn(&Type) -> Type,
    steps: Cell<u32>,
    depth: Cell<u32>,
}

impl<'a> Reducer<'a> {
    pub(crate) fn new(bodies: &'a HashMap<Path, Body>, resolve: &'a dyn Fn(&Type) -> Type) -> Self {
        Reducer {
            bodies,
            resolve,
            steps: Cell::new(STEPS),
            depth: Cell::new(0),
        }
    }

    /// `t` reduced at its head: a call runs until it gives a type or waits.
    pub(crate) fn head(&self, t: &Type) -> Type {
        let mut t = (self.resolve)(t);
        loop {
            let Type::Stuck(fun, args) = &t else {
                return t;
            };
            let Some(body) = self.bodies.get(fun) else {
                return t;
            };
            let n = body.params.len();
            let Some(left) = self.steps.get().checked_sub(1).filter(|_| args.len() >= n) else {
                return t;
            };
            self.steps.set(left);
            match self.call(body, &args[..n]) {
                Ok(value) => t = (self.resolve)(&args[n..].iter().cloned().fold(value, apply)),
                Err(Wait) => return t,
            }
        }
    }

    /// Whether the reduction ran out of steps: what it gave may still run.
    pub(crate) fn exhausted(&self) -> bool {
        self.steps.get() == 0
    }

    /// `t` reduced in each of its parts.
    pub(crate) fn normal(&self, t: &Type) -> Type {
        let head = self.head(t);
        if self.exhausted() {
            return t.clone();
        }
        map_type_children(&head, &|x| self.normal(x), &Path::clone)
    }

    fn call(&self, body: &Body, args: &[Type]) -> Result<Type, Wait> {
        let env: Vec<Type> = (body.params.iter().zip(args))
            .filter(|(p, _)| **p == Pat::Var)
            .map(|(_, a)| a.clone())
            .collect();
        self.eval(&body.expr, &env)
    }

    /// The value of `e`; a call it ends with is left to the loop of `head`.
    fn eval(&self, e: &Expr, env: &[Type]) -> Result<Type, Wait> {
        let local = |i: &u32| env[env.len() - 1 - *i as usize].clone();
        Ok(match e {
            Expr::Var(i) => local(i),
            Expr::Ty(t, names) => {
                let map: Vec<_> = names.iter().map(|(n, i)| (n.clone(), local(i))).collect();
                substitute(t, &map)
            }
            Expr::If(condition, yes, no) => {
                let condition = self.force(&self.eval(condition, env)?)?;
                match condition {
                    Type::Con(p) if &*p.name == "Yes" => self.eval(yes, env)?,
                    Type::Con(p) if &*p.name == "No" => self.eval(no, env)?,
                    _ => return Err(Wait),
                }
            }
            Expr::Match(subject, arms) => {
                let subject = self.eval(subject, env)?;
                for (pat, body) in arms {
                    let mut bound = env.to_vec();
                    match self.matches(pat, &subject, &mut bound)? {
                        Matched::Yes => return self.eval(body, &bound),
                        Matched::Apart => {}
                        Matched::Unknown => return Err(Wait),
                    }
                }
                return Err(Wait);
            }
            Expr::Call(fun, args) => Type::Stuck(
                fun.clone(),
                args.iter()
                    .map(|a| self.eval(a, env))
                    .collect::<Result<_, _>>()?,
            ),
            Expr::Apply(head, args) => {
                let head = self.eval(head, env)?;
                (args.iter()).try_fold(head, |f, a| Ok(apply(f, self.eval(a, env)?)))?
            }
        })
    }

    /// `t` at its head, needed outside tail position.
    fn force(&self, t: &Type) -> Result<Type, Wait> {
        if self.depth.get() >= DEPTH {
            return Err(Wait);
        }
        self.depth.set(self.depth.get() + 1);
        let forced = self.head(t);
        self.depth.set(self.depth.get() - 1);
        Ok(forced)
    }

    /// Whether `pat` matches `value`, binding its names in `env`.
    fn matches(&self, pat: &Pat, value: &Type, env: &mut Vec<Type>) -> Result<Matched, Wait> {
        let (ctor, fields) = match pat {
            Pat::Any => return Ok(Matched::Yes),
            Pat::Var => {
                env.push(value.clone());
                return Ok(Matched::Yes);
            }
            Pat::Con(ctor, fields) => (ctor, fields),
        };
        let mut head = self.force(value)?;
        let mut args = Vec::new();
        while let Type::App(h, a) = head {
            args.push((*a).clone());
            head = (self.resolve)(&h);
        }
        match head {
            // a variable, a call that waits, or what the model has no form for
            Type::Var(_) | Type::Stuck(..) => return Ok(Matched::Unknown),
            Type::Con(p) if &*p.module == GAP => return Ok(Matched::Unknown),
            Type::Con(p) if p == *ctor && args.len() == fields.len() => {}
            _ => return Ok(Matched::Apart),
        }
        let mut result = Matched::Yes;
        for (field, arg) in fields.iter().zip(args.iter().rev()) {
            match self.matches(field, arg, env)? {
                Matched::Apart => return Ok(Matched::Apart),
                Matched::Unknown => result = Matched::Unknown,
                Matched::Yes => {}
            }
        }
        Ok(result)
    }
}
