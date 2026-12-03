//! Reducing type-level computations. A value is a `Type`. The argument of a
//! call stays an unevaluated thunk until the body needs it, so an argument
//! no branch selects costs nothing. A match tries its arms in order: the
//! first that matches is taken, one that cannot match is skipped, and one
//! that cannot be decided yet leaves the call waiting, as a value of its
//! own, for what it needs to be known. A call in tail position continues the
//! loop of its caller, so a long recursion takes steps, not stack.

use std::sync::Arc;

use crate::types::Checker;
use crate::types::ty::{Body, Builtin, Ctor, Fun, Index, Lit, Op, Pat, Term, Type};

/// The steps one reduction may take before it reports its budget.
// shortcut: fixed budgets; #1377 measures and makes them configurable
pub(super) const STEPS: u32 = 100_000;
/// How deeply evaluation may nest outside tail position.
const DEPTH: u32 = 500;

/// Why a reduction gave no value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::types) enum Stop {
    /// It ran out of steps or depth.
    Budget,
    /// A primitive was applied outside its domain.
    Domain(String),
    /// It needs a value that is not known yet; a call catches this and
    /// stands for itself.
    Stuck,
}

/// What reducing may still spend.
pub(in crate::types) struct Fuel {
    steps: u32,
    depth: u32,
}

impl Fuel {
    pub(in crate::types) fn new(steps: u32) -> Self {
        Fuel { steps, depth: 0 }
    }

    fn step(&mut self) -> Result<(), Stop> {
        self.steps = self.steps.checked_sub(1).ok_or(Stop::Budget)?;
        Ok(())
    }
}

/// Whether a pattern matches a value.
enum Matched {
    Yes,
    /// The value can never match it.
    Apart,
    /// The value is not known enough to tell.
    Unknown,
}

impl Checker<'_> {
    /// The body of a `type let` of this module.
    fn let_body(&self, module: &str, name: &str) -> Option<Arc<Body>> {
        (module == self.env.module)
            .then(|| self.type_lets.iter().find(|(n, _)| n == name))
            .flatten()
            .map(|(_, body)| body.clone())
    }

    /// The normal form of `ty`: reduced at its head and in every part.
    pub(in crate::types) fn normalize_index(
        &self,
        ty: &Type,
        fuel: &mut Fuel,
    ) -> Result<Type, Stop> {
        fuel.depth += 1;
        let result = self.index_normal_parts(ty, fuel);
        fuel.depth -= 1;
        result
    }

    fn index_normal_parts(&self, ty: &Type, fuel: &mut Fuel) -> Result<Type, Stop> {
        if fuel.depth > DEPTH {
            return Err(Stop::Budget);
        }
        let head = self.index_forced(ty.clone(), fuel)?;
        let mut stop = None;
        let mut part = |t: &Type| match self.normalize_index(t, fuel) {
            Ok(t) => t,
            Err(e) => {
                stop.get_or_insert(e);
                Type::Error
            }
        };
        let normal = match head {
            Type::Index(index) => match *index {
                Index::Cons(head, tail) => cons(part(&head), part(&tail)),
                Index::Succ(inner) => succ(part(&inner)),
                // a function or a call that waits keeps its arguments as
                // they are: one it never uses is never computed
                apply @ Index::Apply { .. } => Type::Index(Box::new(apply)),
                other => Type::Index(Box::new(other.map_types(&mut part))),
            },
            other => other.map_children(&mut part),
        };
        stop.map_or(Ok(normal), Err)
    }

    /// `ty` reduced at its head, nested within the depth budget.
    fn index_forced(&self, ty: Type, fuel: &mut Fuel) -> Result<Type, Stop> {
        fuel.depth += 1;
        let result = if fuel.depth > DEPTH {
            Err(Stop::Budget)
        } else {
            self.index_head(ty, fuel)
        };
        fuel.depth -= 1;
        result
    }

    /// Reduces the head of `ty` until it is a value: a call with all its
    /// arguments runs, in a loop, so a tail call runs in place.
    fn index_head(&self, mut ty: Type, fuel: &mut Fuel) -> Result<Type, Stop> {
        loop {
            if let Type::Meta(_) = ty {
                let resolved = self.store.resolve(&ty);
                if resolved == ty {
                    return Ok(ty);
                }
                ty = resolved;
                continue;
            }
            let Type::Index(index) = &ty else {
                return Ok(ty);
            };
            let Index::Apply { fun, args } = &**index else {
                return Ok(ty);
            };
            let arity = match fun {
                Fun::Let { module, name } => match self.let_body(module, name) {
                    Some(body) => body.params.len(),
                    // a body this module does not have waits for one
                    None => return Ok(ty),
                },
                Fun::Closure { .. } | Fun::Builtin(Builtin::Succ) => 1,
                Fun::Thunk { .. } => 0,
                Fun::Builtin(Builtin::Cons) => 2,
            };
            if args.len() < arity {
                return Ok(ty);
            }
            fuel.step()?;
            let (now, rest) = args.split_at(arity);
            let result = match self.index_call(fun, now, fuel) {
                Ok(result) => result,
                // the call waits for an unknown and stands for itself
                Err(Stop::Stuck) => return Ok(ty),
                Err(stop) => return Err(stop),
            };
            ty = rest.iter().cloned().fold(result, Type::app);
        }
    }

    /// One call with exactly the arguments it takes.
    fn index_call(&self, fun: &Fun, args: &[Type], fuel: &mut Fuel) -> Result<Type, Stop> {
        match fun {
            Fun::Let { module, name } => {
                let body = self.let_body(module, name).ok_or(Stop::Stuck)?;
                let mut env = Vec::new();
                for (pat, arg) in body.params.iter().zip(args) {
                    self.index_bind(pat, arg.clone(), &mut env, fuel)?;
                }
                self.index_eval(&body.term, &env, fuel)
            }
            Fun::Closure { lam, env } => {
                let mut env = env.clone();
                self.index_bind(&lam.pat, args[0].clone(), &mut env, fuel)?;
                self.index_eval(&lam.body, &env, fuel)
            }
            Fun::Thunk { term, env } => self.index_eval(term, env, fuel),
            Fun::Builtin(Builtin::Succ) => Ok(succ(self.index_forced(args[0].clone(), fuel)?)),
            Fun::Builtin(Builtin::Cons) => {
                let tail = self.index_forced(args[1].clone(), fuel)?;
                Ok(cons(args[0].clone(), tail))
            }
        }
    }

    /// Binds the names of an irrefutable pattern, or waits when the value
    /// is not known enough to take apart.
    fn index_bind(
        &self,
        pat: &Pat,
        value: Type,
        env: &mut Vec<Type>,
        fuel: &mut Fuel,
    ) -> Result<(), Stop> {
        match self.index_matches(pat, value, env, fuel)? {
            Matched::Yes => Ok(()),
            Matched::Apart => Err(Stop::Domain(
                "a pattern that matches every index did not match".to_owned(),
            )),
            Matched::Unknown => Err(Stop::Stuck),
        }
    }

    /// The value of `term`, with `env` the values of its names; what an
    /// argument computes waits for its use.
    fn index_eval(&self, term: &Term, env: &[Type], fuel: &mut Fuel) -> Result<Type, Stop> {
        if let Some(value) = at_hand(term, env) {
            return Ok(value);
        }
        Ok(match term {
            Term::List(items) => {
                index(Index::List(items.iter().map(|t| suspend(t, env)).collect()))
            }
            Term::Tuple(items) => Type::Tuple(items.iter().map(|t| suspend(t, env)).collect()),
            Term::App(f, arg) => Type::app(self.index_eval(f, env, fuel)?, suspend(arg, env)),
            Term::If(condition, yes, no) => {
                let condition = self.index_eval(condition, env, fuel)?;
                match truth(&self.index_forced(condition, fuel)?) {
                    Some(true) => self.index_eval(yes, env, fuel)?,
                    Some(false) => self.index_eval(no, env, fuel)?,
                    None => return Err(Stop::Stuck),
                }
            }
            Term::Match(subject, arms) => {
                let subject = self.index_eval(subject, env, fuel)?;
                for (pat, body) in arms {
                    let mut bound = env.to_vec();
                    match self.index_matches(pat, subject.clone(), &mut bound, fuel)? {
                        Matched::Yes => return self.index_eval(body, &bound, fuel),
                        Matched::Apart => {}
                        Matched::Unknown => return Err(Stop::Stuck),
                    }
                }
                return Err(Stop::Domain("no arm of the `match` matches".to_owned()));
            }
            Term::Local(pat, value, rest) => {
                let mut bound = env.to_vec();
                self.index_bind(pat, suspend(value, env), &mut bound, fuel)?;
                self.index_eval(rest, &bound, fuel)?
            }
            Term::Op(op, a, b, truth_module) => {
                self.index_op(*op, a, b, truth_module, env, fuel)?
            }
            // the forms `at_hand` takes
            _ => unreachable!("a value at hand"),
        })
    }

    fn index_op(
        &self,
        op: Op,
        a: &Term,
        b: &Term,
        truth_module: &str,
        env: &[Type],
        fuel: &mut Fuel,
    ) -> Result<Type, Stop> {
        let a = self.index_eval(a, env, fuel)?;
        let a = self.index_forced(a, fuel)?;
        if matches!(op, Op::And | Op::Or) {
            // `No && b` and `Yes || b` leave `b` alone
            return match (op, truth(&a)) {
                (Op::And, Some(false)) | (Op::Or, Some(true)) => Ok(a),
                (_, Some(_)) => self.index_eval(b, env, fuel),
                (_, None) => Err(Stop::Stuck),
            };
        }
        let b = self.index_eval(b, env, fuel)?;
        let b = self.index_forced(b, fuel)?;
        let answer = |yes: bool| Type::con(truth_module, if yes { "Yes" } else { "No" });
        if matches!(op, Op::Eq | Op::Ne) {
            let a = self.normalize_index(&a, fuel)?;
            let b = self.normalize_index(&b, fuel)?;
            if !is_data(&a) || !is_data(&b) {
                return Err(Stop::Stuck);
            }
            return Ok(answer((a == b) == (op == Op::Eq)));
        }
        let (Some(x), Some(y)) = (number(&a), number(&b)) else {
            return Err(Stop::Stuck);
        };
        let overflow = || {
            Stop::Domain(format!(
                "`{x} {op:?} {y}` leaves the range of a 64-bit index"
            ))
        };
        Ok(match op {
            Op::Add => index(Index::Int(x.checked_add(y).ok_or_else(overflow)?)),
            Op::Sub => index(Index::Int(x.checked_sub(y).ok_or_else(overflow)?)),
            Op::Mul => index(Index::Int(x.checked_mul(y).ok_or_else(overflow)?)),
            Op::Div | Op::Rem if y == 0 => {
                return Err(Stop::Domain(format!("`{x}` is divided by zero")));
            }
            Op::Div => index(Index::Int(x.div_euclid(y))),
            Op::Rem => index(Index::Int(x.rem_euclid(y))),
            Op::Lt => answer(x < y),
            Op::Le => answer(x <= y),
            Op::Gt => answer(x > y),
            _ => answer(x >= y),
        })
    }

    /// Whether `pat` matches `value`, binding its names in `env`.
    fn index_matches(
        &self,
        pat: &Pat,
        value: Type,
        env: &mut Vec<Type>,
        fuel: &mut Fuel,
    ) -> Result<Matched, Stop> {
        let (ctor, fields) = match pat {
            Pat::Any => return Ok(Matched::Yes),
            Pat::Var => {
                env.push(value);
                return Ok(Matched::Yes);
            }
            Pat::Or(alternatives) => {
                let mut unknown = false;
                for alt in alternatives {
                    match self.index_matches(alt, value.clone(), env, fuel)? {
                        Matched::Yes => return Ok(Matched::Yes),
                        Matched::Unknown => unknown = true,
                        Matched::Apart => {}
                    }
                }
                return Ok(if unknown {
                    Matched::Unknown
                } else {
                    Matched::Apart
                });
            }
            Pat::Con(ctor, fields) => (ctor, fields),
        };
        let mut value = self.index_forced(value, fuel)?;
        if matches!(ctor, Ctor::Type { .. }) {
            value = self.whnf(&value);
        }
        let parts = match take_apart(ctor, fields.len(), &value) {
            Taken::Parts(parts) => parts,
            Taken::Apart => return Ok(Matched::Apart),
            Taken::Unknown => return Ok(Matched::Unknown),
        };
        let mut result = Matched::Yes;
        for (field, part) in fields.iter().zip(parts) {
            match self.index_matches(field, part, env, fuel)? {
                Matched::Apart => return Ok(Matched::Apart),
                Matched::Unknown => result = Matched::Unknown,
                Matched::Yes => {}
            }
        }
        Ok(result)
    }
}

/// The fields of `value` if `ctor` built it.
fn take_apart(ctor: &Ctor, arity: usize, value: &Type) -> Taken {
    if is_neutral(value) {
        return Taken::Unknown;
    }
    let parts = |v: Vec<Type>| Taken::Parts(v);
    match (ctor, value) {
        (Ctor::Zero, Type::Index(i)) => match &**i {
            Index::Int(0) => parts(Vec::new()),
            _ => Taken::Apart,
        },
        (Ctor::Succ, Type::Index(i)) => match &**i {
            Index::Int(n) if *n > 0 => parts(vec![index(Index::Int(n - 1))]),
            Index::Succ(inner) => parts(vec![(**inner).clone()]),
            _ => Taken::Apart,
        },
        (Ctor::Nil, Type::Index(i)) => match &**i {
            Index::List(items) if items.is_empty() => parts(Vec::new()),
            _ => Taken::Apart,
        },
        (Ctor::Cons, Type::Index(i)) => match &**i {
            Index::List(items) if !items.is_empty() => parts(vec![
                items[0].clone(),
                index(Index::List(items[1..].to_vec())),
            ]),
            Index::Cons(head, tail) => parts(vec![(**head).clone(), (**tail).clone()]),
            _ => Taken::Apart,
        },
        (Ctor::Tuple(_), Type::Tuple(items)) => parts(items.clone()),
        (Ctor::Lit(lit), _) => match (lit, value) {
            (Lit::Symbol(s), Type::Symbol(v)) if s == v => parts(Vec::new()),
            (Lit::Int(n), Type::Index(i)) if **i == Index::Int(*n) => parts(Vec::new()),
            (Lit::Char(c), Type::Index(i)) if **i == Index::Char(*c) => parts(Vec::new()),
            _ => Taken::Apart,
        },
        (Ctor::Member { module, name } | Ctor::Type { module, name }, _) => {
            let (head, args) = value.spine();
            match head {
                Type::Con { module: m, name: n }
                    if m == module && n == name && args.len() == arity =>
                {
                    parts(args.into_iter().cloned().collect())
                }
                _ => Taken::Apart,
            }
        }
        _ => Taken::Apart,
    }
}

enum Taken {
    Parts(Vec<Type>),
    Apart,
    Unknown,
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
fn at_hand(term: &Term, env: &[Type]) -> Option<Type> {
    let local = |i: &u32| env[env.len() - 1 - *i as usize].clone();
    Some(match term {
        Term::Var(i) => local(i),
        Term::Let { module, name } => applied(Fun::Let {
            module: module.clone(),
            name: name.clone(),
        }),
        Term::Builtin(builtin) => applied(Fun::Builtin(*builtin)),
        Term::Ty(ty, names) if names.is_empty() => ty.clone(),
        Term::Ty(ty, names) => {
            let subst: Vec<(String, Type)> = names
                .iter()
                .map(|(name, i)| (name.clone(), local(i)))
                .collect();
            ty.substitute(&subst)
        }
        Term::Lit(Lit::Int(n)) => index(Index::Int(*n)),
        Term::Lit(Lit::Char(c)) => index(Index::Char(*c)),
        Term::Lit(Lit::Symbol(s)) => Type::Symbol(s.clone()),
        Term::Lam(lam) => applied(Fun::Closure {
            lam: lam.clone(),
            env: env.to_vec(),
        }),
        _ => return None,
    })
}

/// What `term` computes, when it is needed.
fn suspend(term: &Term, env: &[Type]) -> Type {
    at_hand(term, env).unwrap_or_else(|| {
        applied(Fun::Thunk {
            term: Arc::new(term.clone()),
            env: env.to_vec(),
        })
    })
}

fn succ(n: Type) -> Type {
    match n {
        Type::Index(i) if matches!(*i, Index::Int(_)) => {
            let Index::Int(n) = *i else {
                unreachable!("a number")
            };
            index(Index::Int(n.saturating_add(1)))
        }
        other => index(Index::Succ(Box::new(other))),
    }
}

fn cons(head: Type, tail: Type) -> Type {
    match tail {
        Type::Index(i) if matches!(*i, Index::List(_)) => {
            let Index::List(mut items) = *i else {
                unreachable!("a list")
            };
            items.insert(0, head);
            index(Index::List(items))
        }
        other => index(Index::Cons(Box::new(head), Box::new(other))),
    }
}

/// `Yes` or `No`, by the name of the member.
fn truth(value: &Type) -> Option<bool> {
    match value {
        Type::Con { name, .. } if name == "Yes" => Some(true),
        Type::Con { name, .. } if name == "No" => Some(false),
        _ => None,
    }
}

fn number(value: &Type) -> Option<i64> {
    match value {
        Type::Index(i) => match **i {
            Index::Int(n) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// A value that waits for an unknown: a variable, a call that cannot run
/// yet, or an application of one of them.
pub(in crate::types) fn is_neutral(value: &Type) -> bool {
    match value {
        Type::Var(_) | Type::Meta(_) | Type::Skolem(_) | Type::Error => true,
        Type::Index(i) => matches!(
            &**i,
            Index::Apply {
                fun: Fun::Let { .. } | Fun::Thunk { .. },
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
