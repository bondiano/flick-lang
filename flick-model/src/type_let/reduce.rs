//! Reducing calls of `type let`s. A call with its body and all its
//! arguments runs: a `match` tries its arms in order, takes the first that
//! matches and skips one that can never match; an arm that cannot be told
//! yet, as its value is a variable or a call that waits, leaves the whole
//! call waiting, and the call stands for itself. An argument is computed
//! only when a pattern or a condition needs it. A call in tail position
//! continues the loop of its caller, so a long recursion takes steps, not
//! stack; a reduction past its budget of steps waits too.

use std::cell::Cell;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use flick_core::types as fc;

use super::{Body, Expr, Pat, apply, prims, row_var, substitute};
use crate::check::map_type_children;
use crate::syntax::{Name, Path};
use crate::translate::types::index::{GAP, INDEX};
use crate::types::{Row, Type};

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
            // a function a substitution put at the head of an application
            // takes the argument, as `transform body` does
            if let Type::App(h, a) = &t {
                let h = self.head(h);
                if matches!(h, Type::Stuck(..)) {
                    t = apply(h, (**a).clone());
                    continue;
                }
            }
            let Type::Stuck(fun, args) = &t else {
                return t;
            };
            if let Some(value) = self.primitive_call(fun, args) {
                t = value;
                continue;
            }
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

    /// A primitive on symbols or rows whose arguments are known, run.
    fn primitive_call(&self, fun: &Path, args: &[Type]) -> Option<Type> {
        let args: Vec<Type> = args.iter().map(|a| self.head(a)).collect();
        let value = prims::symbol_call(fun, &args).or_else(|| prims::has_name(fun, &args))?;
        let left = self.steps.get().checked_sub(1)?;
        self.steps.set(left);
        Some(value)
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
                let mut map = Vec::new();
                for (n, i) in names {
                    map.push((n.clone(), self.row_value(t, n, local(i))?));
                }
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
            Expr::Tuple(items) => Type::Tuple(
                (items.iter())
                    .map(|i| self.eval(i, env))
                    .collect::<Result<_, _>>()?,
            ),
            Expr::List(items) => {
                let cons = |head, tail| Type::app(Type::app(Type::con(INDEX, "Cons"), head), tail);
                (items.iter().rev()).try_fold(Type::con(INDEX, "Nil"), |tail, head| {
                    Ok(cons(self.eval(head, env)?, tail))
                })?
            }
            Expr::Succ(n) => {
                let n = self.force(&self.eval(n, env)?)?;
                match prims::number(&n) {
                    Some(n) => {
                        let next = prims::arithmetic(fc::Op::Add, &n, &1.into(), true);
                        prims::constant(&next.ok_or(Wait)?)
                    }
                    None => Type::app(Type::con(INDEX, "Succ"), n),
                }
            }
            Expr::Op(op, a, b, kind) => self.op(*op, a, b, kind, env)?,
            Expr::Eff(r, e, a) => {
                let r = self.row(&self.eval(r, env)?)?;
                let e = self.row(&self.eval(e, env)?)?;
                Type::Eff(r, e, Rc::new(self.eval(a, env)?))
            }
            Expr::Union(a, b) => {
                let a = self.row(&self.eval(a, env)?)?;
                let b = self.row(&self.eval(b, env)?)?;
                // one name with two lists of arguments is no row
                Type::Errors(a.sum(&b).ok_or(Wait)?)
            }
        })
    }

    /// `a op b`: `&&` and `||` read `b` only when `a` does not decide.
    fn op(&self, op: fc::Op, a: &Expr, b: &Expr, kind: &str, env: &[Type]) -> Result<Type, Wait> {
        let truth = |yes: bool| Type::con(kind, if yes { "Yes" } else { "No" });
        let is = |t: &Type| match t {
            Type::Con(p) if &*p.name == "Yes" => Ok(true),
            Type::Con(p) if &*p.name == "No" => Ok(false),
            _ => Err(Wait),
        };
        let a = self.force(&self.eval(a, env)?)?;
        if matches!(op, fc::Op::And | fc::Op::Or) {
            return if is(&a)? == (op == fc::Op::Or) {
                Ok(a)
            } else {
                self.eval(b, env)
            };
        }
        let b = self.force(&self.eval(b, env)?)?;
        if matches!(op, fc::Op::Eq | fc::Op::Ne) {
            let (a, b) = (self.normal(&a), self.normal(&b));
            if waits(&a) || waits(&b) {
                return Err(Wait);
            }
            return Ok(truth((a == b) == (op == fc::Op::Eq)));
        }
        let (Some(x), Some(y)) = (prims::number(&a), prims::number(&b)) else {
            return Err(Wait);
        };
        Ok(match op {
            fc::Op::Lt => truth(x < y),
            fc::Op::Le => truth(x <= y),
            fc::Op::Gt => truth(x > y),
            fc::Op::Ge => truth(x >= y),
            _ => prims::constant(&prims::arithmetic(op, &x, &y, kind == "Nat").ok_or(Wait)?),
        })
    }

    /// `value` as a row: a row variable is the row of it, and a value that
    /// is no row yet makes the union wait.
    fn row(&self, value: &Type) -> Result<Row, Wait> {
        match self.force(value)? {
            Type::Errors(row) => Ok(row),
            Type::Var(v) => {
                let mut row = Row::default();
                row.add_var(&v, &BTreeSet::new());
                Ok(row)
            }
            _ => Err(Wait),
        }
    }

    /// What the name `n` of the template `t` stands for: a row where `t`
    /// holds `n` as a row variable, which a call that waits is not yet, so
    /// the template waits for it.
    fn row_value(&self, t: &Type, n: &Name, value: Type) -> Result<Type, Wait> {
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
            _ => Err(Wait),
        }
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
            Pat::Zero | Pat::Succ(_) | Pat::Lit(_) | Pat::Tuple(_) => {
                return self.matches_data(pat, value, env);
            }
            Pat::Eff(fields) => return self.matches_eff(fields, value, env),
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

    /// Whether `Eff r e a` matches `value`: an unknown may still be one, an
    /// arrow or another type never is.
    fn matches_eff(
        &self,
        fields: &[Pat],
        value: &Type,
        env: &mut Vec<Type>,
    ) -> Result<Matched, Wait> {
        let (r, e, a) = match self.force(value)? {
            Type::Var(_) | Type::Stuck(..) => return Ok(Matched::Unknown),
            Type::Con(p) if &*p.module == GAP => return Ok(Matched::Unknown),
            Type::Eff(r, e, a) => (r, e, a),
            _ => return Ok(Matched::Apart),
        };
        let parts = [Type::Errors(r), Type::Errors(e), (*a).clone()];
        let mut result = Matched::Yes;
        for (field, part) in fields.iter().zip(&parts) {
            match self.matches(field, part, env)? {
                Matched::Apart => return Ok(Matched::Apart),
                Matched::Unknown => result = Matched::Unknown,
                Matched::Yes => {}
            }
        }
        Ok(result)
    }

    /// Whether a pattern of numbers, literals or tuples matches `value`.
    fn matches_data(&self, pat: &Pat, value: &Type, env: &mut Vec<Type>) -> Result<Matched, Wait> {
        let value = self.force(value)?;
        if matches!(value, Type::Var(_) | Type::Stuck(..)) {
            return Ok(Matched::Unknown);
        }
        let succ = match &value {
            Type::App(h, n) if **h == Type::con(INDEX, "Succ") => Some((**n).clone()),
            _ => None,
        };
        let number = prims::number(&value);
        Ok(match (pat, &value) {
            (Pat::Zero, _) if number == Some(0.into()) => Matched::Yes,
            (Pat::Succ(inner), _) => match (number, succ) {
                (Some(n), _) if n > 0.into() => {
                    return self.matches(inner, &prims::constant(&(n - 1)), env);
                }
                (_, Some(n)) => return self.matches(inner, &n, env),
                _ => Matched::Apart,
            },
            // `Succ n` may be the literal, once `n` is known
            (Pat::Lit(_), _) if succ.is_some() => Matched::Unknown,
            (Pat::Lit(lit), _) if *lit == value => Matched::Yes,
            (Pat::Tuple(fields), Type::Tuple(items)) if fields.len() == items.len() => {
                let mut result = Matched::Yes;
                for (field, item) in fields.iter().zip(items.iter()) {
                    match self.matches(field, item, env)? {
                        Matched::Apart => return Ok(Matched::Apart),
                        Matched::Unknown => result = Matched::Unknown,
                        Matched::Yes => {}
                    }
                }
                result
            }
            _ => Matched::Apart,
        })
    }
}

/// Whether a normal form holds what is not known yet, so `==` cannot tell.
fn waits(t: &Type) -> bool {
    match t {
        Type::Var(_) | Type::Stuck(..) => true,
        Type::Con(p) => &*p.module == GAP,
        Type::App(h, a) => waits(h) || waits(a),
        Type::Tuple(items) => items.iter().any(waits),
        _ => false,
    }
}
