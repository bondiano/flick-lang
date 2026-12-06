//! The kernel's own reduction of type-level calls. It is written apart from
//! the checker's evaluator (`types/type_let/eval.rs`), and it keeps the same
//! semantics. Arguments wait until a body uses them. A `match` tries its
//! arms in order and computes its subject once. A tail call runs in place.
//! Each call, arm, branch, operation and primitive is noted as a [`Step`],
//! in the order the reduction takes it. A body comes only from the
//! equations the kernel was given.

use std::collections::HashMap;

use flick_ir::Lang;

use super::Step;
use super::values::{
    at_hand, cons, index, is_data, is_neutral, number, succ, suspend, take_apart, truth,
};
use crate::source::FileId;
use crate::types::lang;
use crate::types::{Body, Builtin, Ctor, Fun, Index, Op, Pat, Term, Type};

const STEPS: u32 = 100_000;
const DEPTH: u32 = 500;
/// The UTF-8 bytes a computed symbol may reach.
pub(super) const MAX_SYMBOL_BYTES: usize = 1024 * 1024;

/// Why a reduction gave no value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Stop {
    Budget,
    Limit(String),
    Domain(String),
    /// It needs what is not known yet.
    Stuck,
    /// A form the kernel does not reduce.
    Outside(String),
}

enum Matched {
    Yes,
    Apart,
    Unknown,
}

pub(super) struct Kernel<'c> {
    equations: HashMap<(&'c str, &'c str), &'c Body>,
    aliases: HashMap<(&'c str, &'c str), (&'c [String], &'c Type)>,
    steps: u32,
    depth: u32,
    /// Where a renamed field is lexed as a label.
    pub(super) file: FileId,
    pub(super) trace: Vec<Step>,
}

impl<'c> Kernel<'c> {
    pub(super) fn new(
        equations: impl Iterator<Item = (&'c str, &'c str, &'c Body)>,
        aliases: impl Iterator<Item = (&'c str, &'c str, &'c [String], &'c Type)>,
        file: FileId,
    ) -> Self {
        Kernel {
            equations: equations.map(|(m, n, b)| ((m, n), b)).collect(),
            aliases: aliases.map(|(m, n, p, b)| ((m, n), (p, b))).collect(),
            steps: STEPS,
            depth: 0,
            file,
            trace: Vec::new(),
        }
    }

    fn step(&mut self) -> Result<(), Stop> {
        self.steps = self.steps.checked_sub(1).ok_or(Stop::Budget)?;
        Ok(())
    }

    /// `ty` reduced at its head and in every part.
    pub(super) fn normal(&mut self, ty: &Type) -> Result<Type, Stop> {
        self.depth += 1;
        let result = self.normal_parts(ty);
        self.depth -= 1;
        result
    }

    fn normal_parts(&mut self, ty: &Type) -> Result<Type, Stop> {
        if self.depth > DEPTH {
            return Err(Stop::Budget);
        }
        let head = self.forced(ty.clone())?;
        let mut stop = None;
        let mut part = |kernel: &mut Self, t: &Type| match kernel.normal(t) {
            Ok(t) => t,
            Err(e) => {
                stop.get_or_insert(e);
                Type::Error
            }
        };
        let normal = match head {
            Type::Index(index) => match *index {
                Index::Cons(h, t) => {
                    let h = part(self, &h);
                    let t = part(self, &t);
                    cons(h, t)
                }
                Index::Succ(inner) => {
                    let inner = part(self, &inner);
                    succ(inner).unwrap_or_else(|e| {
                        stop.get_or_insert(e);
                        Type::Error
                    })
                }
                apply @ Index::Apply { .. } => Type::Index(Box::new(apply)),
                other => Type::Index(Box::new(other.map_types(&mut |t| part(self, t)))),
            },
            other => other.map_children(&mut |t| part(self, t)),
        };
        stop.map_or(Ok(normal), Err)
    }

    fn forced(&mut self, ty: Type) -> Result<Type, Stop> {
        self.depth += 1;
        let result = if self.depth > DEPTH {
            Err(Stop::Budget)
        } else {
            self.head(ty)
        };
        self.depth -= 1;
        result
    }

    /// Runs calls with all their arguments until the head is a value.
    fn head(&mut self, mut ty: Type) -> Result<Type, Stop> {
        loop {
            let Type::Index(index) = &ty else {
                return Ok(ty);
            };
            let Index::Apply { fun, args } = &**index else {
                return Ok(ty);
            };
            let arity = match fun {
                Fun::Let { module, name } => {
                    match self.equations.get(&(module.as_str(), name.as_str())) {
                        Some(body) => body.params.len(),
                        None => return Ok(ty),
                    }
                }
                Fun::Closure { .. } | Fun::Builtin(Builtin::Succ) => 1,
                Fun::Thunk { .. } => 0,
                Fun::Builtin(Builtin::Cons) => 2,
                Fun::Builtin(Builtin::Row(op)) => lang::primitive_arity(*op).ok_or_else(|| {
                    Stop::Outside(format!(
                        "`{}` is no operation the kernel reduces",
                        lang::item(*op).label
                    ))
                })?,
            };
            if args.len() < arity {
                return Ok(ty);
            }
            self.step()?;
            let (now, rest) = args.split_at(arity);
            let result = match self.call(fun, now) {
                Ok(result) => result,
                Err(Stop::Stuck) => return Ok(ty),
                Err(stop) => return Err(stop),
            };
            ty = rest.iter().cloned().fold(result, Type::app);
        }
    }

    fn call(&mut self, fun: &Fun, args: &[Type]) -> Result<Type, Stop> {
        match fun {
            Fun::Let { module, name } => {
                self.trace.push(Step::Call {
                    module: module.clone(),
                    name: name.clone(),
                });
                let body = self.equations[&(module.as_str(), name.as_str())];
                let mut env = Vec::new();
                for (pat, arg) in body.params.iter().zip(args) {
                    self.bind(pat, arg.clone(), &mut env)?;
                }
                self.eval(&body.term, &env)
            }
            Fun::Closure { lam, env } => {
                let mut env = env.to_vec();
                self.bind(&lam.pat, args[0].clone(), &mut env)?;
                self.eval(&lam.body, &env)
            }
            Fun::Thunk { term, env } => self.eval(term, env),
            Fun::Builtin(Builtin::Succ) => {
                let n = self.forced(args[0].clone())?;
                succ(n)
            }
            Fun::Builtin(Builtin::Cons) => {
                let tail = self.forced(args[1].clone())?;
                Ok(cons(args[0].clone(), tail))
            }
            Fun::Builtin(Builtin::Row(op)) => {
                let value = self.primitive(*op, args)?;
                self.trace.push(Step::Prim(*op, value.clone()));
                Ok(value)
            }
        }
    }

    fn bind(&mut self, pat: &Pat, value: Type, env: &mut Vec<Type>) -> Result<(), Stop> {
        match self.matches(pat, value, env)? {
            Matched::Yes => Ok(()),
            Matched::Apart => Err(Stop::Domain(
                "a pattern that matches every index did not match".to_owned(),
            )),
            Matched::Unknown => Err(Stop::Stuck),
        }
    }

    fn eval(&mut self, term: &Term, env: &[Type]) -> Result<Type, Stop> {
        if let Some(value) = at_hand(term, env) {
            return Ok(value);
        }
        Ok(match term {
            Term::List(items) => {
                index(Index::List(items.iter().map(|t| suspend(t, env)).collect()))
            }
            Term::Tuple(items) => Type::Tuple(items.iter().map(|t| suspend(t, env)).collect()),
            Term::App(f, arg) => {
                let f = self.eval(f, env)?;
                Type::app(f, suspend(arg, env))
            }
            Term::If(condition, yes, no) => {
                let condition = self.eval(condition, env)?;
                let taken = truth(&self.forced(condition)?).ok_or(Stop::Stuck)?;
                self.trace.push(Step::Branch(taken));
                self.eval(if taken { yes } else { no }, env)?
            }
            Term::Match(subject, arms) => {
                let mut subject = self.eval(subject, env)?;
                let mut forced = false;
                for (i, (pat, body)) in arms.iter().enumerate() {
                    if !forced && matches!(pat, Pat::Con(..)) {
                        subject = self.forced(subject)?;
                        forced = true;
                    }
                    let mut bound = env.to_vec();
                    match self.matches(pat, subject.clone(), &mut bound)? {
                        Matched::Yes => {
                            self.trace.push(Step::Arm(i));
                            return self.eval(body, &bound);
                        }
                        Matched::Apart => {}
                        Matched::Unknown => return Err(Stop::Stuck),
                    }
                }
                return Err(Stop::Domain("no arm of the `match` matches".to_owned()));
            }
            Term::Local(pat, value, rest) => {
                let mut bound = env.to_vec();
                self.bind(pat, suspend(value, env), &mut bound)?;
                self.eval(rest, &bound)?
            }
            Term::Op(op, a, b, kind) => {
                let value = self.op(*op, a, b, kind, env)?;
                self.trace.push(Step::Op(*op, value.clone()));
                value
            }
            _ => unreachable!("a value at hand"),
        })
    }

    fn matches(&mut self, pat: &Pat, value: Type, env: &mut Vec<Type>) -> Result<Matched, Stop> {
        let (ctor, fields) = match pat {
            Pat::Any => return Ok(Matched::Yes),
            Pat::Var => {
                env.push(value);
                return Ok(Matched::Yes);
            }
            Pat::Or(alternatives) => {
                let mut unknown = false;
                for alt in alternatives {
                    match self.matches(alt, value.clone(), env)? {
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
        let mut value = self.forced(value)?;
        if matches!(ctor, Ctor::Type { .. }) {
            value = self.unalias(value);
        }
        let Some(parts) = take_apart(ctor, fields.len(), &value) else {
            return Ok(if is_neutral(&value) {
                Matched::Unknown
            } else {
                Matched::Apart
            });
        };
        let mut result = Matched::Yes;
        for (field, part) in fields.iter().zip(parts) {
            match self.matches(field, part, env)? {
                Matched::Apart => return Ok(Matched::Apart),
                Matched::Unknown => result = Matched::Unknown,
                Matched::Yes => {}
            }
        }
        Ok(result)
    }

    /// `ty` with the transparent aliases at its head expanded.
    /// `ty` in normal form, with the aliases at its head unfolded.
    pub(super) fn unfolded(&mut self, ty: &Type) -> Result<Type, Stop> {
        let mut ty = self.normal(ty)?;
        loop {
            let expanded = self.unalias(ty.clone());
            if expanded == ty {
                return Ok(ty);
            }
            self.step()?;
            ty = self.normal(&expanded)?;
        }
    }

    pub(super) fn unalias(&self, mut ty: Type) -> Type {
        for _ in 0..64 {
            let (Type::Con { module, name }, args) = ty.spine() else {
                return ty;
            };
            let Some((params, body)) = self.aliases.get(&(module.as_str(), name.as_str())) else {
                return ty;
            };
            if args.len() < params.len() {
                return ty;
            }
            let subst: Vec<(String, Type)> = (params.iter().cloned())
                .zip(args.iter().map(|a| (*a).clone()))
                .collect();
            let rest: Vec<Type> = args[params.len()..].iter().map(|a| (*a).clone()).collect();
            ty = Type::apps(body.substitute(&subst), rest);
        }
        ty
    }

    fn op(&mut self, op: Op, a: &Term, b: &Term, kind: &str, env: &[Type]) -> Result<Type, Stop> {
        let a = self.eval(a, env)?;
        let a = self.forced(a)?;
        if matches!(op, Op::And | Op::Or) {
            return match (op, truth(&a)) {
                (Op::And, Some(false)) | (Op::Or, Some(true)) => Ok(a),
                (_, Some(_)) => self.eval(b, env),
                (_, None) => Err(Stop::Stuck),
            };
        }
        let b = self.eval(b, env)?;
        let b = self.forced(b)?;
        let answer = |yes: bool| Type::con(kind, if yes { "Yes" } else { "No" });
        if matches!(op, Op::Eq | Op::Ne) {
            let a = self.normal(&a)?;
            let b = self.normal(&b)?;
            if !is_data(&a) || !is_data(&b) {
                return Err(Stop::Stuck);
            }
            return Ok(answer((a == b) == (op == Op::Eq)));
        }
        let (Some(x), Some(y)) = (number(&a), number(&b)) else {
            return Err(Stop::Stuck);
        };
        let exact = |n: Option<i128>| {
            n.map(|n| index(Index::Int(n)))
                .ok_or_else(|| Stop::Limit(format!("`{op:?}` of {x} and {y} leaves 128 bits")))
        };
        Ok(match op {
            Op::Add => exact(x.checked_add(y))?,
            Op::Sub if kind == "Nat" && y > x => {
                return Err(Stop::Domain(format!("`{x} - {y}` is below 0 for a `Nat`")));
            }
            Op::Sub => exact(x.checked_sub(y))?,
            Op::Mul => exact(x.checked_mul(y))?,
            Op::Div | Op::Rem if y == 0 => {
                return Err(Stop::Domain(format!("`{x}` is divided by zero")));
            }
            Op::Div => exact(x.checked_div_euclid(y))?,
            Op::Rem => exact(x.checked_rem_euclid(y).or(Some(0)))?,
            Op::Lt => answer(x < y),
            Op::Le => answer(x <= y),
            Op::Gt => answer(x > y),
            _ => answer(x >= y),
        })
    }

    /// The operations of the core library on symbols; the ones on rows
    /// are in `rows`.
    pub(super) fn primitive(&mut self, op: Lang, args: &[Type]) -> Result<Type, Stop> {
        let symbol = |kernel: &mut Self, t: &Type| match kernel.unfolded(t)? {
            Type::Symbol(s) => Ok(s),
            _ => Err(Stop::Stuck),
        };
        match op {
            Lang::SymbolUncons => {
                let s = symbol(self, &args[0])?;
                let mut chars = s.chars();
                Ok(match chars.next() {
                    None => Type::lang(Lang::RowNone),
                    Some(c) => Type::app(
                        Type::lang(Lang::RowSome),
                        Type::Tuple(vec![
                            index(Index::Char(c)),
                            Type::Symbol(chars.as_str().to_owned()),
                        ]),
                    ),
                })
            }
            Lang::SymbolCons => {
                let Type::Index(c) = self.unfolded(&args[0])? else {
                    return Err(Stop::Stuck);
                };
                let Index::Char(c) = *c else {
                    return Err(Stop::Stuck);
                };
                let s = symbol(self, &args[1])?;
                joined(c.encode_utf8(&mut [0; 4]), &s, "Symbol.Cons")
            }
            Lang::SymbolAppend => match (self.unfolded(&args[0])?, self.unfolded(&args[1])?) {
                (Type::Symbol(a), Type::Symbol(b)) => joined(&a, &b, "Symbol.Append"),
                _ => Err(Stop::Stuck),
            },
            Lang::SymbolUpper
            | Lang::SymbolLower
            | Lang::SymbolCodePoint
            | Lang::SymbolSlice
            | Lang::SymbolSplit => self.text_primitive(op, args),
            _ => self.row_primitive(op, args),
        }
    }
}

/// `a` then `b`, within the size a computed symbol may reach.
fn joined(a: &str, b: &str, op: &str) -> Result<Type, Stop> {
    if a.len().saturating_add(b.len()) > MAX_SYMBOL_BYTES {
        return Err(Stop::Limit(format!(
            "{op} makes a symbol of more than {MAX_SYMBOL_BYTES} UTF-8 bytes"
        )));
    }
    Ok(Type::Symbol(format!("{a}{b}")))
}
