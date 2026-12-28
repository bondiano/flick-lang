//! Higher-order type-level computation (`type let`, `fun`, `let`, `match`, and
//! core-library primitives) in the reference model (`docs/formal/type-level.md`).
//!
//! Binders are de Bruijn indices (`0` innermost). Call arguments, tuple/list
//! items, and local `let` bindings are suspended as `Fun::Thunk` unless already
//! values at hand, and closures (`Fun::Closure`) capture their lexical value
//! environment explicitly so type substitution, meta collection, variance, and
//! region-escape checks traverse every captured variable.

mod admit;
pub mod conversion;
pub mod induction;
pub mod kinds;
mod matching;
mod prims;
mod reduce;
mod same;

use std::cell::Cell;
use std::collections::BTreeSet;
use std::fmt;
use std::rc::Rc;

use flick_core::types::{self as fc, Ctor, lang::Lang};

use crate::check::map_type_children;
use crate::check::{Inst, substitute as substitute_all};
use crate::decls::Decls;
use crate::syntax::{Name, Path};
use crate::translate::types::Types;
use crate::translate::types::index::{INDEX, number};
use crate::types::{Row, Stage, Type, Var};

pub use admit::admits;
pub use matching::Matched;
pub(crate) use matching::is_neutral;
pub(crate) use prims::text as symbol_text;
pub(crate) use reduce::Reducer;
pub use reduce::{DEPTH, STEPS};

/// Why a type-level reduction gave no value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    /// Needs an unknown variable, meta, or neutral call.
    Stuck,
    /// Primitive or pattern applied outside its domain (`FLICK-T096` / `FLICK-T082`).
    Domain(String),
    /// Step or non-tail forcing depth budget exhausted (`FLICK-T100` / `FLICK-T084`).
    Budget,
    /// Result exceeds 128-bit integer or 1 MiB symbol limits.
    Limit(String),
}

/// Callee of a type-level application or suspended computation in `Type::Stuck`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fun {
    /// A `type let` identified by `Module.Name`.
    Named(Path),
    /// A built-in index constructor (`Succ`, `Cons`) or `Row`/`Symbol` primitive.
    Builtin(fc::Builtin),
    /// A checked `fun pat -> body` closure with its captured value environment.
    Closure(Rc<Lam>, Rc<[Type]>),
    /// A suspended expression evaluated on demand in its captured environment.
    Thunk(Rc<Expr>, Rc<[Type]>),
}

impl Fun {
    /// Captured value environment of a closure or thunk; empty for named/builtin callees.
    #[must_use]
    pub fn env(&self) -> &[Type] {
        match self {
            Self::Named(_) | Self::Builtin(_) => &[],
            Self::Closure(_, env) | Self::Thunk(_, env) => env,
        }
    }

    /// Maps `f` over every type in the captured environment.
    #[must_use]
    pub fn map_env(&self, mut f: impl FnMut(&Type) -> Type) -> Self {
        match self {
            Self::Named(p) => Self::Named(p.clone()),
            Self::Builtin(b) => Self::Builtin(*b),
            Self::Closure(lam, env) => Self::Closure(lam.clone(), env.iter().map(&mut f).collect()),
            Self::Thunk(expr, env) => Self::Thunk(expr.clone(), env.iter().map(&mut f).collect()),
        }
    }

    /// Maps `on_ty` over the captured environment and `on_path` over a named callee path.
    #[must_use]
    pub fn map_env_and_path(
        &self,
        mut on_ty: impl FnMut(&Type) -> Type,
        on_path: impl FnOnce(&Path) -> Path,
    ) -> Self {
        match self {
            Self::Named(p) => Self::Named(on_path(p)),
            Self::Builtin(b) => Self::Builtin(*b),
            Self::Closure(lam, env) => {
                Self::Closure(lam.clone(), env.iter().map(&mut on_ty).collect())
            }
            Self::Thunk(expr, env) => {
                Self::Thunk(expr.clone(), env.iter().map(&mut on_ty).collect())
            }
        }
    }
}

impl fmt::Display for Fun {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Named(p) => write!(f, "{}", p.name),
            Self::Builtin(fc::Builtin::Succ) => f.write_str("Succ"),
            Self::Builtin(fc::Builtin::Cons) => f.write_str("Cons"),
            Self::Builtin(fc::Builtin::Row(op)) => f.write_str(&fc::lang::item(*op).label),
            Self::Closure(..) => f.write_str("(fun …)"),
            Self::Thunk(..) => f.write_str("(thunk …)"),
        }
    }
}

/// Checked single-parameter lambda `fun pat -> body`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lam {
    pub pat: Pat,
    pub body: Expr,
}

/// Checked `type let` body: irrefutable parameter patterns and expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Body {
    pub params: Vec<Pat>,
    pub expr: Expr,
}

/// Checked type-level expression using de Bruijn indices (`0` innermost).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Var(u32),
    Let(Path),
    Builtin(fc::Builtin),
    Ty(Type, Vec<(Name, u32)>),
    Lam(Rc<Lam>),
    App(Box<Expr>, Box<Expr>),
    Local(Pat, Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Match(Box<Expr>, Vec<(Pat, Expr)>),
    Tuple(Vec<Expr>),
    List(Vec<Expr>),
    Union(Box<Expr>, Box<Expr>),
    Without(Box<Expr>, BTreeSet<Path>),
    Eff(Box<Expr>, Box<Expr>, Box<Expr>),
    Op(fc::Op, Box<Expr>, Box<Expr>, String),
}

/// Checked type-level pattern, including irrefutable parameter/`let` patterns
/// and `Or` alternatives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pat {
    Any,
    Var,
    Or(Vec<Pat>),
    Con(Path, Vec<Pat>),
    Zero,
    Succ(Box<Pat>),
    Lit(Type),
    Tuple(Vec<Pat>),
    Eff(Vec<Pat>),
}

impl Pat {
    /// How many names the pattern binds.
    fn binds(&self) -> usize {
        match self {
            Self::Var => 1,
            Self::Succ(inner) => inner.binds(),
            Self::Con(_, fields) | Self::Tuple(fields) | Self::Eff(fields) => {
                fields.iter().map(Self::binds).sum()
            }
            Self::Any | Self::Or(_) | Self::Zero | Self::Lit(_) => 0,
        }
    }
}

/// Translates a `fc::Body` into the model's higher-order representation.
pub(crate) fn body(tr: &Types, b: &fc::Body) -> Option<Body> {
    let params = b
        .params
        .iter()
        .map(|p| pat(tr, p))
        .collect::<Option<Vec<_>>>()?;
    Some(Body {
        params,
        expr: expr(tr, &b.term)?,
    })
}

pub(crate) fn lam(tr: &Types, pat_node: &fc::Pat, body_node: &fc::Term) -> Option<Lam> {
    Some(Lam {
        pat: pat(tr, pat_node)?,
        body: expr(tr, body_node)?,
    })
}

pub(crate) fn expr(tr: &Types, term: &fc::Term) -> Option<Expr> {
    let go = |t: &fc::Term| expr(tr, t).map(Box::new);
    Some(match term {
        fc::Term::Var(i) => Expr::Var(*i),
        fc::Term::Let { module, name } => Expr::Let(Path::new(module, name)),
        fc::Term::Builtin(b) => Expr::Builtin(*b),
        fc::Term::Lam(l) => Expr::Lam(Rc::new(lam(tr, &l.pat, &l.body)?)),
        fc::Term::Local(p, val, rest) => Expr::Local(pat(tr, p)?, go(val)?, go(rest)?),
        fc::Term::Ty(fc::Type::Union(a, b), names) => {
            let side = |t: &fc::Type| expr(tr, &fc::Term::Ty(t.clone(), names.clone()));
            Expr::Union(Box::new(side(a)?), Box::new(side(b)?))
        }
        fc::Term::Ty(fc::Type::Without { row, gone }, names)
            if !matches!(**row, fc::Type::Var(_)) =>
        {
            let inner = expr(tr, &fc::Term::Ty((**row).clone(), names.clone()))?;
            let gone = gone.iter().map(|l| Path::parse(&l.to_string())).collect();
            Expr::Without(Box::new(inner), gone)
        }
        fc::Term::Ty(ty, names) if eff_parts(ty).is_some() => {
            let side = |t: &fc::Type| expr(tr, &fc::Term::Ty(t.clone(), names.clone()));
            let [r, e, a] = eff_parts(ty)?;
            Expr::Eff(Box::new(side(r)?), Box::new(side(e)?), Box::new(side(a)?))
        }
        fc::Term::Ty(ty, names) => Expr::Ty(
            tr.ty(ty),
            names
                .iter()
                .map(|(n, i)| (Name::from(n.as_str()), *i))
                .collect(),
        ),
        fc::Term::If(c, yes, no) => Expr::If(go(c)?, go(yes)?, go(no)?),
        fc::Term::Lit(lit) => Expr::Ty(literal(lit), Vec::new()),
        fc::Term::Tuple(items) => Expr::Tuple(exprs(tr, items)?),
        fc::Term::List(items) => Expr::List(exprs(tr, items)?),
        fc::Term::Op(op, a, b, kind) => Expr::Op(*op, go(a)?, go(b)?, kind.clone()),
        fc::Term::Match(subject, arms) => Expr::Match(
            go(subject)?,
            arms.iter()
                .map(|(p, e)| Some((pat(tr, p)?, expr(tr, e)?)))
                .collect::<Option<_>>()?,
        ),
        fc::Term::App(f, a) => {
            let mut spine_args = Vec::new();
            let mut head = term;
            while let fc::Term::App(fun, arg) = head {
                spine_args.push(&**arg);
                head = fun;
            }
            if spine_args.len() == 3
                && let fc::Term::Ty(fc::Type::Con { module, name }, _) = head
                && fc::lang::is(Lang::Eff, module, name)
            {
                let [a_arg, e_arg, r_arg] = spine_args[..] else {
                    return None;
                };
                return Some(Expr::Eff(go(r_arg)?, go(e_arg)?, go(a_arg)?));
            }
            Expr::App(go(f)?, go(a)?)
        }
    })
}

fn eff_parts(ty: &fc::Type) -> Option<[&fc::Type; 3]> {
    let (head, args) = ty.spine();
    let fc::Type::Con { module, name } = head else {
        return None;
    };
    let [r, e, a] = args[..] else { return None };
    let computes = |t: &fc::Type| {
        matches!(
            t,
            fc::Type::App { .. }
                | fc::Type::Index(_)
                | fc::Type::Union(..)
                | fc::Type::Without { .. }
        )
    };
    (fc::lang::is(Lang::Eff, module, name) && (computes(r) || computes(e))).then_some([r, e, a])
}

fn exprs(tr: &Types, items: &[fc::Term]) -> Option<Vec<Expr>> {
    items.iter().map(|t| expr(tr, t)).collect()
}

fn literal(lit: &fc::Lit) -> Type {
    match lit {
        fc::Lit::Int(n) => number(*n),
        fc::Lit::Char(c) => Types::char(*c),
        fc::Lit::Symbol(s) => Types::symbol(s),
    }
}

pub(crate) fn pat(tr: &Types, p: &fc::Pat) -> Option<Pat> {
    let fields_of = |fields: &[fc::Pat]| fields.iter().map(|f| pat(tr, f)).collect::<Option<_>>();
    let (module, name, fields) = match p {
        fc::Pat::Any => return Some(Pat::Any),
        fc::Pat::Var => return Some(Pat::Var),
        fc::Pat::Or(alts) => return Some(Pat::Or(fields_of(alts)?)),
        fc::Pat::Con(Ctor::Member { module, name } | Ctor::Type { module, name }, fields) => {
            (module, name, fields)
        }
        fc::Pat::Con(Ctor::Zero, _) => return Some(Pat::Zero),
        fc::Pat::Con(Ctor::Succ, fields) => {
            return Some(Pat::Succ(Box::new(pat(tr, fields.first()?)?)));
        }
        fc::Pat::Con(Ctor::Lit(lit), _) => return Some(Pat::Lit(literal(lit))),
        fc::Pat::Con(Ctor::Tuple(_), fields) => return Some(Pat::Tuple(fields_of(fields)?)),
        fc::Pat::Con(Ctor::Nil, _) => return Some(Pat::Con(Path::new(INDEX, "Nil"), Vec::new())),
        fc::Pat::Con(Ctor::Cons, fields) => {
            return Some(Pat::Con(Path::new(INDEX, "Cons"), fields_of(fields)?));
        }
        fc::Pat::Con(Ctor::Let { .. }, _) => return None,
    };
    if fc::lang::is(Lang::Eff, module, name) && fields.len() == 3 {
        return Some(Pat::Eff(fields_of(fields)?));
    }
    let holes: Vec<String> = (0..fields.len()).map(|i| format!("${i}")).collect();
    let written = holes.iter().fold(fc::Type::con(module, name), |h, v| {
        fc::Type::app(h, fc::Type::Var(v.clone()))
    });
    let path = Path::new(module, name);
    let mut model = tr.ty(&written);
    for hole in holes.iter().rev() {
        let Type::App(h, a) = model else { return None };
        if *a != Type::Var(Var::Named(hole.as_str().into())) {
            return None;
        }
        model = (*h).clone();
    }
    if model != Type::Con(path.clone()) {
        return None;
    }
    let fields = fields_of(fields)?;
    Some(Pat::Con(path, fields))
}

/// `t[x̄ := τ̄]`; a row or capture set stands for what a variable of its kind denotes.
pub fn substitute(t: &Type, map: &[(Name, Type)]) -> Type {
    let inst = |t: &Type| match t {
        Type::Errors(r) => Inst::Row(r.clone()),
        Type::Caps(c) => Inst::Caps(c.clone()),
        t => Inst::Type(t.clone()),
    };
    let map = map.iter().map(|(n, t)| (n.clone(), inst(t))).collect();
    substitute_all(t, &map)
}

/// Whether `t` holds a row with the variable `n`, where only a row fits.
pub(crate) fn row_var(t: &Type, n: &Name) -> bool {
    let named = Var::Named(n.clone());
    let rows: Vec<&Row> = match t {
        Type::Errors(r) | Type::Tag(r) | Type::Env(r) => vec![r],
        Type::Impl(ri, r) => vec![ri, r],
        Type::Eff(r, e, _) | Type::EffOf(r, e) | Type::Fun(_, Stage::Runtime(r, e), _) => {
            vec![r, e]
        }
        Type::Layer(i, e, o) => vec![i, e, o],
        _ => Vec::new(),
    };
    if rows.iter().any(|r| r.vars.contains(&named)) {
        return true;
    }
    let found = Cell::new(false);
    map_type_children(
        t,
        &|c| {
            found.set(found.get() || row_var(c, n));
            c.clone()
        },
        &Path::clone,
    );
    found.get()
}

/// Normalizes `t` using `decls`, returning any `Stop` (`Domain`, `Budget`, `Limit`).
pub fn try_reduce(decls: &Decls, t: &Type) -> Result<Type, Stop> {
    let resolve = |ty: &Type| decls.unfold_transparent(ty);
    Reducer::new(&decls.type_lets, &resolve).normal(t)
}

/// Normalizes `t` using `decls`, keeping `t` unchanged if reduction stops on an
/// error or budget limit.
#[must_use]
pub fn reduce(decls: &Decls, t: &Type) -> Type {
    try_reduce(decls, t).unwrap_or_else(|_| t.clone())
}
