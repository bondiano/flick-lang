//! The bodies of `type let`s in the model: a first-order language of names,
//! types with holes, literals, tuples and lists, arithmetic and comparison,
//! `if` on `Yes` and `No`, `match` on type constructors, members of kinds,
//! numbers, literals and tuples, and calls of `type let`s and of the
//! primitives of the core library, translated from the body flick-core
//! checked. A body with any other form, or with an argument that computes,
//! is not kept: the calls of its `type let` wait for good. [`reduce`] runs
//! the calls of a type.

mod admit;
mod prims;
mod reduce;

use std::cell::Cell;
use std::collections::HashMap;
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
pub(crate) use reduce::Reducer;

/// A body: a pattern for each parameter, then the expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Body {
    pub params: Vec<Pat>,
    pub expr: Expr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    /// A name bound around the expression: 0 is the innermost.
    Var(u32),
    /// A type whose variables named here stand for the values of those names.
    Ty(Type, Vec<(Name, u32)>),
    /// `if c then a else b`, by the member `Yes` or `No` that `c` is.
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    /// The arms are tried in order.
    Match(Box<Expr>, Vec<(Pat, Expr)>),
    /// A call of a `type let`, or with fewer arguments than it takes a
    /// partial application of it. An argument is a name, a type or an
    /// application, which a call computes when it needs it.
    Call(Path, Vec<Expr>),
    /// A type applied to arguments, as `List Int`.
    Apply(Box<Expr>, Vec<Expr>),
    Tuple(Vec<Expr>),
    /// A list, built by the rigid `Cons` and `Nil` of index data.
    List(Vec<Expr>),
    /// `a + b` of two rows, each computed before they are joined.
    Union(Box<Expr>, Box<Expr>),
    /// `Eff r e a`, its rows computed, as `Eff r (change e) a` is.
    Eff(Box<Expr>, Box<Expr>, Box<Expr>),
    /// `Succ n`: the number after `n`, or the rigid `Succ` of a variable.
    Succ(Box<Expr>),
    /// An operator, with what flick-core keeps beside it: the module of the
    /// `Truth` of a comparison, or `Nat` for arithmetic on naturals.
    Op(fc::Op, Box<Expr>, Box<Expr>, String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pat {
    Any,
    /// A name, bound to what it matches.
    Var,
    /// A type constructor or a member of a kind, applied to its fields;
    /// `Nil` and `Cons` of index data too.
    Con(Path, Vec<Pat>),
    Zero,
    /// `Succ n` of a natural number.
    Succ(Box<Pat>),
    /// A number, a character or a symbol, as the constant it is.
    Lit(Type),
    Tuple(Vec<Pat>),
    /// `Eff r e a`: its two rows and its result.
    Eff(Vec<Pat>),
}

/// The model's body of a `type let`, if each of its forms has one; `lets`
/// are the parameters each `type let` takes.
pub(crate) fn body(tr: &Types, lets: &HashMap<Path, usize>, b: &fc::Body) -> Option<Body> {
    let params = (b.params.iter())
        .map(|p| match p {
            fc::Pat::Any => Some(Pat::Any),
            fc::Pat::Var => Some(Pat::Var),
            _ => None,
        })
        .collect::<Option<_>>()?;
    Some(Body {
        params,
        expr: expr(tr, lets, &b.term)?,
    })
}

fn expr(tr: &Types, lets: &HashMap<Path, usize>, term: &fc::Term) -> Option<Expr> {
    let go = |t: &fc::Term| expr(tr, lets, t).map(Box::new);
    Some(match term {
        fc::Term::Var(i) => Expr::Var(*i),
        // a side of a union may compute a row, as `transform body + handler`
        fc::Term::Ty(fc::Type::Union(a, b), names) => {
            let side = |t: &fc::Type| expr(tr, lets, &fc::Term::Ty(t.clone(), names.clone()));
            Expr::Union(Box::new(side(a)?), Box::new(side(b)?))
        }
        fc::Term::Ty(ty, names) if eff_parts(ty).is_some() => {
            let side = |t: &fc::Type| expr(tr, lets, &fc::Term::Ty(t.clone(), names.clone()));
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
        fc::Term::Tuple(items) => Expr::Tuple(exprs(tr, lets, items)?),
        fc::Term::List(items) => Expr::List(exprs(tr, lets, items)?),
        fc::Term::Op(op, a, b, kind) => Expr::Op(*op, go(a)?, go(b)?, kind.clone()),
        fc::Term::Match(subject, arms) => Expr::Match(
            go(subject)?,
            (arms.iter())
                .map(|(p, e)| Some((pat(tr, p)?, expr(tr, lets, e)?)))
                .collect::<Option<_>>()?,
        ),
        fc::Term::Let { .. } | fc::Term::App(..) => {
            let mut args = Vec::new();
            let mut head = term;
            while let fc::Term::App(f, a) = head {
                args.push(&**a);
                head = f;
            }
            // an argument the call may never need is never computed: only
            // the forms that compute nothing at once are kept
            let lazy = |a: &&fc::Term| {
                matches!(
                    a,
                    fc::Term::Var(_)
                        | fc::Term::Ty(..)
                        | fc::Term::Lit(_)
                        | fc::Term::Let { .. }
                        | fc::Term::App(..)
                )
            };
            let n = args.len();
            let args = (args.iter().rev())
                .map(|a| lazy(a).then(|| expr(tr, lets, a)).flatten())
                .collect::<Option<_>>()?;
            match head {
                // with fewer arguments than it takes, a partial application,
                // which applying more arguments completes
                fc::Term::Let { module, name } => {
                    let path = Path::new(module, name);
                    lets.get(&path)?;
                    Expr::Call(path, args)
                }
                // a primitive with all its arguments is a call the reducer runs
                fc::Term::Builtin(fc::Builtin::Row(op))
                    if Some(n) == fc::lang::primitive_arity(*op) =>
                {
                    let item = fc::lang::item(*op);
                    Expr::Call(Path::new(&item.module, &item.name), args)
                }
                fc::Term::Builtin(fc::Builtin::Succ) if n == 1 => {
                    Expr::Succ(Box::new(args.into_iter().next()?))
                }
                fc::Term::Builtin(fc::Builtin::Cons) if n == 2 => {
                    Expr::Apply(Box::new(Expr::Ty(rigid("Cons"), Vec::new())), args)
                }
                fc::Term::Builtin(_) => return None,
                // `Eff r e a` applied in a body is the model's own form
                fc::Term::Ty(fc::Type::Con { module, name }, _)
                    if n == 3 && fc::lang::is(Lang::Eff, module, name) =>
                {
                    let [r, e, a]: [Expr; 3] = args.try_into().ok()?;
                    Expr::Eff(Box::new(r), Box::new(e), Box::new(a))
                }
                head => Expr::Apply(go(head)?, args),
            }
        }
        _ => return None,
    })
}

/// The rows and result of `Eff r e a` written with a row the model computes:
/// one of a call or of an application of a variable.
fn eff_parts(ty: &fc::Type) -> Option<[&fc::Type; 3]> {
    let (head, args) = ty.spine();
    let fc::Type::Con { module, name } = head else {
        return None;
    };
    let [r, e, a] = args[..] else { return None };
    let computes = |t: &fc::Type| matches!(t, fc::Type::App { .. } | fc::Type::Index(_));
    (fc::lang::is(Lang::Eff, module, name) && (computes(r) || computes(e))).then_some([r, e, a])
}

fn exprs(tr: &Types, lets: &HashMap<Path, usize>, items: &[fc::Term]) -> Option<Vec<Expr>> {
    items.iter().map(|t| expr(tr, lets, t)).collect()
}

/// The constant a literal is in the model.
fn literal(lit: &fc::Lit) -> Type {
    match lit {
        fc::Lit::Int(n) => number(*n),
        fc::Lit::Char(c) => Types::char(*c),
        fc::Lit::Symbol(s) => Types::symbol(s),
    }
}

fn rigid(name: &str) -> Type {
    Type::con(INDEX, name)
}

fn pat(tr: &Types, p: &fc::Pat) -> Option<Pat> {
    let fields_of = |fields: &[fc::Pat]| fields.iter().map(|f| pat(tr, f)).collect::<Option<_>>();
    let (module, name, fields) = match p {
        fc::Pat::Any => return Some(Pat::Any),
        fc::Pat::Var => return Some(Pat::Var),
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
        _ => return None,
    };
    // `Eff r e a` is a form of the model's own, which takes its rows apart
    if fc::lang::is(Lang::Eff, module, name) && fields.len() == 3 {
        return Some(Pat::Eff(fields_of(fields)?));
    }
    // the constructor as the model has it: a form of the core, as `Ref a`,
    // is no nominal type applied to its fields
    let holes: Vec<String> = (0..fields.len()).map(|i| format!("${i}")).collect();
    let written = (holes.iter()).fold(fc::Type::con(module, name), |h, v| {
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
    let fields = fields.iter().map(|f| pat(tr, f)).collect::<Option<_>>()?;
    Some(Pat::Con(path, fields))
}

/// `t[x̄ := τ̄]`; a row or a set of captures as a value stands for what
/// a variable of its kind stands for.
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
        Type::Errors(r) | Type::Impl(r) | Type::Tag(r) | Type::Env(r) => vec![r],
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

/// `t` with each call of a `type let` in it reduced by the bodies of
/// `decls`, as far as they go.
pub fn reduce(decls: &Decls, t: &Type) -> Type {
    Reducer::new(&decls.type_lets, &Type::clone).normal(t)
}

/// `f a`: an argument of a call that waits is one more argument of it.
pub(crate) fn apply(f: Type, a: Type) -> Type {
    match f {
        Type::Stuck(fun, args) => {
            Type::Stuck(fun, args.iter().cloned().chain([a]).collect::<Rc<[Type]>>())
        }
        f => Type::app(f, a),
    }
}
