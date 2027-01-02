//! The terms of the logic and their strict extraction from checked IR: a
//! form the domain has no meaning for is refused with the reason, never
//! read as something else.

use std::cmp::Ordering;
use std::rc::Rc;

use flick_ir::{BinOp, Dict, Expr, ExprKind, Lit, Param, Pat as IrPat, Stage, Stmt};
use fln_literals::bigint_to_decimal;

use crate::source::Span;

/// A constructor: the type it builds and how many fields it takes.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Ctor {
    pub module: String,
    pub ty: String,
    pub name: String,
    pub arity: usize,
}

/// A literal, compared by its value: `0.0` is not `-0.0`, and no program can tell
/// one `NaN` from another.
#[derive(Debug, Clone, PartialEq)]
pub struct Literal(pub Lit);

impl Eq for Literal {}

impl Literal {
    /// `literal` with an integer in decimal digits, so `0x10n` is `16n`.
    pub fn of(literal: &Lit) -> Self {
        let Lit::BigInt(digits) = literal else {
            return Self(literal.clone());
        };
        let (sign, number) = match digits.strip_prefix('-') {
            Some(number) => ("-", number),
            None => ("", &**digits),
        };
        Self(Lit::BigInt(match bigint_to_decimal(number) {
            Some(zero) if zero == "0" => zero,
            Some(decimal) => format!("{sign}{decimal}"),
            None => digits.clone(),
        }))
    }

    /// Whether a pattern of this literal takes `value`, as `===` of a program
    /// compares them: `0.0` takes `-0.0`, and the two are not equal. `NaN` takes
    /// nothing.
    pub fn takes(&self, value: &Literal) -> bool {
        match (&self.0, &value.0) {
            (Lit::Float(a), Lit::Float(b)) => a.partial_cmp(b).is_some_and(Ordering::is_eq),
            (Lit::Float32(a), Lit::Float32(b)) => a.partial_cmp(b).is_some_and(Ordering::is_eq),
            _ => self == value,
        }
    }

    /// Whether a pattern of this literal takes nothing but the literal.
    pub fn is_only(&self) -> bool {
        match self.0 {
            Lit::Float(n) => n != 0.0 && !n.is_nan(),
            Lit::Float32(n) => n != 0.0 && !n.is_nan(),
            _ => true,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    Var(Rc<str>),
    Lit(Literal),
    Lam(Rc<str>, Rc<Term>),
    App(Rc<Term>, Rc<Term>),
    /// A constructor as a function of its fields.
    Con(Rc<Ctor>),
    Match(Rc<Term>, Rc<[Arm]>),
    Let(Rc<str>, Rc<Term>, Rc<Term>),
    /// A definition the statement names: unfolded once admitted.
    Def(Rc<Def>),
}

/// A definition: a top-level value, or the method of an instance by the
/// dictionary the checker resolved for the use.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Def {
    Value { module: String, name: String },
    Method { dict: Dict, name: String },
}

impl Def {
    /// How a message names it.
    pub fn shown(&self) -> String {
        match self {
            Def::Value { module, name } => format!("{module}.{name}"),
            Def::Method { name, .. } => name.clone(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm {
    pub pat: Pat,
    pub body: Term,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Pat {
    Wild,
    Bind(Rc<str>),
    Lit(Literal),
    Con(Rc<Ctor>, Vec<Pat>),
}

/// Why a form does not enter a proof, and where it is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refused {
    pub span: Span,
    pub why: String,
}

fn refuse<T>(span: Span, why: impl Into<String>) -> Result<T, Refused> {
    Err(Refused {
        span,
        why: why.into(),
    })
}

/// The module rules of a proof are written in: no source spells it.
pub const RULES: &str = "$proof";
/// The module of the proofs a later proof uses as lemmas.
pub const LEMMAS: &str = "$lemma";
/// The module of tuples: a tuple of `n` is the constructor `(,)` of `n`
/// fields of the type `Tuple`.
pub const TUPLES: &str = "$tuple";

/// The constructor of tuples of `arity` elements.
pub fn tuple(arity: usize) -> Rc<Ctor> {
    Rc::new(Ctor {
        module: TUPLES.into(),
        ty: "Tuple".into(),
        name: "(,)".into(),
        arity,
    })
}

/// The module of lists, whose type is `List`: the constructor `[]`, and `::`
/// of the first element and the rest.
pub const LISTS: &str = "$list";
/// The constructor of a list that is not empty.
pub const CONS: &str = "::";

/// The constructor `[]`.
pub fn nil() -> Rc<Ctor> {
    list_ctor("[]", 0)
}

/// The constructor of the first element and the rest of a list.
pub fn cons() -> Rc<Ctor> {
    list_ctor(CONS, 2)
}

fn list_ctor(name: &str, arity: usize) -> Rc<Ctor> {
    Rc::new(Ctor {
        module: LISTS.into(),
        ty: "List".into(),
        name: name.into(),
        arity,
    })
}

/// `items` before the list `rest`.
fn list(items: &[Expr], rest: Term) -> Result<Term, Refused> {
    let app = |f, a| Term::App(Rc::new(f), Rc::new(a));
    items.iter().rev().try_fold(rest, |rest, item| {
        Ok(app(app(Term::Con(cons()), term(item)?), rest))
    })
}

/// `e` as a term of the domain.
pub fn term(e: &Expr) -> Result<Term, Refused> {
    Ok(match &e.kind {
        ExprKind::Lit(l) => Term::Lit(Literal::of(l)),
        ExprKind::Local(name) => Term::Var(name.as_str().into()),
        ExprKind::Global { module, .. } if module == RULES => {
            return refuse(e.span, "a rule of a proof is no value of the statement");
        }
        ExprKind::Global { module, name, .. } => Term::Def(Rc::new(Def::Value {
            module: module.clone(),
            name: name.clone(),
        })),
        ExprKind::Method { dict, name, .. } => Term::Def(Rc::new(Def::Method {
            dict: dict.clone(),
            name: name.clone(),
        })),
        ExprKind::Con(c) => Term::Con(Rc::new(Ctor {
            module: c.module.clone(),
            ty: c.ty.clone(),
            name: c.name.clone(),
            arity: c.arity,
        })),
        ExprKind::App {
            func,
            arg,
            stage: Stage::Pure,
            ..
        } => Term::App(Rc::new(term(func)?), Rc::new(term(arg)?)),
        ExprKind::Lambda { params, body } => function(params, body, e.span)?,
        ExprKind::Block(stmts, result) => {
            let mut out = term(result)?;
            for stmt in stmts.iter().rev() {
                let Stmt::Let {
                    pat: IrPat::Bind(name),
                    value,
                    ..
                } = stmt
                else {
                    return refuse(e.span, "only `let name = value` is supported in a proof");
                };
                out = Term::Let(name.as_str().into(), Rc::new(term(value)?), Rc::new(out));
            }
            out
        }
        ExprKind::If(c, t, f) => {
            let arm = |b, body: &Expr| -> Result<Arm, Refused> {
                Ok(Arm {
                    pat: Pat::Lit(Literal(Lit::Bool(b))),
                    body: term(body)?,
                })
            };
            Term::Match(
                Rc::new(term(c)?),
                vec![arm(true, t)?, arm(false, f)?].into(),
            )
        }
        ExprKind::Match(scrutinee, arms) => {
            let arms = arms
                .iter()
                .map(|a| {
                    if a.guard.is_some() {
                        return refuse(a.body.span, "a guard is not supported in a proof");
                    }
                    Ok(Arm {
                        pat: pat(&a.pat, a.body.span)?,
                        body: term(&a.body)?,
                    })
                })
                .collect::<Result<Vec<_>, _>>()?;
            Term::Match(Rc::new(term(scrutinee)?), arms.into())
        }
        ExprKind::Tuple(items) => items
            .iter()
            .try_fold(Term::Con(tuple(items.len())), |f, item| {
                Ok(Term::App(Rc::new(f), Rc::new(term(item)?)))
            })?,
        ExprKind::List(items) => list(items, Term::Con(nil()))?,
        ExprKind::Binary(BinOp::ListConcat, first, rest) => {
            let ExprKind::List(items) = &first.kind else {
                return refuse(
                    first.span,
                    "only a written list stands before `++` in a proof: `[x] ++ rest`",
                );
            };
            list(items, term(rest)?)?
        }
        ExprKind::App { .. } => {
            return refuse(e.span, "a call with effects is outside the domain");
        }
        other => return refuse(e.span, format!("{} is outside the domain", describe(other))),
    })
}

fn function(params: &[Param], body: &Expr, span: Span) -> Result<Term, Refused> {
    let mut out = term(body)?;
    for (i, param) in params.iter().enumerate().rev() {
        if param.stage != Stage::Pure {
            return refuse(span, "a function with effects is outside the domain");
        }
        let name: Rc<str> = match &param.pat {
            IrPat::Bind(n) => n.as_str().into(),
            // `()` has one value: matching it binds nothing and never fails
            IrPat::Wild | IrPat::Lit(Lit::Unit) => ignored(i, &out),
            _ => return refuse(span, "a parameter pattern is not supported in a proof"),
        };
        out = Term::Lam(name, Rc::new(out));
    }
    Ok(out)
}

/// A name for the argument number `i`, which `body` does not read.
fn ignored(i: usize, body: &Term) -> Rc<str> {
    let mut names = (i..).map(|n| format!("$unused{n}"));
    let free = names.find(|name| !reads(body, name));
    free.expect("a name that is not read").into()
}

pub fn pat(p: &IrPat, span: Span) -> Result<Pat, Refused> {
    Ok(match p {
        IrPat::Wild => Pat::Wild,
        IrPat::Bind(n) => Pat::Bind(n.as_str().into()),
        IrPat::Lit(l) => Pat::Lit(Literal::of(l)),
        IrPat::Con(c, fields) => Pat::Con(
            Rc::new(Ctor {
                module: c.module.clone(),
                ty: c.ty.clone(),
                name: c.name.clone(),
                arity: c.arity,
            }),
            fields
                .iter()
                .map(|f| pat(f, span))
                .collect::<Result<_, _>>()?,
        ),
        IrPat::Tuple(items) => Pat::Con(
            tuple(items.len()),
            items
                .iter()
                .map(|p| pat(p, span))
                .collect::<Result<_, _>>()?,
        ),
        IrPat::List(items, rest) => {
            let end = match rest {
                Some(rest) => pat(rest, span)?,
                None => Pat::Con(nil(), Vec::new()),
            };
            (items.iter().rev()).try_fold(end, |rest, item| {
                Ok(Pat::Con(cons(), vec![pat(item, span)?, rest]))
            })?
        }
        _ => return refuse(span, "this pattern is not supported in a proof"),
    })
}

/// Whether `t` reads the local `name`.
pub fn reads(t: &Term, name: &str) -> bool {
    let mut used = Vec::new();
    free(t, &mut Vec::new(), &mut used);
    used.iter().any(|local| &**local == name)
}

/// The locals `t` reads that `bound` and its own binders do not give.
pub fn free(t: &Term, bound: &mut Vec<Rc<str>>, out: &mut Vec<Rc<str>>) {
    match t {
        Term::Var(x) => {
            if !bound.contains(x) && !out.contains(x) {
                out.push(x.clone());
            }
        }
        Term::Lit(_) | Term::Con(_) | Term::Def(_) => {}
        Term::Lam(x, body) => under([x.clone()], body, bound, out),
        Term::App(f, a) => {
            free(f, bound, out);
            free(a, bound, out);
        }
        Term::Let(x, value, body) => {
            free(value, bound, out);
            under([x.clone()], body, bound, out);
        }
        Term::Match(scrutinee, arms) => {
            free(scrutinee, bound, out);
            for arm in arms.iter() {
                under(binders(&arm.pat), &arm.body, bound, out);
            }
        }
    }
}

pub fn binders(p: &Pat) -> Vec<Rc<str>> {
    match p {
        Pat::Wild | Pat::Lit(_) => Vec::new(),
        Pat::Bind(x) => vec![x.clone()],
        Pat::Con(_, fields) => fields.iter().flat_map(binders).collect(),
    }
}

fn under(
    names: impl IntoIterator<Item = Rc<str>>,
    body: &Term,
    bound: &mut Vec<Rc<str>>,
    out: &mut Vec<Rc<str>>,
) {
    let depth = bound.len();
    bound.extend(names);
    free(body, bound, out);
    bound.truncate(depth);
}

/// What the domain calls a form it refuses.
fn describe(kind: &ExprKind) -> &'static str {
    match kind {
        ExprKind::Var(_) => "a mutable variable",
        ExprKind::Perform { .. } => "an operation of an effect",
        ExprKind::Generate { .. } | ExprKind::Each { .. } | ExprKind::Yield(_) => "a sequence",
        ExprKind::Loop { .. } | ExprKind::ControlLoop { .. } => "a loop",
        ExprKind::Tuple(_) => "a tuple",
        ExprKind::Record(_) | ExprKind::Update(..) | ExprKind::Field(..) => "a record",
        ExprKind::Dictionary(_) => "a dictionary",
        ExprKind::Binary(..) | ExprKind::Not(_) | ExprKind::Neg(..) => "a primitive operation",
        ExprKind::Await(_) | ExprKind::Task(_) => "a runtime computation",
        _ => "this form",
    }
}
