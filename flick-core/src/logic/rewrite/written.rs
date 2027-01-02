//! Whether a term is written as a side of a theorem is, with the terms of an
//! application in it.
//!
//! The kernel compares values. By value, `back (next light)` is an instance of
//! `let x = a in b` for `b = light`, and the name of a rule would say nothing
//! about what was done.

use std::rc::Rc;
use std::slice;

use crate::logic::term::binders;
use crate::logic::{Pat, Term};

/// Whether `t` is `side` with `values` for its variables. Names of what a term
/// binds do not count. Nothing is computed, but where `side` calls a variable
/// that stands for `fun x -> e`, it is `e` with the argument for `x`.
pub(super) fn is_written(side: &Term, values: &[(String, Term)], t: &Term) -> bool {
    let names = values.iter().fold(Names::default(), |names, (x, value)| {
        let value = Part(value, Names::default());
        names.with(x.as_str().into(), Stands::Given(value))
    });
    same(Part(side, names), Part(t, Names::default()), 0)
}

/// A part of a term, and what the names in it stand for.
#[derive(Clone)]
struct Part<'a>(&'a Term, Names<'a>);

/// The innermost first. A name that is not in it is a local of the place.
#[derive(Clone, Default)]
struct Names<'a>(Option<Rc<(Rc<str>, Stands<'a>, Self)>>);

#[derive(Clone)]
enum Stands<'a> {
    /// A variable of the rule, for the term of the application.
    Given(Part<'a>),
    /// The parameter of a function that was given, for its argument.
    Passed(Part<'a>),
    /// What both sides bind, by a number.
    Bound(usize),
}

impl<'a> Names<'a> {
    fn with(&self, name: Rc<str>, stands: Stands<'a>) -> Self {
        Self(Some(Rc::new((name, stands, self.clone()))))
    }

    fn get(&self, name: &str) -> Option<&Stands<'a>> {
        let mut at = self;
        while let Self(Some(link)) = at {
            if *link.0 == *name {
                return Some(&link.1);
            }
            at = &link.2;
        }
        None
    }

    fn bind(&self, names: &[Rc<str>], depth: usize) -> Self {
        (names.iter().zip(depth..)).fold(self.clone(), |all, (name, at)| {
            all.with(name.clone(), Stands::Bound(at))
        })
    }
}

/// `part` without a variable of the rule at its head, and whether it is a
/// function that was given for one.
fn head(part: Part<'_>) -> (Part<'_>, bool) {
    let Part(t, names) = &part;
    match t {
        Term::Var(x) => match names.get(x) {
            Some(Stands::Given(value)) => (value.clone(), true),
            Some(Stands::Passed(argument)) => (head(argument.clone()).0, false),
            _ => (part, false),
        },
        Term::App(f, a) => match head(Part(f, names.clone())) {
            (Part(Term::Lam(x, body), inner), true) => {
                let argument = Stands::Passed(Part(a, names.clone()));
                let called = Part(body, inner.with(x.clone(), argument));
                match called.0 {
                    Term::Lam(..) => (called, true),
                    _ => (head(called).0, false),
                }
            }
            _ => (part, false),
        },
        _ => (part, false),
    }
}

/// `bound` is how many names both sides have bound.
#[expect(
    clippy::many_single_char_names,
    reason = "each form has the same letters on both sides"
)]
fn same(a: Part, b: Part, bound: usize) -> bool {
    let (Part(a, left), _) = head(a);
    let Part(b, right) = b;
    let parts = |a, b| same(Part(a, left.clone()), Part(b, right.clone()), bound);
    let under = |(xs, a): (&[Rc<str>], _), (ys, b): (&[Rc<str>], _)| {
        let (left, right) = (left.bind(xs, bound), right.bind(ys, bound));
        xs.len() == ys.len() && same(Part(a, left), Part(b, right), bound + xs.len())
    };
    match (a, b) {
        (Term::Var(x), Term::Var(y)) => match (left.get(x), right.get(y)) {
            (Some(Stands::Bound(m)), Some(Stands::Bound(n))) => m == n,
            (None, None) => x == y,
            _ => false,
        },
        (Term::Lit(a), Term::Lit(b)) => a == b,
        (Term::Con(a), Term::Con(b)) => a == b,
        (Term::Def(a), Term::Def(b)) => a == b,
        (Term::Lam(x, a), Term::Lam(y, b)) => {
            under((slice::from_ref(x), a), (slice::from_ref(y), b))
        }
        (Term::App(f, a), Term::App(g, b)) => parts(f, g) && parts(a, b),
        (Term::Let(x, v, a), Term::Let(y, w, b)) => {
            parts(v, w) && under((slice::from_ref(x), a), (slice::from_ref(y), b))
        }
        (Term::Match(a, arms), Term::Match(b, others)) => {
            parts(a, b)
                && arms.len() == others.len()
                && arms.iter().zip(others.iter()).all(|(arm, other)| {
                    let (xs, ys) = (binders(&arm.pat), binders(&other.pat));
                    form(&arm.pat, &other.pat) && under((&xs, &arm.body), (&ys, &other.body))
                })
        }
        _ => false,
    }
}

/// Whether two patterns differ only in names.
pub(super) fn form(a: &Pat, b: &Pat) -> bool {
    match (a, b) {
        (Pat::Wild, Pat::Wild) | (Pat::Bind(_), Pat::Bind(_)) => true,
        (Pat::Lit(a), Pat::Lit(b)) => a == b,
        (Pat::Con(a, xs), Pat::Con(b, ys)) => {
            a == b && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| form(x, y))
        }
        _ => false,
    }
}
