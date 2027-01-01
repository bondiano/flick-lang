//! What reading asks of code and of values before it computes anything.

use std::collections::BTreeMap;

use flick_ir::{Constructor, ConstructorDecl, Expr, ExprKind, Lit, Rep, Span};

use super::Reader;
use crate::term::{Con, Term, Unsupported};

/// The value whose tag the expression reads.
pub(super) fn tagged(e: &Expr) -> Option<&Expr> {
    match &e.kind {
        ExprKind::Field(value, field) if field.label == "_tag" => Some(value),
        _ => None,
    }
}

/// Why a constructor is not read that only a changed program has.
pub(super) const FORM: &str = "a constructor in another form than its type has";

impl Reader<'_> {
    /// Whether a constructor is used as its type declares it. Lowering writes no
    /// other, and a backend would make another value of one.
    pub(super) fn is_declared(&self, con: &Constructor) -> bool {
        let declared = self.declaration(&con.module, &con.ty);
        declared.is_none_or(|ty| {
            let same = |of: &ConstructorDecl| of.name == con.name && of.rep == con.rep;
            ty.constructors.is_empty() || ty.constructors.iter().any(same)
        })
    }

    /// Whether the values of a constructor are objects with a tag.
    pub(super) fn has_tag(&self, con: &Con) -> bool {
        let declared = self.declaration(&con.module, &con.ty);
        let mut made = declared.into_iter().flat_map(|ty| &ty.constructors);
        made.find(|of| of.name == con.name)
            .is_none_or(|of| of.rep == Rep::Tagged)
    }

    /// Whether `===` says of a value what equality does. Of a value with parts
    /// it says whether it is the same object, and for `NaN` it is never true.
    pub(super) fn is_atom(&self, term: &Term) -> bool {
        match term {
            Term::Lit(lit) => !matches!(lit, Lit::Float(_) | Lit::Float32(_)),
            Term::Con(con, _) => !self.has_tag(con),
            Term::Tuple(_) | Term::Record(_) | Term::List(_) | Term::Function(_) => false,
            _ => true,
        }
    }
}

/// A whole number that is known, of either size.
pub(crate) fn number(term: &Term) -> Option<i64> {
    match term {
        Term::Lit(Lit::Int(number)) => Some((*number).into()),
        Term::Lit(Lit::BigInt(digits)) => digits.parse().ok(),
        _ => None,
    }
}

/// The known numbers among arguments, the lengths of known lists, how much was
/// taken off the others and the numbers of functions: a function given another one is not inside itself.
pub(super) fn numbers(given: &[Term]) -> Vec<Option<i64>> {
    let known = |term: &Term| match term {
        Term::List(items) => i64::try_from(items.len()).ok(),
        Term::Rest(_, n) => i64::try_from(*n).ok(),
        Term::Function(id) => i64::try_from(*id).ok(),
        term => number(term),
    };
    given.iter().map(known).collect()
}

/// Whether a function that calls itself does so with another known value, so
/// that it may come to an end. One that does not takes more than a reading has.
pub(super) fn moves(before: &[Option<i64>], now: &[Option<i64>]) -> bool {
    (before.iter().zip(now)).any(|(before, now)| now.is_some() && before != now)
}

/// The record with `fields` in place of its own.
pub(super) fn overlaid(base: Term, fields: Vec<(String, Term)>, at: Span) -> Term {
    match base {
        Term::Record(own) => {
            let mut all: BTreeMap<String, Term> = own.iter().cloned().collect();
            all.extend(fields);
            // what was computed for a field that is replaced has run too
            Term::record(all.into_iter().collect()).after(&Term::Record(own))
        }
        unknown @ Term::Unsupported(_) => unknown,
        _ => Term::unsupported("a record that is no record", at),
    }
}

/// The record with the fields of another one in place of its own.
pub(super) fn overlay(base: Term, over: Term, at: Span) -> Term {
    match over {
        Term::Record(fields) => overlaid(base, fields, at),
        unknown @ Term::Unsupported(_) => unknown,
        _ => Term::unsupported("fields that one branch chooses", at),
    }
}

/// What a call at `at` gives. A place in another file says nothing to who
/// reads this one, so unknown code there is unknown code of the call.
pub(super) fn placed(term: Term, name: Option<&str>, at: Span) -> Term {
    let elsewhere = |why: &Unsupported| why.at.0.is_some_and(|inner| inner.file != at.file);
    if !term.unknown().is_some_and(elsewhere) {
        return term;
    }
    term.rebuilt(&mut |term| match term {
        Term::Unsupported(why) if elsewhere(why) => {
            let what = match name {
                Some(name) if !why.what.starts_with(name) => {
                    format!("{name}, which has {}", why.what)
                }
                _ => why.what.clone(),
            };
            Some(Term::unsupported(what, at))
        }
        _ => None,
    })
}

pub(super) fn noun(kind: &ExprKind) -> &'static str {
    match kind {
        // it takes the place in the source as a class does its functions
        ExprKind::Dicts(function, _) if is_todo(&function.kind) => "a `todo`",
        ExprKind::Method { .. } | ExprKind::Dicts(..) | ExprKind::Abstract(..) => {
            "a function of a class"
        }
        ExprKind::Generate { .. } | ExprKind::Each { .. } | ExprKind::Yield(_) => "a comprehension",
        ExprKind::Loop { .. } | ExprKind::ControlLoop { .. } | ExprKind::LoopExit { .. } => {
            "a loop"
        }
        ExprKind::Var(_) => "a variable that changes",
        ExprKind::Unwrap(_) => "a `?` that leaves the function",
        _ => "a call with an effect",
    }
}

fn is_todo(kind: &ExprKind) -> bool {
    matches!(kind, ExprKind::Global { module, name, .. } if module == "Flick.Debug" && name == "todo_at")
}
