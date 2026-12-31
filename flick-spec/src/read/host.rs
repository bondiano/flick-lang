//! The functions of the host that the rest of the library is written over:
//! how a computation fails, and what a list has.

use flick_ir::{Lit, Span};

use super::Reader;
use super::form::number;
use crate::term::{Con, Place, Term};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Host {
    /// The value of an `Ok`, or the end of the code with the error of an `Err`.
    FromResult,
    Length,
    At,
    Initialize,
}

/// Each of them with its module, its name and how many arguments it takes.
const HOST: [(Host, &str, &str, usize); 4] = [
    (Host::FromResult, "Prelude", "from_result", 1),
    (Host::Length, "List.Core", "length", 1),
    (Host::At, "List.Core", "at", 2),
    (Host::Initialize, "List.Core", "initialize", 2),
];

/// The functions of the host whose meaning is a part of
/// [`SEMANTICS`](crate::SEMANTICS), by module and name.
pub fn known_host() -> impl Iterator<Item = (&'static str, &'static str)> {
    HOST.iter().map(|(_, module, name, _)| (*module, *name))
}

impl Host {
    /// The function with how many arguments it takes.
    pub(super) fn named(module: &str, name: &str) -> Option<(Self, usize)> {
        let mut known = HOST.iter();
        let (host, .., arity) = known.find(|(_, of, n, _)| (*of, *n) == (module, name))?;
        Some((*host, *arity))
    }
}

impl Reader<'_> {
    /// What a function of the host gives. An argument that a condition chooses
    /// is written out for each way, and so are the others with it.
    pub(super) fn host(&mut self, host: Host, taken: Vec<Term>, at: Span) -> Term {
        let cost = taken.iter().map(Term::size).sum();
        self.within(cost, at, |reader| reader.answer(host, taken, at))
    }

    fn answer(&mut self, host: Host, mut taken: Vec<Term>, at: Span) -> Term {
        if let Some(i) = (taken.iter()).position(|term| matches!(term, Term::If(..))) {
            let Term::If(test, yes, no) = taken[i].clone() else {
                return taken.swap_remove(i);
            };
            let [yes, no] = [yes, no].map(|value| {
                let mut taken = taken.clone();
                taken[i] = *value;
                self.branch(at, |reader| reader.host(host, taken, at))
            });
            return Term::choose(*test, yes, no);
        }
        match (host, &mut taken[..]) {
            (_, [unknown @ Term::Unsupported(_), ..] | [_, unknown @ Term::Unsupported(_)]) => {
                unknown.clone()
            }
            (Host::FromResult, [Term::Con(con, fields)]) if fields.len() == 1 => {
                let value = fields.remove(0);
                if con.name == "Err" {
                    self.fail(value, at)
                } else {
                    value
                }
            }
            (Host::Length, [list]) if let Term::List(items) = &*list => {
                self.count(items.len(), at).after(list)
            }
            (Host::At, [index, list])
                if number(index).is_some()
                    && let Term::List(items) = &*list =>
            {
                let index = number(index).and_then(|i| usize::try_from(i).ok());
                let item = index.and_then(|i| items.get(i));
                let con = Con {
                    module: "Prelude".into(),
                    ty: "Option".into(),
                    name: if item.is_some() { "Some" } else { "None" }.into(),
                    at: Place(Some(at)),
                };
                Term::Con(con, item.cloned().into_iter().collect()).after(list)
            }
            (Host::Initialize, [count, item]) if number(count).is_some() => {
                let count = number(count).map_or(0, |n| usize::try_from(n).unwrap_or(0));
                self.within(count, at, |reader| {
                    let item = |i| {
                        let i = reader.count(i, at);
                        reader.apply(item.clone(), i, at)
                    };
                    Term::List((0..count).map(item).collect())
                })
            }
            (Host::FromResult, _) => Term::unsupported("a result that is not known yet", at),
            _ => Term::unsupported("a list that is not known yet", at),
        }
    }

    fn count(&self, n: usize, at: Span) -> Term {
        i32::try_from(n).map_or_else(
            |_| Term::unsupported("a list longer than an `Int` counts", at),
            |n| self.literal(&Lit::Int(n)),
        )
    }
}
