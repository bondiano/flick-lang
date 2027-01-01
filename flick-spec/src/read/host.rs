//! The functions of the host that the rest of the library is written over:
//! how a computation fails, what a list has, and exact numbers of another type.

use flick_ir::{Lit, Num, Span};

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
    /// The number of an `Int` as a `Float`, which holds each of them.
    ToFloat,
    /// The number of a `Float` without a size, or `None` for one that is not
    /// whole.
    FromNumber,
}

/// Each of them with its module, its name and how many arguments it takes.
const HOST: [(Host, &str, &str, usize); 6] = [
    (Host::FromResult, "Prelude", "from_result", 1),
    (Host::Length, "List.Core", "length", 1),
    (Host::At, "List.Core", "at", 2),
    (Host::Initialize, "List.Core", "initialize", 2),
    (Host::ToFloat, "Int", "to_float", 1),
    (Host::FromNumber, "BigInt", "from_number", 1),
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
            let test = Box::new(self.settled(*test));
            if let Some(holds) = test.as_bool() {
                taken[i] = *if holds { yes } else { no };
                return self.host(host, taken, at);
            }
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
                option(item.cloned(), at).after(list)
            }
            (Host::Length, [list]) if self.longest.is_some() => {
                let num = if self.unbounded {
                    Num::BigInt
                } else {
                    Num::Int
                };
                list.clone().length(num)
            }
            (Host::At, [index, list]) if self.longest.is_some() && number(index).is_some() => {
                let Some(Ok(i)) = number(index).map(usize::try_from) else {
                    return option(None, at);
                };
                let test = self.settled(list.clone().has_most(i));
                if self.stops(&test) {
                    return test;
                }
                let item = option(Some(list.clone().item(i)), at);
                Term::choose(test, option(None, at), item)
            }
            (Host::Initialize, [Term::Length(_, list), item]) if self.longest.is_some() => {
                let (list, item) = (list.clone(), item.clone());
                self.each_length(&list, &item, 0, at)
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
            // a condition computes with numbers that no `Int` holds
            (Host::ToFloat, [term])
                if let Some(whole) = number(term).and_then(|n| i32::try_from(n).ok()) =>
            {
                Term::Lit(Lit::Float(whole.into()))
            }
            (Host::FromNumber, [Term::Lit(Lit::Float(x))]) => {
                let whole = x.is_finite() && x.fract() == 0.0;
                // `-0.0` is written `-0`, and no `BigInt` is
                let digits = || format!("{:.0}", *x + 0.0);
                option(whole.then(|| Term::Lit(Lit::BigInt(digits()))), at)
            }
            (Host::FromResult, _) => Term::unsupported("a result that is not known yet", at),
            (Host::ToFloat | Host::FromNumber, _) => {
                Term::unsupported("a number that is not known yet", at)
            }
            _ => Term::unsupported("a list that is not known yet", at),
        }
    }

    /// The list that `item` gives for the numbers below the length of `list`,
    /// which is `n` at least. The reading stops at the longest one.
    fn each_length(&mut self, list: &Term, item: &Term, n: usize, at: Span) -> Term {
        let test = self.settled(list.clone().has_most(n));
        if self.stops(&test) {
            return test;
        }
        let of = |reader: &mut Self| {
            let n = reader.count(n, at);
            reader.host(Host::Initialize, vec![n, item.clone()], at)
        };
        match test.as_bool() {
            Some(true) => of(self),
            Some(false) => self.each_length(list, item, n + 1, at),
            None => {
                let yes = self.branch(at, of);
                let no = self.branch(at, |reader| reader.each_length(list, item, n + 1, at));
                Term::choose(test, yes, no)
            }
        }
    }

    fn count(&self, n: usize, at: Span) -> Term {
        i32::try_from(n).map_or_else(
            |_| Term::unsupported("a list longer than an `Int` counts", at),
            |n| self.literal(&Lit::Int(n)),
        )
    }
}

fn option(value: Option<Term>, at: Span) -> Term {
    let con = Con {
        module: "Prelude".into(),
        ty: "Option".into(),
        name: if value.is_some() { "Some" } else { "None" }.into(),
        at: Place(Some(at)),
    };
    Term::Con(con, value.into_iter().collect())
}
