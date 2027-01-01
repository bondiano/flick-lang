//! Reads a function once for each way that its conditions go, and puts the
//! answers together again.

use super::Reader;
use crate::term::{Place, Term, Unsupported};

/// More ways than these are not read.
const MOST: usize = 1_000;

const LONGER: &str = "a list of more than";

impl Unsupported {
    /// Whether it is a list longer than [`Reader::longest`].
    pub fn is_length(&self) -> bool {
        self.what.starts_with(LONGER)
    }
}

/// How the conditions go in the reading that runs: those it came to, in their
/// order. One that is new holds.
#[derive(Default)]
pub(super) struct Way {
    gone: Vec<(Term, bool)>,
    next: usize,
}

impl Reader<'_> {
    /// The condition, when nothing says yet how it goes; else how it does.
    pub(super) fn settled(&mut self, test: Term) -> Term {
        let Some(longest) = self.longest else {
            return test;
        };
        let known = |way: &Way, test: Term| {
            let known = way.gone[..way.next].iter();
            known.fold(test, |test, (known, holds)| test.assume(known, *holds))
        };
        // a list that nothing is known of may be compared with any number
        let is_long = |list: &Term| {
            let most = list.clone().has_most(longest);
            (self.way.as_ref()).is_none_or(|way| known(way, most).as_bool() == Some(false))
        };
        if is_beyond(&test, longest, &is_long) {
            return unknown(format!("{LONGER} {longest} items"));
        }
        let Some(way) = &mut self.way else {
            return test;
        };
        let test = known(way, test);
        if test.as_bool().is_some() || test.unknown().is_some() {
            return test;
        }
        if way.next == way.gone.len() {
            way.gone.push((test, true));
        }
        way.next += 1;
        Term::bool(way.gone[way.next - 1].1)
    }

    /// Whether a condition ends the reading: no list is longer than it may be.
    pub(super) fn stops(&self, test: &Term) -> bool {
        self.longest.is_some() && matches!(test, Term::Unsupported(_))
    }

    pub(super) fn ways(&mut self, read: &mut dyn FnMut(&mut Self) -> Term) -> Term {
        self.ways_after(Vec::new(), &mut 0, read)
    }

    fn ways_after(
        &mut self,
        gone: Vec<(Term, bool)>,
        count: &mut usize,
        read: &mut dyn FnMut(&mut Self) -> Term,
    ) -> Term {
        *count += 1;
        if *count > MOST {
            return unknown("more code than one reading takes".into());
        }
        let known = gone.len();
        self.way = Some(Way { gone, next: 0 });
        let first = read(self);
        let way = self.way.take().unwrap_or_default();
        (known..way.gone.len()).rev().fold(first, |yes, i| {
            let (test, _) = way.gone[i].clone();
            let mut gone = way.gone[..i].to_vec();
            gone.push((test.clone(), false));
            let no = self.ways_after(gone, count, read);
            Term::choose(test, yes, no)
        })
    }
}

fn unknown(what: String) -> Term {
    let at = Place::default();
    Term::Unsupported(Unsupported { what, at })
}

/// Whether the condition asks for an item that no list may have, of one that
/// the code walked up to there.
fn is_beyond(test: &Term, longest: usize, is_long: &dyn Fn(&Term) -> bool) -> bool {
    let mut beyond = false;
    let _ = test.clone().rebuilt(&mut |term| {
        beyond |= (term.most()).is_some_and(|(list, most)| most > longest && is_long(list));
        None
    });
    beyond
}
