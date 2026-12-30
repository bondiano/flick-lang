//! What is found of a pair of functions, one of each revision.

use flick_backend_support::reach::Key;

use crate::ir::Reading;
use crate::logic::contract::{Breach, Domain, Verdict};
use crate::project::Definitions;

/// Two revisions whose functions are compared.
pub struct Pairs<'a> {
    old: Reading<'a>,
    new: Reading<'a>,
}

/// Whether a pair has a meaning to compare: each function keeps its own
/// contract, and that of the baseline allows some input.
#[derive(Debug, PartialEq, Eq)]
pub enum Own {
    Met,
    /// No input meets what the baseline requires.
    Empty,
    /// It is not shown of the baseline, so there is nothing to preserve.
    Baseline(Verdict<Breach>),
    /// It is not shown of the candidate. With `allowed` the candidate breaks
    /// its contract at an input that the baseline allowed.
    Candidate {
        found: Verdict<Breach>,
        allowed: bool,
    },
}

impl<'a> Pairs<'a> {
    pub fn new(old: &'a Definitions, new: &'a Definitions) -> Self {
        Self {
            old: old.reading(),
            new: new.reading(),
        }
    }

    /// The baseline comes first: whatever the candidate does, it is not
    /// compared with a function that keeps no promise or allows no input.
    pub fn own(&self, old: &Key, new: &Key) -> Own {
        match self.old.own(old) {
            Verdict::Proved => {}
            found => return Own::Baseline(found),
        }
        match self.old.domain(old) {
            Ok(Domain::Inhabited(_)) => {}
            Ok(Domain::Empty) => return Own::Empty,
            Ok(Domain::Unknown) => return Own::Baseline(Verdict::Unproved),
            Err(why) => return Own::Baseline(Verdict::of(Err(why), |_| None)),
        }
        match self.new.own(new) {
            Verdict::Proved => Own::Met,
            found => {
                let allowed = matches!(&found, Verdict::Refuted(breach)
                    if self.old.allows(old, &breach.input));
                Own::Candidate { found, allowed }
            }
        }
    }
}
