//! What is found of a pair of functions, one of each revision.

use flick_backend_support::reach::Key;

use crate::ir::Reading;
use crate::logic::Refused;
use crate::logic::contract::{Breach, Budgets, Difference, Domain, LangTypes, Verdict, same_value};
use crate::project::Definitions;

use super::{Refusal, Side};

/// Two revisions whose functions are compared.
pub struct Pairs<'a> {
    definitions: [&'a Definitions; 2],
    old: Reading<'a>,
    new: Reading<'a>,
    lang: &'a LangTypes,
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
            definitions: [old, new],
            old: old.reading(),
            new: new.reading(),
            lang: &new.lang,
        }
    }

    fn side(&self, side: Side) -> &Reading<'a> {
        match side {
            Side::Baseline => &self.old,
            Side::Candidate => &self.new,
        }
    }

    /// Why the function `key` of `side` is outside the fragment.
    pub(super) fn refusal(&self, side: Side, key: &Key, refused: Refused) -> Refusal {
        let [old, new] = self.definitions;
        let definitions = match side {
            Side::Baseline => old,
            Side::Candidate => new,
        };
        // the place is in the module that has the function
        let own = (definitions.compilation.modules.iter()).any(|m| m.ir.name == key.0);
        Refusal {
            side,
            why: refused.why,
            place: own.then_some(refused.span),
        }
    }

    /// The names of the parameters, to be told apart in a report.
    pub(super) fn parameters(&self, side: Side, key: &Key) -> Vec<String> {
        let closed = self.side(side).closed(key, side.word());
        closed.map_or_else(|_| Vec::new(), |closed| closed.parameters())
    }

    pub(super) fn without_contracts(&self, old: &Key, new: &Key) -> bool {
        self.old.clauses(old).is_none() && self.new.clauses(new).is_none()
    }

    /// Whether a function that only the candidate has keeps its contract, or
    /// `None` when it has none.
    pub(super) fn of_added(&self, new: &Key) -> Option<Verdict<Breach>> {
        self.new.clauses(new).map(|_| self.new.own(new))
    }

    /// Whether both functions give the same value for what the baseline
    /// allows, with the revision that a refusal is about.
    pub(super) fn body(&self, old: &Key, new: &Key) -> (Side, Verdict<Difference>) {
        let open = |side, why| (side, Verdict::of(Err(why), |_| None));
        let candidate = match self.new.closed(new, Side::Candidate.word()) {
            Ok(closed) => closed,
            Err(why) => return open(Side::Candidate, why),
        };
        let revision = Side::Baseline.word();
        let baseline = (self.old.closed(old, revision))
            .and_then(|closed| Ok((closed, self.old.required(old, revision)?)));
        let (baseline, assumed) = match baseline {
            Ok(found) => found,
            Err(why) => return open(Side::Baseline, why),
        };
        let budgets = Budgets::default();
        let found = same_value(&baseline, &candidate, &assumed, self.lang, budgets);
        (Side::Candidate, found)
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
