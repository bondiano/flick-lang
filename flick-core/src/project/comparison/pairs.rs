//! What is found of a pair of functions, one of each revision.

use flick_backend_support::reach::Key;

use crate::ir::Reading;
use crate::logic::Refused;
use crate::logic::contract::{
    Breach, Budgets, Closed, ContractFailure, Difference, Domain, LangTypes, Value, Verdict,
    follow, same_value,
};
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

/// The `require` clauses of the baseline, if they can be assumed.
pub(super) type Allowed = Result<Vec<Closed>, ContractFailure>;

/// What is known of one obligation, with the revision that a refusal is about.
pub(super) type Found<W> = (Side, Verdict<W>);

fn open<W>(side: Side, why: ContractFailure) -> Found<W> {
    (side, Verdict::of(Err(why), |_| None))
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
        self.side(side).parameters(key)
    }

    /// Whether a function that only the candidate has keeps its contract, or
    /// `None` when it has none.
    pub(super) fn of_added(&self, new: &Key) -> Option<Verdict<Breach>> {
        self.new.clauses(new).map(|_| self.new.own(new))
    }

    /// What the baseline requires, which all that is asked of a pair assumes.
    pub(super) fn allowed(&self, old: &Key) -> Allowed {
        self.old.required(old, &[], Side::Baseline.word())
    }

    /// Whether the candidate allows all that the baseline does, or an input
    /// that it does not.
    pub(super) fn domain(&self, new: &Key, allowed: &Allowed) -> Found<Vec<Value>> {
        if (self.new.clauses(new)).is_none_or(|clauses| clauses.requires.is_empty()) {
            return (Side::Candidate, Verdict::Proved);
        }
        let given = match allowed {
            Ok(given) => given,
            Err(why) => return open(Side::Baseline, why.clone()),
        };
        match self.new.required(new, given, Side::Candidate.word()) {
            Ok(shown) => (Side::Candidate, self.follow(given, &shown)),
            Err(why) => open(Side::Candidate, why),
        }
    }

    /// An input that the candidate allows and the baseline does not, if one is
    /// found.
    pub(super) fn wider(&self, old: &Key, new: &Key) -> Option<Vec<Value>> {
        let given = self.new.required(new, &[], Side::Candidate.word()).ok()?;
        let shown = (self.old.required(old, &given, Side::Baseline.word())).ok()?;
        match self.follow(&given, &shown) {
            Verdict::Refuted(input) => Some(input),
            _ => None,
        }
    }

    /// Whether what the candidate promises of a result gives what the baseline
    /// did, or an input and a result that only the candidate allows. No body
    /// is asked for that result.
    pub(super) fn guarantee(&self, old: &Key, new: &Key, allowed: &Allowed) -> Found<Vec<Value>> {
        if (self.old.clauses(old)).is_none_or(|clauses| clauses.ensures.is_empty()) {
            return (Side::Baseline, Verdict::Proved);
        }
        let mut given = match allowed {
            Ok(given) => given.clone(),
            Err(why) => return open(Side::Baseline, why.clone()),
        };
        match self.new.promised(new, &given, Side::Candidate.word()) {
            Ok(promised) => given.extend(promised),
            Err(why) => return open(Side::Candidate, why),
        }
        match self.old.promised(old, &given, Side::Baseline.word()) {
            Ok(shown) => (Side::Baseline, self.follow(&given, &shown)),
            Err(why) => open(Side::Baseline, why),
        }
    }

    fn follow(&self, given: &[Closed], shown: &[Closed]) -> Verdict<Vec<Value>> {
        follow(given, shown, self.lang, Budgets::default())
    }

    /// Whether both functions give the same value for what the baseline
    /// allows.
    pub(super) fn body(&self, old: &Key, new: &Key, allowed: &Allowed) -> Found<Difference> {
        let candidate = match self.new.closed(new, Side::Candidate.word()) {
            Ok(closed) => closed,
            Err(why) => return open(Side::Candidate, why),
        };
        let baseline = (self.old.closed(old, Side::Baseline.word()))
            .and_then(|closed| Ok((closed, allowed.as_ref().map_err(Clone::clone)?)));
        let (baseline, allowed) = match baseline {
            Ok(found) => found,
            Err(why) => return open(Side::Baseline, why),
        };
        let budgets = Budgets::default();
        let found = same_value(&baseline, &candidate, allowed, self.lang, budgets);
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

#[cfg(test)]
pub(super) mod replay;
