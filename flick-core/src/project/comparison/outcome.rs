//! What a comparison says of each selected function, and of all of them. It
//! is one value, which every report writes.

use flick_backend_support::reach::Key;

use crate::logic::contract::{Breach, Difference, Value, Verdict};
use crate::source::Span;

use super::pairs::{Own, Pairs};
use super::{Function, Revision, Standing, functions};

/// Gives each case the word that every report writes for it.
macro_rules! words {
    ($(#[$doc:meta])* $name:ident { $($(#[$case_doc:meta])* $case:ident = $word:literal,)* }) => {
        $(#[$doc])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum $name { $($(#[$case_doc])* $case,)* }

        impl $name {
            pub fn word(self) -> &'static str {
                match self { $(Self::$case => $word,)* }
            }
        }
    };
}

words!(Side {
    Baseline = "baseline",
    Candidate = "candidate",
});

words!(
    /// What is known of one obligation.
    Status {
        Proved = "proved",
        Refuted = "refuted",
        Unproved = "unproved",
        Refused = "refused",
        Exhausted = "exhausted",
        Invalid = "invalid",
        EmptyDomain = "empty-domain",
        NotChecked = "not-checked",
    }
);

words!(Outcome {
    Unchanged = "unchanged",
    Preserved = "preserved",
    Changed = "changed",
    Incomplete = "incomplete",
    Added = "added",
});

words!(
    /// Why a function is changed or incomplete.
    Reason {
        Own = "own",
        Domain = "domain",
        Guarantee = "guarantee",
        Body = "body",
        Removed = "removed",
        NoLongerExposed = "no-longer-exposed",
        Signature = "signature",
        OutsideFragment = "outside-fragment",
        Unproved = "unproved",
        Exhausted = "exhausted",
        InvalidCertificate = "invalid-certificate",
        EmptyDomain = "empty-domain",
        BaselineBroken = "baseline-broken",
        CandidateBroken = "candidate-broken",
        DependencyNotIsolated = "dependency-not-isolated",
        /// Of the comparison, not of a function.
        EmptySelection = "empty-selection",
        /// An obligation reads a clause as given, which no part does yet.
        ClausesNotCompared = "clauses-not-compared",
    }
);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Obligations {
    pub own: Status,
    pub domain: Status,
    pub guarantee: Status,
    pub body: Status,
}

impl Obligations {
    pub fn all(self) -> [(&'static str, Status); 4] {
        [
            ("own", self.own),
            ("domain", self.domain),
            ("guarantee", self.guarantee),
            ("body", self.body),
        ]
    }
}

/// What a function returned for the arguments of a witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Gives {
    /// It was not evaluated.
    Unknown,
    /// An `Int` leaves its range on the way.
    Nothing,
    Value(Value),
}

/// Arguments, by name, for which an evaluation confirmed the failure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Witness {
    pub arguments: Vec<(String, Value)>,
    pub baseline: Gives,
    pub candidate: Gives,
}

/// What a revision reaches outside the fragment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refusal {
    pub side: Side,
    pub why: String,
    /// In the sources of its revision, which have no built-in module.
    pub place: Option<Span>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Compared {
    pub module: String,
    pub name: String,
    pub outcome: Outcome,
    pub reason: Option<Reason>,
    /// `None` where nothing is asked, as of a function that is gone.
    pub obligations: Option<Obligations>,
    pub witness: Option<Witness>,
    pub refusal: Option<Refusal>,
}

/// Every selected function once, in the order of modules and names.
/// `isolated` as [`functions`] takes it.
pub fn compare(baseline: Revision, candidate: Revision, isolated: bool) -> Vec<Compared> {
    let pairs = (baseline.definitions.zip(candidate.definitions))
        .map(|(baseline, candidate)| Pairs::new(baseline, candidate));
    (functions(baseline, candidate, isolated).into_iter())
        .map(|function| compared(&function, pairs.as_ref()))
        .collect()
}

/// What the comparison of `functions` comes to.
pub fn overall(functions: &[Compared]) -> Outcome {
    let has = |outcome| functions.iter().any(|f| f.outcome == outcome);
    if has(Outcome::Changed) {
        Outcome::Changed
    } else if functions.is_empty() || has(Outcome::Incomplete) {
        Outcome::Incomplete
    } else {
        Outcome::Preserved
    }
}

fn compared(function: &Function, pairs: Option<&Pairs>) -> Compared {
    let settled = |outcome, reason| Compared {
        module: function.module.clone(),
        name: function.name.clone(),
        outcome,
        reason,
        obligations: None,
        witness: None,
        refusal: None,
    };
    let changed = |reason| settled(Outcome::Changed, Some(reason));
    let incomplete = |reason| settled(Outcome::Incomplete, Some(reason));
    match (function.standing, &function.definitions, pairs) {
        (Standing::Unchanged, ..) => settled(Outcome::Unchanged, None),
        (Standing::Removed, ..) => changed(Reason::Removed),
        (Standing::NoLongerExposed, ..) => changed(Reason::NoLongerExposed),
        (Standing::Signature, ..) => changed(Reason::Signature),
        (Standing::DependencyNotIsolated, ..) => incomplete(Reason::DependencyNotIsolated),
        (Standing::BaselineBroken, ..) => incomplete(Reason::BaselineBroken),
        (Standing::Added, [_, Some(new)], Some(pairs)) => {
            added(settled(Outcome::Added, None), new, pairs)
        }
        (Standing::Affected, [Some(old), Some(new)], Some(pairs)) => {
            pair(settled(Outcome::Preserved, None), old, new, pairs)
        }
        // without definitions of both there are no pairs
        (Standing::CandidateBroken | Standing::Added | Standing::Affected, ..) => {
            incomplete(Reason::CandidateBroken)
        }
    }
}

/// A function that only the candidate has: its own contract is all it is asked.
fn added(function: Compared, new: &Key, pairs: &Pairs) -> Compared {
    let Some(found) = pairs.of_added(new) else {
        return function;
    };
    let own = status(&found);
    if own == Status::Proved {
        return function;
    }
    let obligations = Obligations {
        own,
        domain: Status::NotChecked,
        guarantee: Status::NotChecked,
        body: Status::NotChecked,
    };
    let (witness, refusal) = failure(pairs, Side::Candidate, new, found);
    Compared {
        outcome: Outcome::Incomplete,
        reason: Some(reason(obligations)),
        obligations: Some(obligations),
        witness,
        refusal,
        ..function
    }
}

fn pair(function: Compared, old: &Key, new: &Key, pairs: &Pairs) -> Compared {
    let own = pairs.own(old, new);
    let (own_status, regressed) = match &own {
        Own::Met => (Status::Proved, false),
        Own::Empty => (Status::EmptyDomain, false),
        Own::Baseline(found) => (status(found), false),
        Own::Candidate { found, allowed } => (status(found), *allowed),
    };
    let stopped = matches!(own_status, Status::Refuted | Status::EmptyDomain);
    let body = if stopped { None } else { pairs.body(old, new) };
    let clauses = |none: bool| {
        if none && !stopped {
            Status::Proved
        } else {
            Status::NotChecked
        }
    };
    let obligations = Obligations {
        own: own_status,
        // an omitted clause is `true`
        domain: clauses(pairs.requires_nothing(Side::Candidate, new)),
        guarantee: clauses(pairs.ensures_nothing(Side::Baseline, old)),
        body: (body.as_ref()).map_or(Status::NotChecked, |(_, found)| status(found)),
    };
    let own = match own {
        Own::Met | Own::Empty => (None, None),
        Own::Baseline(found) => failure(pairs, Side::Baseline, old, found),
        Own::Candidate { found, .. } => failure(pairs, Side::Candidate, new, found),
    };
    let of_body = match body {
        Some((_, Verdict::Refuted(found))) => (
            Some(difference(pairs.parameters(Side::Candidate, new), found)),
            None,
        ),
        Some((side, Verdict::Refused(refused))) => {
            let key = match side {
                Side::Baseline => old,
                Side::Candidate => new,
            };
            (None, Some(pairs.refusal(side, key, refused)))
        }
        _ => (None, None),
    };
    let all_proved = obligations.all().iter().all(|(_, s)| *s == Status::Proved);
    let reason = (!all_proved).then(|| reason(obligations));
    let outcome = match own_status {
        _ if all_proved => Outcome::Preserved,
        Status::Refuted if regressed => Outcome::Changed,
        Status::Refuted => Outcome::Incomplete,
        _ if obligations.all().iter().any(|(_, s)| *s == Status::Refuted) => Outcome::Changed,
        _ => Outcome::Incomplete,
    };
    Compared {
        outcome,
        reason,
        obligations: Some(obligations),
        witness: own.0.or(of_body.0),
        refusal: (of_body.1.or(own.1)).filter(|_| reason == Some(Reason::OutsideFragment)),
        ..function
    }
}

fn status<W>(found: &Verdict<W>) -> Status {
    match found {
        Verdict::Proved => Status::Proved,
        Verdict::Refuted(_) => Status::Refuted,
        Verdict::Unproved => Status::Unproved,
        Verdict::Refused(_) => Status::Refused,
        Verdict::Exhausted => Status::Exhausted,
        Verdict::Invalid(_) => Status::Invalid,
    }
}

/// The first failure, if one of them is that, then the first that is open. One
/// that only waits for another part comes last.
fn reason(obligations: Obligations) -> Reason {
    let all = obligations.all();
    let of = |wanted: fn(Status) -> bool| all.iter().find(|(_, status)| wanted(*status));
    if let Some((name, _)) = of(|s| s == Status::Refuted) {
        return match *name {
            "own" => Reason::Own,
            "domain" => Reason::Domain,
            "guarantee" => Reason::Guarantee,
            _ => Reason::Body,
        };
    }
    match of(|s| !matches!(s, Status::Proved | Status::NotChecked)) {
        Some((_, Status::EmptyDomain)) => Reason::EmptyDomain,
        Some((_, Status::Refused)) => Reason::OutsideFragment,
        Some((_, Status::Exhausted)) => Reason::Exhausted,
        Some((_, Status::Invalid)) => Reason::InvalidCertificate,
        Some(_) => Reason::Unproved,
        None => Reason::ClausesNotCompared,
    }
}

/// What a report shows of a function that `side` does not keep its contract.
fn failure(
    pairs: &Pairs,
    side: Side,
    key: &Key,
    found: Verdict<Breach>,
) -> (Option<Witness>, Option<Refusal>) {
    match found {
        Verdict::Refuted(Breach { input, value }) => {
            let gives = value.map_or(Gives::Nothing, Gives::Value);
            let (baseline, candidate) = match side {
                Side::Baseline => (gives, Gives::Unknown),
                Side::Candidate => (Gives::Unknown, gives),
            };
            let arguments = pairs.parameters(side, key).into_iter().zip(input);
            let witness = Witness {
                arguments: arguments.collect(),
                baseline,
                candidate,
            };
            (Some(witness), None)
        }
        Verdict::Refused(refused) => (None, Some(pairs.refusal(side, key, refused))),
        _ => (None, None),
    }
}

fn difference(parameters: Vec<String>, found: Difference) -> Witness {
    Witness {
        arguments: parameters.into_iter().zip(found.input).collect(),
        baseline: Gives::Value(found.baseline),
        candidate: found.candidate.map_or(Gives::Nothing, Gives::Value),
    }
}
