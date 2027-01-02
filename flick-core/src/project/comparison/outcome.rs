//! What a comparison says of each selected function, and of all of them. It
//! is one value, which every report writes.

use flick_backend_support::reach::Key;

use crate::logic::contract::{Breach, Value, Verdict};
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
    pub shows: Shows,
}

/// What is wrong at the arguments of a witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Shows {
    /// What the function computes there.
    Behavior { baseline: Gives, candidate: Gives },
    /// Only the baseline allows them.
    Input,
    /// This result, which only the contract of the candidate allows there. It
    /// is no value that the function computed.
    Contract(Value),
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
    /// Arguments that only the candidate allows. Nothing is compared there.
    pub wider: Option<Vec<(String, Value)>>,
}

/// Every selected function once, in the order of modules and names.
/// `isolated` as [`functions`] takes it.
pub fn compare(baseline: Revision, candidate: Revision, isolated: bool) -> Vec<Compared> {
    evaluate(
        baseline,
        candidate,
        functions(baseline, candidate, isolated),
    )
}

/// Compare the public API, including re-exports, across two package revisions.
/// A newly exposed function has no previous public obligations.
pub fn compare_public(baseline: Revision, candidate: Revision, isolated: bool) -> Vec<Compared> {
    let selected = super::selected_functions(baseline, candidate, isolated, super::public);
    evaluate(baseline, candidate, selected)
}

fn evaluate(baseline: Revision, candidate: Revision, selected: Vec<Function>) -> Vec<Compared> {
    let pairs = (baseline.definitions.zip(candidate.definitions))
        .map(|(baseline, candidate)| Pairs::new(baseline, candidate));
    selected
        .into_iter()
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
        wider: None,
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
        (Standing::Affected, [Some(old), Some(new)], Some(pairs)) => pair(
            settled(Outcome::Preserved, None),
            function,
            [old, new],
            pairs,
        ),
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
    let own = Found::of(pairs, new, (Side::Candidate, found), |found| {
        breach(pairs, Side::Candidate, new, found)
    });
    if own.status == Status::Proved {
        return function;
    }
    let obligations = Obligations {
        own: own.status,
        domain: Status::NotChecked,
        guarantee: Status::NotChecked,
        body: Status::NotChecked,
    };
    Compared {
        outcome: Outcome::Incomplete,
        reason: Some(reason(obligations)),
        obligations: Some(obligations),
        witness: own.witness,
        refusal: own.refusal,
        ..function
    }
}

fn pair(shown: Compared, function: &Function, [old, new]: [&Key; 2], pairs: &Pairs) -> Compared {
    let (own, regressed) = match pairs.own(old, new) {
        Own::Met => (Found::bare(Status::Proved), false),
        Own::Empty => (Found::bare(Status::EmptyDomain), false),
        Own::Baseline(found) => {
            let witness = |found| breach(pairs, Side::Baseline, old, found);
            (
                Found::of(pairs, old, (Side::Baseline, found), witness),
                false,
            )
        }
        Own::Candidate { found, allowed } => {
            let witness = |found| breach(pairs, Side::Candidate, new, found);
            (
                Found::of(pairs, new, (Side::Candidate, found), witness),
                allowed,
            )
        }
    };
    let own_status = own.status;
    let stopped = matches!(own_status, Status::Refuted | Status::EmptyDomain);
    let mut wider = None;
    let [domain, guarantee, body] = if stopped {
        [(); 3].map(|()| Found::bare(Status::NotChecked))
    } else {
        let names = || pairs.parameters(Side::Candidate, new);
        let key = |side| match side {
            Side::Baseline => old,
            Side::Candidate => new,
        };
        let allowed = pairs.allowed(old);
        // the same clauses have the same value in both revisions, also where
        // no proof can read them
        let [domain, guarantee] = if function.same_contract {
            [(); 2].map(|()| Found::bare(Status::Proved))
        } else {
            let more = pairs.wider(old, new);
            wider = more.map(|input| names().into_iter().zip(input).collect());
            let domain = pairs.domain(new, &allowed);
            let guarantee = pairs.guarantee(old, new, &allowed);
            [
                Found::of(pairs, key(domain.0), domain, |input| Witness {
                    arguments: names().into_iter().zip(input).collect(),
                    shows: Shows::Input,
                }),
                Found::of(pairs, key(guarantee.0), guarantee, |mut input| {
                    let result = input.pop().expect("the result is the last");
                    Witness {
                        arguments: names().into_iter().zip(input).collect(),
                        shows: Shows::Contract(result),
                    }
                }),
            ]
        };
        let body = pairs.body(old, new, &allowed);
        let body = Found::of(pairs, key(body.0), body, |found| Witness {
            arguments: names().into_iter().zip(found.input).collect(),
            shows: Shows::Behavior {
                baseline: Gives::Value(found.baseline),
                candidate: found.candidate.map_or(Gives::Nothing, Gives::Value),
            },
        });
        [domain, guarantee, body]
    };
    let obligations = Obligations {
        own: own_status,
        domain: domain.status,
        guarantee: guarantee.status,
        body: body.status,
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
    // a body that is refused is why its contract is
    let refusal = (body.refusal.or(own.refusal))
        .or(domain.refusal)
        .or(guarantee.refusal);
    let witness = (own.witness.or(domain.witness))
        .or(guarantee.witness)
        .or(body.witness);
    Compared {
        outcome,
        reason,
        obligations: Some(obligations),
        witness,
        refusal: refusal.filter(|_| reason == Some(Reason::OutsideFragment)),
        wider,
        ..shown
    }
}

/// What a report says of one obligation.
struct Found {
    status: Status,
    witness: Option<Witness>,
    refusal: Option<Refusal>,
}

impl Found {
    fn bare(status: Status) -> Self {
        Self {
            status,
            witness: None,
            refusal: None,
        }
    }

    /// `key` is the function in the revision that a refusal is about.
    fn of<W>(
        pairs: &Pairs,
        key: &Key,
        (side, verdict): (Side, Verdict<W>),
        witness: impl FnOnce(W) -> Witness,
    ) -> Self {
        let bare = Self::bare(status(&verdict));
        match verdict {
            Verdict::Refuted(found) => Self {
                witness: Some(witness(found)),
                ..bare
            },
            Verdict::Refused(refused) => Self {
                refusal: Some(pairs.refusal(side, key, refused)),
                ..bare
            },
            _ => bare,
        }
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

/// The first failure, if one of them is that, then the first that is open.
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
        _ => Reason::Unproved,
    }
}

/// The arguments with which `side` does not keep its contract, and what comes
/// of them.
fn breach(pairs: &Pairs, side: Side, key: &Key, Breach { input, value }: Breach) -> Witness {
    let gives = value.map_or(Gives::Nothing, Gives::Value);
    let (baseline, candidate) = match side {
        Side::Baseline => (gives, Gives::Unknown),
        Side::Candidate => (Gives::Unknown, gives),
    };
    Witness {
        arguments: pairs.parameters(side, key).into_iter().zip(input).collect(),
        shows: Shows::Behavior {
            baseline,
            candidate,
        },
    }
}
