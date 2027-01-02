//! Which calls a reduction spends its budget on. Every charge goes to the
//! call that is running then: a tail call is charged for itself, although it
//! runs in place of its caller; an argument is charged where it is written,
//! not where it is first needed; a result kept from an equal call is charged
//! to the call that reads it. Nothing here decides what a reduction does.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::{BudgetKind, EvalStats, Fuel};
use crate::types::ty::{Body, Fun, Term};

/// The most places one report names; the others are added up.
pub const MAX_CALLS: usize = 32;

/// Where calls are written.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum CostPlace {
    /// The expression being reduced.
    Expression,
    /// One call, by its bytes, in the `type let` `name` of the module being
    /// checked.
    Call { name: String, at: [u32; 2] },
    /// All calls in the body of a `type let` of another module, whose
    /// interface keeps only where its name is.
    Body {
        module: String,
        name: String,
        at: Option<[u32; 2]>,
    },
}

/// What the calls written at one place took. Its depth is how many of them
/// were unfinished at once.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallCost {
    pub place: CostPlace,
    pub stats: EvalStats,
}

/// The costs of one reduction: its most expensive places, and the rest.
/// Together they are what the reduction was charged.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CostReport {
    pub calls: Vec<CallCost>,
    pub other: EvalStats,
}

#[derive(Debug)]
struct Place {
    cost: CallCost,
    unfinished: u32,
}

/// Its size is bounded by the text of the bodies that ran, not by the run.
#[derive(Debug)]
pub(super) struct Profile {
    places: Vec<Place>,
    /// The place of each call of the bodies that ran, by the address of its
    /// argument: a suspended copy of the call shares it, and the environment
    /// holds the bodies through the goal.
    calls: HashMap<usize, usize>,
    bodies: HashSet<usize>,
    /// The place charged now.
    running: usize,
    /// The place of the unfinished call of the innermost frame.
    open: Option<usize>,
    /// The place of the call that the last term evaluated to.
    made: Option<usize>,
    /// The place of the call that gave the last value.
    gave: Option<usize>,
    /// What the places hold already.
    counted: EvalStats,
}

/// What a frame changes and gives back.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Frame {
    running: usize,
    open: Option<usize>,
}

impl Profile {
    fn new() -> Self {
        Profile {
            places: vec![Place::of(CostPlace::Expression)],
            calls: HashMap::new(),
            bodies: HashSet::new(),
            running: 0,
            open: None,
            made: None,
            gave: None,
            counted: EvalStats::default(),
        }
    }

    /// Charges what was spent since the last switch, then runs `place`.
    fn switch(&mut self, spent: &EvalStats, place: usize) {
        let stats = &mut self.places[self.running].cost.stats;
        stats.add_since(spent, &self.counted);
        self.counted = *spent;
        self.running = place;
    }

    fn open(&mut self, call: Option<usize>) {
        if let Some(done) = self.open.take() {
            self.places[done].unfinished -= 1;
        }
        if let Some(place) = call {
            let place = &mut self.places[place];
            place.unfinished += 1;
            let deepest = &mut place.cost.stats.max_depth_seen;
            *deepest = place.unfinished.max(*deepest);
        }
        self.open = call;
    }

    fn call_of(&self, term: &Term) -> Option<usize> {
        let Term::App(_, argument) = term else {
            return None;
        };
        self.calls.get(&address(argument)).copied()
    }
}

impl Place {
    fn of(place: CostPlace) -> Self {
        Place {
            cost: CallCost {
                place,
                stats: EvalStats::default(),
            },
            unfinished: 0,
        }
    }
}

fn address<T>(shared: &Arc<T>) -> usize {
    Arc::as_ptr(shared) as usize
}

/// The arguments of the calls in `term`, each call before its parts, as
/// [`Body::calls`] has their places.
fn arguments<'t>(term: &'t Term, out: &mut Vec<&'t Arc<Term>>) {
    match term {
        Term::Var(_) | Term::Let { .. } | Term::Builtin(_) | Term::Ty(..) | Term::Lit(_) => {}
        Term::List(items) | Term::Tuple(items) => items.iter().for_each(|t| arguments(t, out)),
        Term::Lam(lam) => arguments(&lam.body, out),
        Term::App(f, argument) => {
            out.push(argument);
            arguments(f, out);
            arguments(argument, out);
        }
        Term::Local(_, a, b) | Term::Op(_, a, b, _) => {
            arguments(a, out);
            arguments(b, out);
        }
        Term::If(condition, yes, no) => {
            for part in [condition, yes, no] {
                arguments(part, out);
            }
        }
        Term::Match(subject, arms) => {
            arguments(subject, out);
            for (_, body) in arms {
                arguments(body, out);
            }
        }
    }
}

impl Fuel<'_> {
    /// Also records which calls the budget goes to.
    #[must_use]
    pub(in crate::types) fn profiled(mut self) -> Self {
        self.profile = Some(Box::new(Profile::new()));
        self
    }

    /// Learns the calls of `body`, the `type let` `name` of `module`, before
    /// it runs. `own` says that it is one of the module being checked.
    pub(super) fn run_body(&mut self, module: &str, name: &str, body: &Arc<Body>, own: bool) {
        let Some(profile) = &mut self.profile else {
            return;
        };
        if !profile.bodies.insert(address(body)) {
            return;
        }
        let mut found = Vec::new();
        arguments(&body.term, &mut found);
        if own && found.len() == body.calls.len() {
            for (argument, at) in found.into_iter().zip(&body.calls) {
                profile
                    .calls
                    .insert(address(argument), profile.places.len());
                profile.places.push(Place::of(CostPlace::Call {
                    name: name.to_owned(),
                    at: *at,
                }));
            }
        } else if !found.is_empty() {
            let place = profile.places.len();
            let calls = found.into_iter().map(|argument| (address(argument), place));
            profile.calls.extend(calls);
            profile.places.push(Place::of(CostPlace::Body {
                module: module.to_owned(),
                name: name.to_owned(),
                at: body.at,
            }));
        }
    }

    /// The last term evaluated to `term` itself, a call that has not run, or
    /// to something else.
    #[inline]
    pub(super) fn made(&mut self, term: Option<&Term>) {
        if let Some(profile) = &mut self.profile {
            profile.made = term.and_then(|term| profile.call_of(term));
        }
    }

    #[inline]
    pub(super) fn enter_frame(&mut self) -> Frame {
        self.profile
            .as_mut()
            .map_or_else(Frame::default, |p| Frame {
                running: p.running,
                open: p.open.take(),
            })
    }

    #[inline]
    pub(super) fn leave_frame(&mut self, outer: Frame) {
        if let Some(profile) = &mut self.profile {
            profile.gave = profile.open;
            profile.made = None;
            profile.open(None);
            profile.open = outer.open;
            profile.switch(&self.stats, outer.running);
        }
    }

    /// `fun` is about to run in the frame that `outer` entered. What has no
    /// place of its own is charged where the frame is.
    #[inline]
    pub(super) fn run_call(&mut self, fun: &Fun, outer: Frame) {
        if let Some(profile) = &mut self.profile {
            let call = match fun {
                Fun::Thunk { term, .. } => profile.call_of(term),
                _ => profile.made.take(),
            };
            profile.switch(&self.stats, call.unwrap_or(outer.running));
            profile.open(call);
        }
    }

    /// The parts of the value just given are reduced for the call that gave
    /// it, which stays unfinished until they are.
    #[inline]
    pub(super) fn run_parts(&mut self) {
        if let Some(profile) = &mut self.profile
            && let Some(call) = profile.gave.take()
        {
            profile.switch(&self.stats, call);
            profile.open(Some(call));
        }
    }

    /// The `most` places that spent most of `by`, or `None` when nothing was
    /// recorded.
    pub(in crate::types) fn costs(&mut self, by: BudgetKind, most: usize) -> Option<CostReport> {
        let profile = self.profile.as_mut()?;
        profile.switch(&self.stats, profile.running);
        let mut calls: Vec<CallCost> = profile
            .places
            .iter()
            .map(|place| place.cost.clone())
            .filter(|cost| cost.stats != EvalStats::default())
            .collect();
        calls.sort_by(|a, b| {
            let spent = |cost: &CallCost| cost.stats.spent(by);
            spent(b).cmp(&spent(a)).then_with(|| a.place.cmp(&b.place))
        });
        let mut other = EvalStats::default();
        for rest in calls.drain(most.min(MAX_CALLS).min(calls.len())..) {
            other.add_since(&rest.stats, &EvalStats::default());
            other.max_depth_seen = other.max_depth_seen.max(rest.stats.max_depth_seen);
        }
        Some(CostReport { calls, other })
    }
}
