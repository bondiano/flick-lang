//! Two machines side by side: the second may keep its states in another form,
//! and has to decide every input as the first does.
//!
//! What it compares is the whole of a decision: accepted or refused, why, the
//! commands in their order, what is shown of the next state, and the next
//! state itself. The two next states cannot be equal, so they have to stand
//! for each other, one for one, wherever the machines come to them.

use std::collections::HashMap;
use std::fmt;

use flick_spec::{Channel, Decision, Reader, Term, Unsupported};
use serde::{Deserialize, Serialize};

use crate::explored::Explored;
use crate::inputs::{inputs, is_never};
use crate::record::digest;

/// The decisions that one comparison may take, of both machines together.
pub const DECISIONS: usize = 200_000;

/// Two states that stand for each other, by the digests of their values.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pair {
    pub reference: String,
    pub candidate: String,
}

/// That a machine decides as another one does, in every state that the two can
/// reach and for every input that there is.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Simulation {
    /// All states that are reached, sorted.
    pub pairs: Vec<Pair>,
    /// How many inputs each of them was given.
    pub inputs: usize,
    /// How many of these were accepted, over all states.
    pub accepted: usize,
}

/// Why nothing is known, or what is wrong.
#[derive(Debug, Clone, PartialEq)]
pub enum Unlike {
    /// The two cannot be compared on all inputs and states.
    Unsupported(Unsupported),
    /// The inputs with these fields have more values than can be tried.
    Endless(Vec<String>),
    /// More decisions than [`DECISIONS`].
    Exhausted,
    /// They take inputs of other types.
    Inputs,
    /// They ask for other commands when they start, or show another state.
    Start,
    /// They differ on the last input of this run.
    Differs(Box<Difference>),
    /// After this run, one state of one machine stands for two of the other.
    Merged(Vec<Term>),
    /// The claim has a pair that is never reached, or misses one that is.
    Claim { missing: usize, unreached: usize },
}

/// One input that the two decide differently.
#[derive(Debug, Clone, PartialEq)]
pub struct Difference {
    /// The inputs from the start on, this one the last.
    pub run: Vec<Term>,
    pub reference: Decision,
    pub candidate: Decision,
}

impl Simulation {
    /// Compares `candidate` with `reference`, from their first states on.
    ///
    /// # Errors
    ///
    /// When one input is decided differently, or not all can be tried.
    pub fn find(
        reader: &mut Reader<'_>,
        reference: Explored<'_>,
        candidate: Explored<'_>,
    ) -> Result<Self, Unlike> {
        let (walk, accepted) = Walk::new(reader, reference, candidate)?;
        let inputs = walk.inputs.len();
        let digests = |known: HashMap<String, usize>| {
            let mut digests: Vec<_> = known.into_iter().collect();
            digests.sort_by_key(|(_, node)| *node);
            digests.into_iter().map(|(digest, _)| digest)
        };
        let [reference, candidate] = walk.known.map(digests);
        let pairs = reference.zip(candidate);
        let mut pairs: Vec<Pair> = pairs
            .map(|(reference, candidate)| Pair {
                reference,
                candidate,
            })
            .collect();
        pairs.sort();
        Ok(Self {
            pairs,
            inputs,
            accepted,
        })
    }

    /// Whether the two machines are still what the simulation says of them. It
    /// is found again, and nothing of it is believed.
    ///
    /// # Errors
    ///
    /// As [`Simulation::find`], and when this one claims something else.
    pub fn check(
        &self,
        reader: &mut Reader<'_>,
        reference: Explored<'_>,
        candidate: Explored<'_>,
    ) -> Result<(), Unlike> {
        let found = Self::find(reader, reference, candidate)?;
        if *self == found {
            return Ok(());
        }
        let lacks = |one: &Self, other: &Self| {
            let of = one.pairs.iter();
            of.filter(|pair| !other.pairs.contains(pair)).count()
        };
        Err(Unlike::Claim {
            missing: lacks(&found, self),
            unreached: lacks(self, &found),
        })
    }
}

/// Every state that a machine can reach, the first one first.
///
/// # Errors
///
/// When not every state and input can be tried.
pub fn states(reader: &mut Reader<'_>, model: Explored<'_>) -> Result<Vec<Term>, Unlike> {
    let (walk, _) = Walk::new(reader, model, model)?;
    Ok(walk
        .nodes
        .into_iter()
        .map(
            |Node {
                 states: [state, _], ..
             }| state,
        )
        .collect())
}

/// A pair of states, and the input that led there from an earlier one.
struct Node {
    states: [Term; 2],
    from: Option<(usize, usize)>,
}

struct Walk<'m> {
    models: [Explored<'m>; 2],
    inputs: Vec<(Channel, Term)>,
    nodes: Vec<Node>,
    /// The nodes by the digest of a state, of each machine.
    known: [HashMap<String, usize>; 2],
}

impl<'m> Walk<'m> {
    fn new(
        reader: &mut Reader<'_>,
        reference: Explored<'m>,
        candidate: Explored<'m>,
    ) -> Result<(Self, usize), Unlike> {
        // a machine that waits for no answer may stand beside a bare model
        let taken = |model: Explored<'_>| -> Vec<_> {
            let all = model.inputs().into_iter();
            all.filter(|(_, ty)| !is_never(ty))
                .map(|(channel, ty)| (channel, ty.clone()))
                .collect()
        };
        if taken(reference) != taken(candidate) {
            return Err(Unlike::Inputs);
        }
        let given = inputs(reference, &[]);
        let untried = given.untried();
        if !untried.is_empty() {
            return Err(Unlike::Endless(untried));
        }
        let mut walk = Walk {
            models: [reference, candidate],
            inputs: given.all,
            nodes: Vec::new(),
            known: Default::default(),
        };
        let accepted = walk.run(reader)?;
        Ok((walk, accepted))
    }

    /// Goes to every pair of states. Gives how many inputs were accepted.
    fn run(&mut self, reader: &mut Reader<'_>) -> Result<usize, Unlike> {
        let [asked, other] = self.models.map(Explored::asked);
        let first = self.models.map(|model| model.initial().clone());
        let same = same(
            &Term::List(asked.map_err(Unlike::Unsupported)?),
            &Term::List(other.map_err(Unlike::Unsupported)?),
        );
        if !same || !self.looks_same(reader, &first)? {
            return Err(Unlike::Start);
        }
        self.reach(first, None);
        let (mut next, mut accepted) = (0, 0);
        while next < self.nodes.len() {
            if (next + 1) * self.inputs.len() * 2 > DECISIONS {
                return Err(Unlike::Exhausted);
            }
            for input in 0..self.inputs.len() {
                accepted += usize::from(self.step(reader, (next, input))?);
            }
            next += 1;
        }
        Ok(accepted)
    }

    /// Whether the input is accepted by both. An error when only one does, or
    /// when they do it differently.
    fn step(&mut self, reader: &mut Reader<'_>, at: (usize, usize)) -> Result<bool, Unlike> {
        let (channel, input) = &self.inputs[at.1];
        let states = &self.nodes[at.0].states;
        let mut decide = |i: usize| {
            let decided = self.models[i].decide(reader, *channel, &states[i], input);
            decided.map_err(Unlike::Unsupported)
        };
        let (reference, candidate) = (decide(0)?, decide(1)?);
        let next = match (&reference, &candidate) {
            (Decision::Rejected(why), Decision::Rejected(other)) if same(why, other) => {
                return Ok(false);
            }
            (
                Decision::Accepted { state, commands },
                Decision::Accepted {
                    state: other,
                    commands: asked,
                },
            ) if same(&Term::List(commands.clone()), &Term::List(asked.clone())) => {
                Some([state.clone(), other.clone()])
            }
            _ => None,
        };
        if let Some(next) = next
            && self.looks_same(reader, &next)?
        {
            return if self.reach(next, Some(at)) {
                Ok(true)
            } else {
                Err(Unlike::Merged(self.way(at)))
            };
        }
        Err(Unlike::Differs(Box::new(Difference {
            run: self.way(at),
            reference,
            candidate,
        })))
    }

    fn looks_same(&self, reader: &mut Reader<'_>, states: &[Term; 2]) -> Result<bool, Unlike> {
        let mut show = |i: usize| self.models[i].show(reader, &states[i]);
        let shown = show(0).and_then(|one| Ok((one, show(1)?)));
        let (one, other) = shown.map_err(Unlike::Unsupported)?;
        Ok(same(&one, &other))
    }

    /// Takes two states for a pair. False when one of them has another partner.
    fn reach(&mut self, states: [Term; 2], from: Option<(usize, usize)>) -> bool {
        let [one, other] = [digest(&states[0]), digest(&states[1])];
        match (self.known[0].get(&one), self.known[1].get(&other)) {
            (None, None) => {
                let node = self.nodes.len();
                self.known[0].insert(one, node);
                self.known[1].insert(other, node);
                self.nodes.push(Node { states, from });
                true
            }
            (one, other) => one == other,
        }
    }

    /// The inputs from the start to this one.
    fn way(&self, last: (usize, usize)) -> Vec<Term> {
        let mut way = Vec::new();
        let mut at = Some(last);
        while let Some((node, input)) = at {
            way.push(self.inputs[input].1.clone());
            at = self.nodes[node].from;
        }
        way.reverse();
        way
    }
}

/// Whether two values are one. A float is one by its bits.
pub fn same(one: &Term, other: &Term) -> bool {
    digest(one) == digest(other)
}

fn said(decision: &Decision) -> String {
    match decision {
        Decision::Accepted { state, commands } => {
            let commands = Term::List(commands.clone());
            format!("accepted to {state} with {commands}")
        }
        Decision::Rejected(why) => format!("rejected as {why}"),
    }
}

impl fmt::Display for Unlike {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let run = |f: &mut fmt::Formatter<'_>, run: &[Term]| {
            let steps: Vec<_> = run.iter().map(ToString::to_string).collect();
            write!(f, "after {}", steps.join(", "))
        };
        match self {
            Self::Unsupported(why) => f.write_str(&why.what),
            Self::Endless(fields) => {
                write!(f, "not every value can be tried of {}", fields.join(", "))
            }
            Self::Exhausted => write!(f, "more than {DECISIONS} decisions"),
            Self::Inputs => f.write_str("the two take inputs of other types"),
            Self::Start => f.write_str("the two start differently"),
            Self::Differs(found) => {
                f.write_str("the two decide differently ")?;
                run(f, &found.run)?;
                let [reference, candidate] = [&found.reference, &found.candidate].map(said);
                write!(f, ": {reference}, and the other {candidate}")
            }
            Self::Merged(way) => {
                f.write_str("one state stands for two of the other machine ")?;
                run(f, way)
            }
            Self::Claim { missing, unreached } => write!(
                f,
                "the claim misses {missing} of the states that are reached, and has {unreached} that are not"
            ),
        }
    }
}
