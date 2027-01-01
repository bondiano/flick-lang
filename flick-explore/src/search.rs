//! Searches the states that a machine can reach for one that breaks a
//! property. The search starts in the initial state and gives every input in
//! every state, those nearest to the start first, so what it finds has no
//! shorter way to it and is the same each time.

use std::collections::HashMap;

use flick_spec::{Channel, Decision, Reader, Term, Unsupported};
use sha2::{Digest, Sha256};

use crate::explored::Explored;
use crate::inputs::{Given, Inputs, MOST, inputs};
use crate::inside::{Followed, Unsettled};
use crate::record::digest;
use crate::scenario::{Answer, Occurrence, undecided};
use crate::spec::{Property, Rule, Spec, given, is_like};
use crate::text::Shown;

mod waits;

pub use waits::{How, Met, Wait, waits};

/// The states a search visits when the spec does not say.
const STATES: usize = 10_000;
/// How long the texts of the states of a search may be together. As values
/// they take up to 150 times as much memory.
const TEXT: usize = 10_000_000;
/// How much of it a spec that asks for more states gets for each.
const TEXT_OF_ONE: usize = 300;

/// What a search of one spec came to.
#[derive(Debug, Clone)]
pub struct Search {
    /// One for each property, in their order.
    pub findings: Vec<Finding>,
    /// The fields whose values the spec gives.
    pub given: Vec<Given>,
    pub stop: Stop,
    /// The first code that kept a decision from being known.
    pub gap: Option<Unsupported>,
    pub reached: Reached,
}

/// The states a search came to and the steps between them, in the order it
/// found them. The first state is the one that it started in.
#[derive(Debug, Clone, Default)]
pub struct Reached {
    /// What was given in each state.
    pub inputs: Vec<(Channel, Term)>,
    /// What is shown of each state. Two that look alike differ in the rest.
    pub states: Vec<Term>,
    /// The states with all that later steps depend on, where that was asked for.
    pub whole: Vec<Term>,
    pub steps: Vec<Move>,
    /// How many of the states got every input: the first ones.
    pub tried: usize,
    /// The number of steps to the furthest state.
    pub depth: usize,
    /// Of all states and steps.
    pub digest: String,
}

/// An accepted input, by its number and those of the two states. Each has a
/// step of its own, also when another leads to the same state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Move {
    pub from: usize,
    pub input: usize,
    pub commands: Vec<Term>,
    pub to: usize,
}

/// Why a search ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stop {
    /// Every input was given in every state that was reached.
    Finished,
    /// The states at `max_depth` got no input.
    Depth,
    /// There are more states than `max_states`.
    States,
    /// The states are too large to keep them all.
    Size,
    /// Every property has a counterexample.
    Settled,
    /// The search has a limit that it cannot have, or the machine starts in a
    /// state that no term says.
    Unstarted,
}

/// What is known of a property, from the most to the least.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Finding {
    /// It holds in every state the machine can reach, or for every step.
    VerifiedFinite,
    /// It holds up to `max_depth`, and for the values that the spec gives.
    CheckedWithinBounds,
    /// It may or may not hold: the search was not complete, for this reason.
    Inconclusive(String),
    /// Code that no term says decides it.
    Unsupported(Unsupported),
    /// The spec asks what no search can do.
    Error(String),
    /// No state is one that it starts in, so it says nothing.
    Vacuous,
    /// These inputs, one after another, lead to where it does not hold.
    Counterexample(Vec<Occurrence>),
    /// This run never comes to where it has to.
    Waits(Wait),
    /// The machine cannot decide this input.
    Unsettled(Box<Unsettled>),
}

impl Finding {
    /// Whether every state and every input was tried.
    pub const fn is_complete(&self) -> bool {
        matches!(self, Finding::VerifiedFinite)
    }

    /// Whether nothing that is found later says more: an input that leads to
    /// where the property does not hold.
    const fn is_last(&self) -> bool {
        matches!(self, Finding::Counterexample(_) | Finding::Unsettled(_))
    }

    /// Whether nothing is wrong as far as the spec asks to look.
    pub const fn is_good(&self) -> bool {
        matches!(self, Finding::VerifiedFinite | Finding::CheckedWithinBounds)
    }
}

/// A state that was reached, and the step that did it first.
struct Node {
    state: Term,
    /// What the machine shows of it.
    shown: Term,
    depth: usize,
    from: Option<Edge>,
}

struct Edge {
    node: usize,
    input: usize,
    commands: Vec<Term>,
}

struct Searcher<'m, 'r, 'a> {
    model: Explored<'m>,
    reader: &'r mut Reader<'a>,
    properties: &'m [Property],
    /// Code that is not known in one state may be in another, so only a
    /// counterexample is the last word.
    findings: Vec<Option<Finding>>,
    inputs: Inputs,
    nodes: Vec<Node>,
    /// How many of them got every input.
    given: usize,
    /// The nodes by the text of their state. States with one text are still
    /// compared.
    known: HashMap<String, Vec<usize>>,
    /// How long the texts are together.
    text: usize,
    steps: Vec<Move>,
    /// Whether the inputs are all that there are.
    exhaustive: bool,
    graph: Sha256,
    /// The first code that kept a decision from being known.
    gap: Option<Unsupported>,
    /// Whether to go on when nothing more is to be found.
    whole: bool,
}

/// Checks the properties of `spec` on every state of `model` that its limits
/// let it reach. `reader` is the one that read the spec.
///
/// A completion is given in every state, also where the machine has asked for
/// no such command: what holds then, holds for the outcomes that do arrive.
pub fn search(model: Explored<'_>, reader: &mut Reader<'_>, spec: &Spec) -> Search {
    searched(model, reader, spec, false)
}

/// The same with every state that the limits allow, also after each property
/// has a counterexample.
pub fn search_whole(model: Explored<'_>, reader: &mut Reader<'_>, spec: &Spec) -> Search {
    searched(model, reader, spec, true)
}

fn searched(model: Explored<'_>, reader: &mut Reader<'_>, spec: &Spec, whole: bool) -> Search {
    let inputs = inputs(model, &spec.domains);
    let sampled = inputs.given.iter().any(|given| !given.complete);
    let mut searcher = Searcher {
        model,
        reader,
        properties: &spec.properties,
        findings: vec![None; spec.properties.len()],
        exhaustive: !sampled && inputs.missing.is_empty() && inputs.crowded.is_empty(),
        inputs,
        nodes: Vec::new(),
        given: 0,
        known: HashMap::new(),
        text: 0,
        steps: Vec::new(),
        graph: Sha256::new(),
        gap: None,
        whole,
    };
    let (stop, rest) = match limits(spec) {
        Err(what) => (Stop::Unstarted, Finding::Error(what)),
        Ok((depth, states)) => {
            let stop = match model.show(searcher.reader, model.initial()) {
                Ok(shown) => {
                    searcher.reach(model.initial().clone(), shown, None);
                    searcher.run(depth, states)
                }
                Err(why) => {
                    searcher.gap = Some(why);
                    Stop::Unstarted
                }
            };
            searcher.wait(stop, spec);
            (stop, searcher.rest(stop, states))
        }
    };
    let findings = searcher.findings.into_iter();
    let depth = searcher.nodes.last().map_or(0, |node| node.depth);
    let nodes = searcher.nodes.into_iter();
    let (whole, states) = nodes
        .map(|node| (whole.then_some(node.state), node.shown))
        .unzip::<_, _, Vec<_>, Vec<_>>();
    Search {
        findings: findings
            .map(|f| f.unwrap_or_else(|| rest.clone()))
            .collect(),
        given: searcher.inputs.given,
        stop,
        gap: searcher.gap,
        reached: Reached {
            tried: searcher.given,
            inputs: searcher.inputs.all,
            depth,
            states,
            whole: whole.into_iter().flatten().collect(),
            steps: searcher.steps,
            digest: format!("{:x}", searcher.graph.finalize()),
        },
    }
}

/// `max_depth` and `max_states`.
pub fn limits(spec: &Spec) -> Result<(Option<usize>, usize), String> {
    let depth = spec.depth.map(usize::try_from).transpose();
    let depth = depth.map_err(|_| "`max_depth` is less than zero".to_owned())?;
    match spec.states.map(usize::try_from) {
        None => Ok((depth, STATES)),
        Some(Ok(states @ 1..)) => Ok((depth, states)),
        Some(_) => Err("`max_states` is less than one".into()),
    }
}

impl Searcher<'_, '_, '_> {
    fn run(&mut self, depth: Option<usize>, states: usize) -> Stop {
        let mut next = 0;
        while next < self.nodes.len() {
            // the nodes after it are as far as it, or further
            if depth.is_some_and(|depth| self.nodes[next].depth >= depth) {
                return Stop::Depth;
            }
            let mut goes_on = false;
            for input in 0..self.inputs.all.len() {
                let settled =
                    |found: &Option<Finding>| found.as_ref().is_some_and(Finding::is_last);
                if !self.whole && self.findings.iter().all(settled) {
                    return Stop::Settled;
                }
                match self.give(next, input, states) {
                    Ok(to) => goes_on |= to != next,
                    Err(stop) => return stop,
                }
            }
            if !goes_on {
                self.ends(next);
            }
            next += 1;
            self.given = next;
        }
        Stop::Finished
    }

    /// Gives the model an input in the state of a node. Gives the node where
    /// that leads: a refused input leaves the state.
    fn give(&mut self, node: usize, input: usize, states: usize) -> Result<usize, Stop> {
        self.settles(node, input);
        let (channel, given) = &self.inputs.all[input];
        let state = &self.nodes[node].state;
        let decided = self.model.decide(self.reader, *channel, state, given);
        let taken = decided.and_then(|decision| match decision {
            Decision::Rejected(_) => Ok(None),
            Decision::Accepted { state, commands } => {
                let shown = self.model.show(self.reader, &state)?;
                Ok(Some((state, shown, commands)))
            }
        });
        let (state, shown, commands) = match taken {
            Ok(Some(taken)) => taken,
            Ok(None) => return Ok(node),
            Err(why) => {
                self.gap.get_or_insert(why);
                return Ok(node);
            }
        };
        let edge = Edge {
            node,
            input,
            commands,
        };
        self.check(false, &shown, Some(&edge));
        let same = self.known.get(&state.to_string()).into_iter().flatten();
        let same = same.copied().find(|&i| self.nodes[i].state == state);
        let to = same.unwrap_or(self.nodes.len());
        (self.graph).update(format!("{} {} {to}\n", edge.node, edge.input));
        for command in &edge.commands {
            self.graph.update(digest(command));
        }
        if same.is_none() && self.nodes.len() >= states {
            return Err(Stop::States);
        }
        if same.is_none() && self.text > TEXT.max(states.saturating_mul(TEXT_OF_ONE)) {
            return Err(Stop::Size);
        }
        self.steps.push(Move {
            from: edge.node,
            input: edge.input,
            commands: edge.commands.clone(),
            to,
        });
        if same.is_none() {
            self.reach(state, shown, Some(edge));
        }
        Ok(to)
    }

    /// Follows the internal events of an input, where that is asked for.
    fn settles(&mut self, node: usize, input: usize) {
        let mut asked = self.properties.iter().zip(&self.findings);
        let open = asked.position(|(property, found)| {
            matches!(property.rule, Rule::Settles) && !found.as_ref().is_some_and(Finding::is_last)
        });
        let (channel, given) = &self.inputs.all[input];
        let of = &self.nodes[node];
        let Some((open, followed)) = open.and_then(|open| {
            let followed = self.model.followed(*channel, &of.state, given)?;
            Some((open, followed))
        }) else {
            return;
        };
        let found = match followed {
            Err(why) => Finding::Unsupported(why),
            Ok(Followed {
                inside,
                fault: Some(fault),
                ..
            }) => Finding::Unsettled(Box::new(Unsettled {
                way: self.way(&of.shown, of.from.as_ref()),
                shown: of.shown.clone(),
                channel: *channel,
                input: given.clone(),
                inside,
                fault,
            })),
            Ok(followed) if !followed.known => Finding::Inconclusive(format!(
                "`{given}` in `{}` runs more than {} rules, and none of the states it comes to is there twice",
                Shown(&of.shown),
                followed.inside.len()
            )),
            Ok(_) => return,
        };
        self.found(open, found);
    }

    /// No input led from this node to another one. That is a fault, unless
    /// nothing more has to happen there.
    fn ends(&mut self, node: usize) {
        // an input that no term decides may lead on
        if self.gap.is_some() {
            return;
        }
        for (i, property) in self.properties.iter().enumerate() {
            let Rule::GoesOn = property.rule else {
                continue;
            };
            let Explored::System(system) = self.model else {
                continue;
            };
            let done = system.done(self.reader, &self.nodes[node].state);
            let Node { shown, from, .. } = &self.nodes[node];
            let found = match done.as_bool() {
                Some(true) => continue,
                Some(false) if self.exhaustive => {
                    Finding::Counterexample(self.way(shown, from.as_ref()))
                }
                Some(false) => Finding::Inconclusive(format!(
                    "no value that was tried leads on from `{}`",
                    Shown(shown)
                )),
                None => Finding::Unsupported(undecided(&done, property.at)),
            };
            self.found(i, found);
        }
    }

    fn reach(&mut self, state: Term, shown: Term, from: Option<Edge>) {
        self.check(true, &shown, from.as_ref());
        self.graph.update(digest(&state));
        let text = state.to_string();
        self.text += text.len();
        let known = self.known.entry(text).or_default();
        known.push(self.nodes.len());
        let before = from.as_ref().map(|edge| self.nodes[edge.node].depth);
        self.nodes.push(Node {
            state,
            shown,
            depth: before.map_or(0, |depth| depth + 1),
            from,
        });
    }

    /// Asks the properties of a state, or those of a step, that have no
    /// counterexample so far. `shown` is what the machine shows after the
    /// step.
    fn check(&mut self, of_state: bool, shown: &Term, edge: Option<&Edge>) {
        for (i, property) in self.properties.iter().enumerate() {
            if self.findings[i].as_ref().is_some_and(Finding::is_last) {
                continue;
            }
            let holds = match (&property.rule, edge) {
                (Rule::Always(ways), _) if of_state => is_like(self.reader, ways, shown),
                (Rule::Each(holds), Some(edge)) if !of_state => {
                    let given = asked(property, &self.taken(shown, edge));
                    self.reader.holds(holds, given)
                }
                _ => continue,
            };
            let found = match holds.as_bool() {
                Some(true) => continue,
                Some(false) => Finding::Counterexample(self.way(shown, edge)),
                None => Finding::Unsupported(undecided(&holds, property.at)),
            };
            self.found(i, found);
        }
    }

    /// Keeps a counterexample over anything else, and else what came first.
    fn found(&mut self, property: usize, finding: Finding) {
        let known = &mut self.findings[property];
        let is_last = known.as_ref().is_some_and(Finding::is_last);
        if known.is_none() || !is_last && finding.is_last() {
            *known = Some(finding);
        }
    }

    /// A step to a state that shows `after`.
    fn taken(&self, after: &Term, edge: &Edge) -> Occurrence {
        let (channel, input) = &self.inputs.all[edge.input];
        Occurrence {
            channel: *channel,
            input: input.clone(),
            command: None,
            before: self.nodes[edge.node].shown.clone(),
            after: after.clone(),
            answer: Answer::Accepted(edge.commands.clone()),
            inside: Vec::new(),
        }
    }

    /// The same step with the rules that ran for it.
    fn explained(&self, after: &Term, edge: &Edge) -> Occurrence {
        let step = self.taken(after, edge);
        let state = &self.nodes[edge.node].state;
        let inside = self.model.inside(step.channel, state, &step.input);
        Occurrence { inside, ..step }
    }

    /// The steps that lead over `last` to a state that shows `after`.
    fn way(&self, after: &Term, last: Option<&Edge>) -> Vec<Occurrence> {
        let mut way = Vec::new();
        let (mut after, mut edge) = (after, last);
        while let Some(step) = edge {
            way.push(self.explained(after, step));
            let before = &self.nodes[step.node];
            (after, edge) = (&before.shown, before.from.as_ref());
        }
        way.reverse();
        way
    }

    /// What is known of the properties without a finding of their own.
    fn rest(&self, stop: Stop, states: usize) -> Finding {
        if let Some(why) = &self.gap {
            return Finding::Unsupported(why.clone());
        }
        if stop == Stop::States {
            let what = format!("the machine has more than {states} states: raise `max_states`");
            return Finding::Inconclusive(what);
        }
        if stop == Stop::Size {
            let what = "the states are too large to keep them all: raise `max_states` for more room, or give a `max_depth`";
            return Finding::Inconclusive(what.into());
        }
        let inputs = &self.inputs;
        if !inputs.missing.is_empty() {
            let what = format!(
                "nothing says which values to try for `{}`: `event_domain` gives them to a field of a record",
                inputs.missing.join("`, `")
            );
            return Finding::Inconclusive(what);
        }
        if !inputs.crowded.is_empty() {
            let what = format!(
                "more than {MOST} combinations of values for `{}`: `event_domain` gives a field fewer",
                inputs.crowded.join("`, `")
            );
            return Finding::Inconclusive(what);
        }
        if stop == Stop::Depth || inputs.given.iter().any(|given| !given.complete) {
            return Finding::CheckedWithinBounds;
        }
        Finding::VerifiedFinite
    }
}

/// What a property of a step gets of it.
pub fn asked(property: &Property, step: &Occurrence) -> Vec<Term> {
    let commands = match &step.answer {
        Answer::Accepted(commands) => commands.clone(),
        _ => Vec::new(),
    };
    vec![
        step.before.clone(),
        given(&property.module, step.channel, step.input.clone()),
        step.after.clone(),
        Term::List(commands),
    ]
}
