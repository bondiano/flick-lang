//! Searches the states that a machine can reach for one that breaks a
//! property. The search starts in the initial state and gives every input in
//! every state, those nearest to the start first, so what it finds has no
//! shorter way to it and is the same each time.

use std::collections::HashMap;
use std::mem;

use flick_spec::{Channel, Con, Decision, Machine, Place, Reader, Term, Unsupported};

use crate::inputs::{Given, Inputs, MOST, inputs};
use crate::scenario::{Answer, Occurrence, undecided};
use crate::spec::{Property, Rule, Spec};

/// The states a search visits when the spec does not say.
const STATES: usize = 10_000;
/// How long the texts of the states of a search may be together. As values
/// they take up to 150 times as much memory.
const TEXT: usize = 10_000_000;

/// What a search of one spec came to.
#[derive(Debug, Clone)]
pub struct Search {
    /// One for each property, in their order.
    pub findings: Vec<Finding>,
    /// The fields whose values the spec gives.
    pub given: Vec<Given>,
    /// How many inputs were given in each state.
    pub inputs: usize,
    pub states: usize,
    /// How many of them the machine accepted.
    pub steps: usize,
    /// The number of steps to the furthest state.
    pub depth: usize,
    pub stop: Stop,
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
    /// These inputs, one after another, lead to where it does not hold.
    Counterexample(Vec<Occurrence>),
}

impl Finding {
    /// Whether every state and every input was tried.
    pub const fn is_complete(&self) -> bool {
        matches!(self, Finding::VerifiedFinite)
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
    machine: &'m Machine,
    reader: &'r mut Reader<'a>,
    properties: &'m [Property],
    /// Code that is not known in one state may be in another, so only a
    /// counterexample is the last word.
    findings: Vec<Option<Finding>>,
    inputs: Vec<(Channel, Term)>,
    nodes: Vec<Node>,
    /// The nodes by the text of their state. States with one text are still
    /// compared.
    known: HashMap<String, Vec<usize>>,
    /// How long the texts are together.
    text: usize,
    steps: usize,
    /// The first code that kept a decision from being known.
    gap: Option<Unsupported>,
}

/// Checks the properties of `spec` on every state of `machine` that its
/// limits let it reach. `reader` is the one that read the spec.
///
/// A completion is given in every state, also where the machine has asked for
/// no such command: what holds then, holds for the outcomes that do arrive.
pub fn search(machine: &Machine, reader: &mut Reader<'_>, spec: &Spec) -> Search {
    let mut inputs = inputs(machine, &spec.domains);
    let mut searcher = Searcher {
        machine,
        reader,
        properties: &spec.properties,
        findings: vec![None; spec.properties.len()],
        inputs: mem::take(&mut inputs.all),
        nodes: Vec::new(),
        known: HashMap::new(),
        text: 0,
        steps: 0,
        gap: None,
    };
    let (stop, rest) = match limits(spec) {
        Err(what) => (Stop::Unstarted, Finding::Error(what)),
        Ok((depth, states)) => {
            let stop = match machine.show(&machine.initial) {
                Ok(shown) => {
                    searcher.reach(machine.initial.clone(), shown, None);
                    searcher.run(depth, states)
                }
                Err(why) => {
                    searcher.gap = Some(why);
                    Stop::Unstarted
                }
            };
            (stop, searcher.rest(stop, states, &inputs))
        }
    };
    let findings = searcher.findings.into_iter();
    Search {
        findings: findings
            .map(|f| f.unwrap_or_else(|| rest.clone()))
            .collect(),
        given: inputs.given,
        inputs: searcher.inputs.len(),
        states: searcher.nodes.len(),
        steps: searcher.steps,
        depth: searcher.nodes.last().map_or(0, |node| node.depth),
        stop,
    }
}

/// `max_depth` and `max_states`.
fn limits(spec: &Spec) -> Result<(Option<usize>, usize), String> {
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
            for input in 0..self.inputs.len() {
                let settled = |found: &_| matches!(found, Some(Finding::Counterexample(_)));
                if self.findings.iter().all(settled) {
                    return Stop::Settled;
                }
                if let Err(stop) = self.give(next, input, states) {
                    return stop;
                }
            }
            next += 1;
        }
        Stop::Finished
    }

    /// Gives the machine an input in the state of a node.
    fn give(&mut self, node: usize, input: usize, states: usize) -> Result<(), Stop> {
        let (channel, given) = &self.inputs[input];
        let decided = (self.machine).decide(*channel, &self.nodes[node].state, given);
        let taken = decided.and_then(|decision| match decision {
            Decision::Rejected(_) => Ok(None),
            Decision::Accepted { state, commands } => {
                let shown = self.machine.show(&state)?;
                Ok(Some((state, shown, commands)))
            }
        });
        let (state, shown, commands) = match taken {
            Ok(Some(taken)) => taken,
            Ok(None) => return Ok(()),
            Err(why) => {
                self.gap.get_or_insert(why);
                return Ok(());
            }
        };
        self.steps += 1;
        let edge = Edge {
            node,
            input,
            commands,
        };
        self.check(false, &shown, Some(&edge));
        let same = self.known.get(&state.to_string());
        if same.is_some_and(|same| same.iter().any(|&i| self.nodes[i].state == state)) {
            return Ok(());
        }
        if self.nodes.len() >= states {
            return Err(Stop::States);
        }
        if self.text > TEXT {
            return Err(Stop::Size);
        }
        self.reach(state, shown, Some(edge));
        Ok(())
    }

    fn reach(&mut self, state: Term, shown: Term, from: Option<Edge>) {
        self.check(true, &shown, from.as_ref());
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
            if matches!(self.findings[i], Some(Finding::Counterexample(_))) {
                continue;
            }
            let holds = match (&property.rule, edge) {
                (Rule::Always(holds), _) if of_state => {
                    self.reader.holds(holds, vec![shown.clone()])
                }
                (Rule::Each(holds), Some(edge)) if !of_state => {
                    let given = asked(property, &self.taken(shown, edge));
                    self.reader.holds(holds, given)
                }
                _ => continue,
            };
            match holds.as_bool() {
                Some(true) => {}
                Some(false) => {
                    self.findings[i] = Some(Finding::Counterexample(self.way(shown, edge)));
                }
                None => {
                    let why = undecided(&holds, property.at);
                    self.findings[i].get_or_insert(Finding::Unsupported(why));
                }
            }
        }
    }

    /// A step to a state that shows `after`.
    fn taken(&self, after: &Term, edge: &Edge) -> Occurrence {
        let (channel, input) = &self.inputs[edge.input];
        Occurrence {
            channel: *channel,
            input: input.clone(),
            command: None,
            before: self.nodes[edge.node].shown.clone(),
            after: after.clone(),
            answer: Answer::Accepted(edge.commands.clone()),
        }
    }

    /// The steps that lead over `last` to a state that shows `after`.
    fn way(&self, after: &Term, last: Option<&Edge>) -> Vec<Occurrence> {
        let mut way = Vec::new();
        let (mut after, mut edge) = (after, last);
        while let Some(step) = edge {
            way.push(self.taken(after, step));
            let before = &self.nodes[step.node];
            (after, edge) = (&before.shown, before.from.as_ref());
        }
        way.reverse();
        way
    }

    /// What is known of the properties without a finding of their own.
    fn rest(&mut self, stop: Stop, states: usize, inputs: &Inputs) -> Finding {
        if let Some(why) = self.gap.take() {
            return Finding::Unsupported(why);
        }
        if stop == Stop::States {
            let what = format!("the machine has more than {states} states: raise `max_states`");
            return Finding::Inconclusive(what);
        }
        if stop == Stop::Size {
            let what = "the states grow too large to keep them all: give a `max_depth`";
            return Finding::Inconclusive(what.into());
        }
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
fn asked(property: &Property, step: &Occurrence) -> Vec<Term> {
    let con = Con {
        module: property.module.clone(),
        ty: "Input".into(),
        name: match step.channel {
            Channel::Event => "Event".into(),
            Channel::Completion => "Completion".into(),
        },
        at: Place::default(),
    };
    let commands = match &step.answer {
        Answer::Accepted(commands) => commands.clone(),
        _ => Vec::new(),
    };
    vec![
        step.before.clone(),
        Term::Con(con, vec![step.input.clone()]),
        step.after.clone(),
        Term::List(commands),
    ]
}

/// Whether the machine still does what a counterexample says, and the
/// property still does not hold at its end.
pub fn replays(
    machine: &Machine,
    reader: &mut Reader<'_>,
    property: &Property,
    way: &[Occurrence],
) -> bool {
    let mut state = machine.initial.clone();
    let Ok(mut shown) = machine.show(&state) else {
        return false;
    };
    let mut last = None;
    for step in way {
        if step.before != shown {
            return false;
        }
        let decided = machine.decide(step.channel, &state, &step.input);
        let Ok(Decision::Accepted {
            state: next,
            commands,
        }) = decided
        else {
            return false;
        };
        let Ok(after) = machine.show(&next) else {
            return false;
        };
        if after != step.after || step.answer != Answer::Accepted(commands.clone()) {
            return false;
        }
        last = Some(step);
        (state, shown) = (next, after);
    }
    let (holds, given) = match (&property.rule, last) {
        (Rule::Always(holds), _) => (holds, vec![shown]),
        (Rule::Each(holds), Some(step)) => (holds, asked(property, step)),
        (Rule::Each(_), None) => return false,
    };
    reader.holds(holds, given).as_bool() == Some(false)
}
