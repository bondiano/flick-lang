//! What a block says that no machine can be, in the words of the machine:
//! what the compiler would not find in the code of the block, or would
//! report by names the user did not write.

use std::collections::BTreeSet;

use flick_plugin::{Block, Diagnostic, Span, Token};

use super::{Machine, Next, Outcome};
use crate::part::{Read, Target, Update};
use crate::settle;

/// The types of a block, which a state that holds others is one more of, and
/// the one that stands for those it does not have.
const TYPES: [&str; 10] = [
    "Phase",
    "Event",
    "Internal",
    "Command",
    "Completion",
    "Reason",
    "State",
    "View",
    "Path",
    "Never",
];

struct Check<'a> {
    block: &'a Block,
    machine: &'a Machine,
    found: Vec<Diagnostic>,
}

pub fn check(block: &Block, machine: &Machine) -> Read<()> {
    let mut check = Check {
        block,
        machine,
        found: Vec::new(),
    };
    check.states();
    check.data();
    check.rules();
    if check.found.is_empty() {
        check.bounds();
    }
    if check.found.is_empty() {
        Ok(())
    } else {
        Err(check.found)
    }
}

impl<'a> Check<'a> {
    fn text(&self, token: Token) -> &'a str {
        self.block.text_of(token.span)
    }

    fn place(&self, name: Token) -> Option<usize> {
        self.machine.place(self.block, self.text(name))
    }

    fn wrong(&mut self, message: impl Into<String>, at: Span) {
        self.found.push(Diagnostic::error(message, at));
    }

    /// The states inside others, and where each is entered.
    fn states(&mut self) {
        let machine = self.machine;
        if (machine.states.iter()).all(|state| state.parent.is_none() && state.body.is_none()) {
            return;
        }
        let mut names = BTreeSet::new();
        for (i, state) in machine.states.iter().enumerate() {
            let (name, at) = (self.text(state.case.name), state.case.name.span);
            if !names.insert(name) {
                self.wrong(format!("the machine already has a state `{name}`"), at);
            }
            let initial = state.body.as_ref().and_then(|body| body.initial.as_ref());
            if !machine.is_group(i) {
                if initial.is_some() {
                    self.wrong(format!("`{name}` holds no states to start in"), at);
                }
                continue;
            }
            if !state.case.fields.is_empty() {
                let message = format!("`{name}` holds states, so it takes no value of its own");
                self.wrong(message, at);
            }
            if TYPES.contains(&name) {
                let message =
                    format!("`{name}` is a type the block gives: name the state another way");
                self.wrong(message, at);
            }
            let Some(initial) = initial else {
                self.wrong(format!("`{name}` has no `initial` state"), at);
                continue;
            };
            self.starts(initial, Some(i));
            if let Some(update) = initial.updates.first() {
                let message = "only the `initial` of the machine gives values to `data`";
                self.wrong(message, update.label.span);
            }
        }
        self.starts(&machine.initial, None);
    }

    /// `initial` names a state directly in the one it is written in.
    fn starts(&mut self, initial: &Target, within: Option<usize>) {
        let Some(place) = self.place(initial.name) else {
            return; // a terminal state, or none, which its reading refused
        };
        let states = &self.machine.states;
        if states[place].parent == within {
            return;
        }
        let name = self.text(initial.name);
        // the state to name is the one around it on this level
        let path = self.machine.path(place);
        let near = path.into_iter().find(|i| states[*i].parent == within);
        let message = match near {
            Some(near) => format!(
                "`{name}` is inside `{0}`: start in `{0}`, whose own `initial` leads on",
                self.text(states[near].case.name)
            ),
            None => format!(
                "`{name}` is not in `{}`: `initial` names one of the states inside",
                within.map_or("the machine", |i| self.text(states[i].case.name))
            ),
        };
        self.wrong(message, initial.name.span);
    }

    fn data(&mut self) {
        let machine = self.machine;
        let labels: Vec<&str> = (machine.data.iter())
            .flat_map(|data| data.fields.iter().map(|(label, _)| self.text(*label)))
            .collect();
        let updates = (machine.rules.iter()).flat_map(|rule| match &rule.outcome {
            Outcome::Accept { next, .. } => next.updates(),
            Outcome::Reject(_) => &[],
        });
        for update in machine.initial.updates.iter().chain(updates) {
            let label = self.text(update.label);
            if !labels.contains(&label) {
                let message = format!("the machine has no field `{label}` in `data`");
                self.wrong(message, update.label.span);
            }
        }
        let given: Vec<&str> = (machine.initial.updates.iter())
            .map(|u| self.text(u.label))
            .collect();
        for label in labels.iter().filter(|l| !given.contains(l)) {
            let message = format!("`initial` gives no value to `{label}`");
            self.wrong(message, machine.initial.name.span);
        }
    }

    fn rules(&mut self) {
        let machine = self.machine;
        let mut pairs = BTreeSet::new();
        for rule in &machine.rules {
            let (phase, input) = (self.text(rule.phase), self.text(rule.input.0));
            let at = rule.pattern.unwrap_or(rule.whole);
            if machine.terminal.iter().any(|c| self.text(c.name) == phase) {
                self.wrong(format!("`{phase}` is terminal: no rule leaves it"), at);
                continue;
            }
            if !pairs.insert((phase, input)) {
                let message = format!(
                    "a second rule for `{phase} + {input}`: one rule decides a pair, with `if` in its expressions where it needs more cases"
                );
                self.wrong(message, at);
            }
            let Some(source) = self.place(rule.phase) else {
                continue;
            };
            if machine.is_group(source) && rule.pattern.is_some_and(|p| p != rule.phase.span) {
                self.wrong(
                    format!("`{phase}` holds states, and no value of its own"),
                    at,
                );
            }
            let around = machine.states.iter().position(|state| {
                let clauses = state.body.iter().flat_map(|body| &body.clauses);
                clauses.into_iter().any(|(_, clause)| *clause == rule.whole)
            });
            if let Some(around) = around.filter(|i| !machine.path(source).contains(i)) {
                let name = self.text(machine.states[around].case.name);
                self.wrong(
                    format!("`{phase}` is not inside `{name}`, where the rule stands"),
                    at,
                );
            }
            if let Outcome::Accept { next, .. } = &rule.outcome {
                self.leads(source, next);
            }
        }
    }

    /// Where a rule for `source` leads: a state that holds others, or has work
    /// on `entry` or `exit`, may be the active one already, and then its name
    /// alone does not say whether it is left.
    fn leads(&mut self, source: usize, next: &Next) {
        let (target, again) = match next {
            Next::Stay(_) => return,
            Next::Phase(target) => (target, false),
            Next::Again(target) => (target, true),
        };
        let place = self.place(target.name);
        let related = place.is_some_and(|place| {
            self.machine.path(source).contains(&place) || self.machine.path(place).contains(&source)
        });
        let works = |place: usize| {
            let body = self.machine.states[place].body.as_ref();
            body.is_some_and(|body| !body.entry.is_empty() || !body.exit.is_empty())
        };
        let unclear =
            |place: usize| self.machine.is_group(place) || (place == source && works(place));
        let name = self.text(target.name);
        let message = if again && !related {
            format!("`{name}` is never active here: write `-> {name}`")
        } else if !again && related && place.is_some_and(unclear) {
            format!(
                "`{name}` may be active already: write `reenter {name}` to leave it and enter it again, or `stay` to keep the state"
            )
        } else {
            return;
        };
        self.wrong(message, target.name.span);
    }

    /// The bounds of internal events, and a start that keeps them.
    fn bounds(&mut self) {
        let machine = self.machine;
        match (&machine.limits, machine.internal.first()) {
            (None, Some(event)) => {
                let message = "a machine with `internal` events says how many may wait and how many rules one input may run: `limits { queue = 2; microsteps = 3 }`";
                self.wrong(message, event.name.span);
            }
            (Some((_, given)), None) => {
                let at = given
                    .first()
                    .map_or(machine.name.span, |update| update.label.span);
                self.wrong("the machine has no `internal` events to limit", at);
            }
            (Some(_), Some(_)) => {
                if let Some(why) = settle::start(self.block, machine) {
                    let message = format!("the start of the machine may never end: {why}");
                    self.wrong(message, machine.initial.name.span);
                }
            }
            (None, None) => {}
        }
    }
}

impl Next {
    pub fn updates(&self) -> &[Update] {
        match self {
            Next::Stay(updates) => updates,
            Next::Phase(target) | Next::Again(target) => &target.updates,
        }
    }
}
