//! Whether the internal events of a machine always come to an end, by the
//! names in its rules alone: a condition may go either way, and so may a
//! pattern that asks about a value.

use std::collections::BTreeSet;

use flick_plugin::Block;

use crate::read::{Ask, Limits, Machine, Outcome, Rule};

/// How many moments are looked at before the answer is that nobody knows.
const MOMENTS: usize = 10_000;

/// Why the machine may not start, or none when it surely does.
pub fn start(block: &Block, machine: &Machine) -> Option<String> {
    let mut walk = Walk::new(block, machine)?;
    let name = block.text_of(machine.initial.name.span);
    let Some(place) = machine.place(block, name) else {
        return None; // in a terminal state nothing is entered
    };
    let at = machine.entered(block, machine.path(place));
    let entered = at.iter().flat_map(|i| walk.of_state(*i, true));
    let waiting: Vec<_> = entered.collect();
    walk.drain(&at, &waiting, walk.limits.microsteps - 1).err()
}

/// Whether every input of every state comes to an end within the limits.
pub fn is_sure(block: &Block, machine: &Machine) -> bool {
    let Some(mut walk) = Walk::new(block, machine) else {
        return true; // nothing is raised
    };
    let completions = machine.completions.iter().flat_map(|c| &c.cases);
    let inputs: Vec<&str> = (machine.events.iter().chain(completions))
        .map(|case| block.text_of(case.name.span))
        .collect();
    machine.leaves().all(|from| {
        (inputs.iter()).all(|input| walk.input(&from, input, walk.limits.microsteps - 1).is_ok())
    })
}

struct Walk<'a> {
    block: &'a Block,
    machine: &'a Machine,
    limits: Limits,
    /// The state, the events that wait and the rules that may still run.
    seen: BTreeSet<(Vec<usize>, Vec<&'a str>, usize)>,
}

impl<'a> Walk<'a> {
    fn new(block: &'a Block, machine: &'a Machine) -> Option<Self> {
        Some(Self {
            block,
            machine,
            limits: machine.limits.as_ref()?.0,
            seen: BTreeSet::new(),
        })
    }

    fn raised(&self, asks: &'a [Ask]) -> impl Iterator<Item = &'a str> {
        let block = self.block;
        (asks.iter()).filter_map(move |ask| Some(block.text_of(ask.raised?.span)))
    }

    /// What entering or leaving a state raises.
    fn of_state(&self, place: usize, entered: bool) -> Vec<&'a str> {
        let body = self.machine.states[place].body.as_ref();
        body.map_or_else(Vec::new, |body| {
            self.raised(if entered { &body.entry } else { &body.exit })
                .collect()
        })
    }

    /// The rules that may take `input`, the innermost first, and whether one
    /// of them surely does.
    fn rules(&self, from: &[usize], input: &str) -> (Vec<&'a Rule>, bool) {
        let mut found = Vec::new();
        for place in from.iter().rev() {
            let name = self
                .block
                .text_of(self.machine.states[*place].case.name.span);
            let rule = self.machine.rules.iter().find(|rule| {
                self.block.text_of(rule.phase.span) == name
                    && self.block.text_of(rule.input.0.span) == input
            });
            if let Some(rule) = rule {
                found.push(rule);
                if rule.guard.is_none() && rule.is_total(self.block) {
                    return (found, true);
                }
            }
        }
        (found, false)
    }

    /// Follows one input; a refusal is an answer as well.
    fn input(&mut self, from: &[usize], input: &str, left: usize) -> Result<(), String> {
        for rule in self.rules(from, input).0 {
            let Outcome::Accept { next, asks } = &rule.outcome else {
                continue;
            };
            let (to, kept) = self.machine.moved(self.block, from, next);
            self.after(from, &to, kept, asks, &[], left)?;
        }
        Ok(())
    }

    /// Goes on with what a rule raised behind what waits.
    fn after(
        &mut self,
        from: &[usize],
        to: &[usize],
        kept: usize,
        asks: &'a [Ask],
        waiting: &[&'a str],
        left: usize,
    ) -> Result<(), String> {
        let mut waiting = waiting.to_vec();
        for place in from[kept..].iter().rev() {
            waiting.extend(self.of_state(*place, false));
        }
        waiting.extend(self.raised(asks));
        for place in &to[kept..] {
            waiting.extend(self.of_state(*place, true));
        }
        self.drain(to, &waiting, left)
    }

    fn drain(&mut self, at: &[usize], waiting: &[&'a str], left: usize) -> Result<(), String> {
        let Some((event, rest)) = waiting.split_first() else {
            return Ok(());
        };
        if waiting.len() > self.limits.queue {
            let room = self.limits.queue;
            return Err(format!(
                "more than {room} internal events may wait, `{event}` first"
            ));
        }
        if left == 0 {
            let most = self.limits.microsteps;
            return Err(format!("`{event}` may still wait after {most} rules"));
        }
        if !self.seen.insert((at.to_vec(), waiting.to_vec(), left)) {
            return Ok(());
        }
        if self.seen.len() > MOMENTS {
            return Err("its rules may go too many ways to follow".into());
        }
        let (rules, sure) = self.rules(at, event);
        if !sure
            || rules
                .iter()
                .any(|rule| matches!(rule.outcome, Outcome::Reject(_)))
        {
            return Err(format!("`{event}` may be refused in {}", self.shown(at)));
        }
        for rule in rules {
            if let Outcome::Accept { next, asks } = &rule.outcome {
                let (to, kept) = self.machine.moved(self.block, at, next);
                self.after(at, &to, kept, asks, rest, left - 1)?;
            }
        }
        Ok(())
    }

    fn shown(&self, path: &[usize]) -> String {
        let names: Vec<&str> = (path.iter())
            .map(|i| self.block.text_of(self.machine.states[*i].case.name.span))
            .collect();
        if names.is_empty() {
            return "a terminal state".into();
        }
        format!("`{}`", names.join("."))
    }
}
