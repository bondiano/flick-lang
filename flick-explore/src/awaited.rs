//! What became of a command that a machine asked for, as far as its rules
//! say. An outcome names the command it is of, and not which one of two.

use std::collections::BTreeMap;

use flick_spec::{Channel, Given, Machine, Outcome, Term, phase_of};

#[derive(Debug, Clone)]
pub struct Awaited {
    /// Its constructor: the rules know no more of it.
    pub command: String,
    /// Whether the machine has taken an outcome of it.
    pub heard: bool,
    /// Whether any other outcome of it is late.
    pub settled: bool,
    /// Whether the machine takes no outcome of it where it is now.
    left: bool,
}

impl Awaited {
    /// A command that the machine asked for on its way to `state`.
    pub fn new(here: &mut Here<'_>, command: String) -> Self {
        Awaited {
            heard: false,
            settled: !here.machine.settles.values().any(|of| *of == command),
            left: !here.awaits(&command),
            command,
        }
    }

    /// The machine took an input, which asked for `commands` and led `here`.
    /// `own` says that the input is an outcome of this command.
    pub fn after(&mut self, here: &mut Here<'_>, commands: &[Term], own: bool) {
        self.heard |= own;
        // nothing makes it wait again, and a long run has many of these
        if self.settled {
            return;
        }
        let again =
            |command: &Term| matches!(command, Term::Con(con, _) if con.name == self.command);
        // it waits for the new one, and no more for one that it got an answer
        // of or that it had stopped waiting for
        self.settled |= (own || self.left) && commands.iter().any(again);
        self.left = !here.awaits(&self.command);
        self.settled |= self.heard && self.left;
    }

    /// Whether the machine has no use for an outcome of it now.
    pub const fn is_over(&self) -> bool {
        self.settled || self.left
    }

    /// Why an outcome of a settled command is late.
    pub const fn why_late(&self) -> &'static str {
        if self.heard {
            "it has its outcome already"
        } else {
            "the machine asked for the command again"
        }
    }
}

/// Where a machine is after an input. Thousands of commands may ask what it
/// waits for there, and they have few names.
pub struct Here<'m> {
    machine: &'m Machine,
    state: &'m Term,
    phase: String,
    awaited: BTreeMap<String, bool>,
}

impl<'m> Here<'m> {
    pub fn new(machine: &'m Machine, state: &'m Term, shown: &Term) -> Self {
        Here {
            machine,
            state,
            phase: phase_of(&machine.phases, &shown.clone().field("phase")),
            awaited: BTreeMap::new(),
        }
    }

    /// Whether the machine may take an outcome of the command.
    fn awaits(&mut self, command: &str) -> bool {
        if let Some(known) = self.awaited.get(command) {
            return *known;
        }
        let is_false = |condition: &Term| {
            let known = condition.clone().given(Given::State, self.state);
            known.as_bool() == Some(false)
        };
        let settles = |input: &String| self.machine.settles.get(input).map(String::as_str);
        let awaited = (self.machine.rules.iter()).any(|rule| {
            rule.channel == Channel::Completion
                && self.phase == rule.phase
                && settles(&rule.input) == Some(command)
                && (rule.cases.iter()).any(|case| {
                    !matches!(case.outcome, Outcome::Rejected(_)) && !case.when.iter().any(is_false)
                })
        });
        self.awaited.insert(command.to_owned(), awaited);
        awaited
    }
}
