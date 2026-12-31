//! What became of a command that a machine asked for, as far as its rules
//! say. An outcome names the command it is of, and not which one of two.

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
    pub fn new(machine: &Machine, state: &Term, shown: &Term, command: String) -> Self {
        Awaited {
            heard: false,
            settled: !machine.settles.values().any(|of| *of == command),
            left: !awaits(machine, state, shown, &command),
            command,
        }
    }

    /// The machine took an input, which asked for `commands` and led to
    /// `state`. `own` says that the input is an outcome of this command.
    pub fn after(
        &mut self,
        machine: &Machine,
        (state, shown): (&Term, &Term),
        commands: &[Term],
        own: bool,
    ) {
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
        self.left = !awaits(machine, state, shown, &self.command);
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

/// Whether the machine may take an outcome of the command in this state.
fn awaits(machine: &Machine, state: &Term, shown: &Term, command: &str) -> bool {
    let phase = phase_of(&machine.phases, &shown.clone().field("phase"));
    let is_false = |condition: &Term| {
        let known = condition.clone().given(Given::State, state);
        known.as_bool() == Some(false)
    };
    (machine.rules.iter()).any(|rule| {
        rule.channel == Channel::Completion
            && phase == rule.phase
            && machine.settles.get(&rule.input).map(String::as_str) == Some(command)
            && (rule.cases.iter()).any(|case| {
                !matches!(case.outcome, Outcome::Rejected(_)) && !case.when.iter().any(is_false)
            })
    })
}
