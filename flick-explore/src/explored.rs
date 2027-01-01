//! What a spec is checked on: a machine by itself, or the system that has it
//! as a part. Both decide an input in a state and show something of it.

use flick_ir::{TypeDecl, TypeRef};
use flick_spec::{Channel, Decision, Machine, Place, Reader, System, Term, Unsupported};

use crate::scenario::undecided;
use crate::spec::Spec;

/// The declarations of the types of the values, each with its module.
pub type Types = [(String, TypeDecl)];

#[derive(Clone, Copy)]
pub enum Explored<'m> {
    Machine(&'m Machine),
    System(&'m System),
}

impl<'m> Explored<'m> {
    /// What the spec of `machine` asks to check.
    pub fn of(machine: &'m Machine, spec: &'m Spec) -> Self {
        (spec.system.as_ref()).map_or(Explored::Machine(machine), Explored::System)
    }

    pub fn initial(self) -> &'m Term {
        match self {
            Explored::Machine(machine) => &machine.initial,
            Explored::System(system) => &system.initial,
        }
    }

    /// The commands that the model asks for when it starts.
    pub fn asked(self) -> Result<Vec<Term>, Unsupported> {
        let asked = match self {
            Explored::Machine(machine) => &machine.asked,
            Explored::System(system) => &system.asked,
        };
        match asked {
            Term::List(commands) if asked.is_value() => Ok(commands.clone()),
            other => Err(undecided(other, Place::default())),
        }
    }

    pub fn types(self) -> &'m Types {
        match self {
            Explored::Machine(machine) => &machine.types,
            Explored::System(system) => &system.types,
        }
    }

    /// The types of a state, of what is shown of it and of a command.
    pub fn values(self) -> [&'m TypeRef; 3] {
        match self {
            Explored::Machine(machine) => [&machine.state, &machine.view, &machine.command],
            Explored::System(system) => [&system.state, &system.view, &system.command],
        }
    }

    /// The type of the inputs of each kind.
    pub fn inputs(self) -> Vec<(Channel, &'m TypeRef)> {
        match self {
            Explored::Machine(machine) => vec![
                (Channel::Event, &machine.event),
                (Channel::Completion, &machine.completion),
            ],
            Explored::System(system) => vec![(Channel::Event, &system.action)],
        }
    }

    pub fn show(self, reader: &mut Reader<'_>, state: &Term) -> Result<Term, Unsupported> {
        match self {
            Explored::Machine(machine) => machine.show(state),
            Explored::System(system) => system.show(reader, state),
        }
    }

    pub fn decide(
        self,
        reader: &mut Reader<'_>,
        channel: Channel,
        state: &Term,
        input: &Term,
    ) -> Result<Decision, Unsupported> {
        match self {
            Explored::Machine(machine) => machine.decide(channel, state, input),
            Explored::System(system) => system.decide(reader, state, input),
        }
    }

    /// The name of the rule that decides an input: `Writing+Append` of a
    /// machine, and of a system the action.
    pub fn transition(self, channel: Channel, shown: &Term, input: &Term) -> Option<String> {
        match (self, input) {
            (Explored::Machine(machine), _) => {
                let rule = machine.rule(channel, shown, input)?;
                Some(format!("{}+{}", rule.phase, rule.input))
            }
            (Explored::System(_), Term::Con(action, _)) => Some(action.name.clone()),
            (Explored::System(_), _) => None,
        }
    }
}
