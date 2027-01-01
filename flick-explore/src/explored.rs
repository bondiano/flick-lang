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

    /// What the model makes of an input in a state that is not known: an
    /// `Accepted` with the next state and the commands, or a `Rejected`.
    pub fn rule_for(self, reader: &mut Reader<'_>, channel: Channel, input: &Term) -> Term {
        match self {
            Explored::Machine(machine) => machine.rule_for(channel, input),
            Explored::System(system) => opened(reader, |reader| system.rule_for(reader, input)),
        }
    }

    /// What is shown of a state that is not known.
    pub fn shown(self, reader: &mut Reader<'_>) -> Term {
        match self {
            Explored::Machine(machine) => machine.observe.clone(),
            Explored::System(system) => opened(reader, |reader| system.shown(reader)),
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

/// How many items a list may have that the code of a model takes apart, when
/// its length is not known: the first number for which the code is not too
/// much. What is made of a longer list is unknown code.
const LONGEST: [usize; 3] = [8, 4, 3];

/// What `read` gives of values that are not known, their lists among them: the
/// shortest way to say it, and a longer one only where that misses something.
pub fn opened(reader: &mut Reader<'_>, mut read: impl FnMut(&mut Reader<'_>) -> Term) -> Term {
    let mut ways = [false, true]
        .into_iter()
        .flat_map(|parts| LONGEST.map(|longest| (longest, parts)))
        .map(|(longest, parts)| {
            (reader.longest, reader.parts) = (Some(longest), parts);
            read(reader)
        });
    let first = ways.next().expect("a way");
    let found = if misses(&first) {
        ways.find(|term| !misses(term)).unwrap_or(first)
    } else {
        first
    };
    (reader.longest, reader.parts) = (None, false);
    found
}

/// Whether the term has unknown code for a reason other than a long list.
fn misses(term: &Term) -> bool {
    let mut misses = false;
    let _ = term.clone().rebuilt(&mut |term| {
        misses |= matches!(term, Term::Unsupported(why) if !why.is_length());
        None
    });
    misses
}
