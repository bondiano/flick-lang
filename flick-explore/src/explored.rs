//! What a spec is checked on: a machine by itself, or the system that has it
//! as a part. Both decide an input in a state and show something of it.

use flick_ir::{BinOp, TypeDecl, TypeRef};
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
    /// `Accepted` with the next state and the commands, or a `Rejected`. `from`
    /// is where the reading begins, and then the way that served.
    pub fn rule_for(
        self,
        reader: &mut Reader<'_>,
        from: &mut usize,
        channel: Channel,
        input: &Term,
    ) -> Term {
        match self {
            Explored::Machine(machine) => machine.rule_for(channel, input),
            Explored::System(system) => {
                opened_from(from, reader, |reader| system.rule_for(reader, input))
            }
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
/// its length is not known, and whether the parts of a value are read each for
/// itself: the first way for which the code is not too much. What is made of a
/// longer list is unknown code.
const WAYS: [(usize, bool); 6] = [
    (8, false),
    (4, false),
    (3, false),
    (8, true),
    (4, true),
    (3, true),
];

/// What `read` gives of values that are not known, their lists among them: the
/// shortest way to say it, and a longer one only where that misses something.
pub fn opened(reader: &mut Reader<'_>, read: impl FnMut(&mut Reader<'_>) -> Term) -> Term {
    opened_from(&mut 0, reader, read)
}

/// The same, from a way on that served something like it.
pub fn opened_from(
    from: &mut usize,
    reader: &mut Reader<'_>,
    mut read: impl FnMut(&mut Reader<'_>) -> Term,
) -> Term {
    let mut first = None;
    let mut served = None;
    for (i, (longest, parts)) in WAYS.into_iter().enumerate().skip(*from) {
        (reader.longest, reader.parts) = (Some(longest), parts);
        let term = read(reader);
        if !misses(&term, longest, false) {
            *from = i;
            served = Some(term);
            break;
        }
        first.get_or_insert(term);
    }
    (reader.longest, reader.parts) = (None, false);
    served.or(first).expect("a way")
}

/// Whether the term has unknown code for a reason other than a long list, or
/// gives that reason for a list that may be short. Of a state with a `long`
/// list only the conditions before this term tell.
fn misses(term: &Term, longest: usize, long: bool) -> bool {
    match term {
        Term::Unsupported(why) => !(long && why.is_length()),
        Term::If(test, yes, no) => {
            let [with, without] =
                [true, false].map(|holds| long || says_long(test, longest, holds));
            misses(test, longest, long)
                || misses(yes, longest, with)
                || misses(no, longest, without)
        }
        Term::Binary(op @ (BinOp::And | BinOp::Or), left, right) => {
            let asked = long || says_long(left, longest, *op == BinOp::And);
            misses(left, longest, long) || misses(right, longest, asked)
        }
        term => (term.children().into_iter()).any(|part| misses(part, longest, long)),
    }
}

/// Whether a list is longer than `longest` where the condition holds, or where
/// it does not.
fn says_long(test: &Term, longest: usize, holds: bool) -> bool {
    match (test, holds) {
        (Term::Not(test), _) => says_long(test, longest, !holds),
        (Term::Binary(BinOp::And, left, right), true)
        | (Term::Binary(BinOp::Or, left, right), false) => {
            [left, right].map(|one| says_long(one, longest, holds)) != [false; 2]
        }
        (test, holds) => !holds && test.most().is_some_and(|(_, most)| most >= longest),
    }
}
