//! The parts of a spec, read from the value its block keeps.

use flick_ir::Lit;
use flick_spec::{Con, Place, Reader, System, Term, Unsupported};

/// What a machine must do, written apart from its rules.
pub struct Spec {
    /// The system that the machine is checked in as a part.
    pub system: Option<System>,
    pub scenarios: Vec<Scenario>,
    pub properties: Vec<Property>,
    /// How many steps from the start a search goes at most.
    pub depth: Option<i32>,
    /// How many states it visits at most.
    pub states: Option<i32>,
    pub domains: Vec<Domain>,
}

#[derive(Debug, Clone)]
pub struct Scenario {
    pub name: String,
    pub at: Place,
    pub steps: Vec<(Place, Step)>,
}

#[derive(Debug, Clone)]
pub enum Step {
    Send(Term, Expected),
    /// What became of the command with this name.
    Complete(String, Term, Expected),
    /// The commands of the last step, each with the name it gets.
    Commands(Vec<(Term, Option<String>)>),
    Phase(Term),
    /// A condition on what the machine shows.
    Holds(Term),
}

/// What the machine makes of an input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expected {
    Taken,
    /// Refused for any reason.
    Refused,
    /// Refused for this one.
    For(Term),
}

#[derive(Debug, Clone)]
pub struct Property {
    pub name: String,
    pub at: Place,
    /// The module of the library that a spec is written with.
    pub module: String,
    pub rule: Rule,
}

#[derive(Debug, Clone)]
pub enum Rule {
    /// It holds in every state.
    Always(Term),
    /// It holds of every accepted input.
    Each(Term),
    /// Some action leads on from each state where something has to happen.
    GoesOn,
}

/// The values a search tries for a field of an input.
#[derive(Debug, Clone)]
pub struct Domain {
    pub input: String,
    pub field: String,
    pub values: Vec<Term>,
}

/// Reads the spec that `name` of `module` is. An error names the part that is
/// computed in a way no term says.
pub fn spec(reader: &mut Reader<'_>, module: &str, name: &str) -> Result<Spec, Unsupported> {
    let Some((types, at)) = flick_spec::declared(reader, module, name) else {
        return Err(unread("a spec whose type the program does not say", None));
    };
    reader.refresh();
    let parts = reader.global(module, name, at).part_of_one();
    let search = parts.clone().field("search").part_of_one();
    let limit = |label: &str| match made(search.clone().field(label))? {
        (some, fields) if some.name == "Some" => match &fields[..] {
            [Term::Lit(Lit::Int(limit))] => Ok(Some(*limit)),
            _ => Err(unread("a limit that is not a number", Some(some.at))),
        },
        _ => Ok(None),
    };
    let mut properties = all(parts.clone().field("properties"), property)?;
    let done = made(parts.clone().field("done"))?;
    let system = match (&types[..], &done.1[..]) {
        ([_, state, action, _, command, reason, view, ..], [done]) => {
            properties.push(Property {
                name: "no deadlock".into(),
                at: Place(Some(at)),
                module: String::new(),
                rule: Rule::GoesOn,
            });
            let types = [state, action, command, reason, view];
            let model = parts.clone().field("model").part_of_one();
            Some(System::new(reader, types, &model, done.clone(), at))
        }
        _ => None,
    };
    Ok(Spec {
        system,
        scenarios: all(parts.field("scenarios"), scenario)?,
        properties,
        depth: limit("depth")?,
        states: limit("states")?,
        domains: domains(search.clone().field("domains"))?,
    })
}

fn scenario(term: Term) -> Result<Scenario, Unsupported> {
    let (con, [name, steps]) = parts(term)?;
    Ok(Scenario {
        name: text(name)?,
        at: con.at,
        steps: all(steps, step)?,
    })
}

fn step(term: Term) -> Result<(Place, Step), Unsupported> {
    let (con, fields) = made(term)?;
    let step = match (con.name.as_str(), &fields[..]) {
        ("Send", [event, expect]) => Step::Send(event.clone(), expected(expect.clone())?),
        ("Complete", [name, completion, expect]) => Step::Complete(
            text(name.clone())?,
            completion.clone(),
            expected(expect.clone())?,
        ),
        ("Commands", [commands]) => Step::Commands(all(commands.clone(), asked)?),
        ("Phase", [phase]) => Step::Phase(phase.clone()),
        ("Holds", [condition]) => Step::Holds(condition.clone()),
        _ => return Err(unread("a step of another kind", Some(con.at))),
    };
    Ok((con.at, step))
}

fn asked(term: Term) -> Result<(Term, Option<String>), Unsupported> {
    let (_, [command, name]) = parts(term)?;
    let name = text(name)?;
    Ok((command, (!name.is_empty()).then_some(name)))
}

fn expected(term: Term) -> Result<Expected, Unsupported> {
    let (con, fields) = made(term)?;
    Ok(match con.name.as_str() {
        "Taken" => Expected::Taken,
        "Refused" => Expected::Refused,
        _ => Expected::For(Term::Con(con, fields)),
    })
}

fn property(term: Term) -> Result<Property, Unsupported> {
    let (con, [name, holds]) = parts(term)?;
    Ok(Property {
        name: text(name)?,
        at: con.at,
        module: con.module,
        rule: match con.name.as_str() {
            "Always" => Rule::Always(holds),
            _ => Rule::Each(holds),
        },
    })
}

/// Each domain is a pair with those after it.
fn domains(term: Term) -> Result<Vec<Domain>, Unsupported> {
    let mut found = Vec::new();
    let mut rest = term;
    while let Term::Tuple(pair) = rest {
        let Ok([first, others]) = <[Term; 2]>::try_from(pair) else {
            break;
        };
        let (_, [input, field, values]) = parts(first)?;
        found.push(Domain {
            input: text(input)?,
            field: text(field)?,
            values: all(values, Ok)?,
        });
        rest = others;
    }
    Ok(found)
}

fn made(term: Term) -> Result<(Con, Vec<Term>), Unsupported> {
    match term {
        Term::Con(con, fields) => Ok((con, fields)),
        Term::Unsupported(why) => Err(why),
        _ => Err(unread("a part that depends on what is not known", None)),
    }
}

fn parts<const N: usize>(term: Term) -> Result<(Con, [Term; N]), Unsupported> {
    let (con, fields) = made(term)?;
    match fields.try_into() {
        Ok(fields) => Ok((con, fields)),
        Err(_) => Err(unread("a part of another shape", Some(con.at))),
    }
}

fn all<T>(
    term: Term,
    read: impl Fn(Term) -> Result<T, Unsupported>,
) -> Result<Vec<T>, Unsupported> {
    match term {
        Term::List(items) => items.into_iter().map(read).collect(),
        Term::Unsupported(why) => Err(why),
        _ => Err(unread("a list that depends on what is not known", None)),
    }
}

fn text(term: Term) -> Result<String, Unsupported> {
    match term {
        Term::Lit(Lit::String(text)) => Ok(text),
        Term::Unsupported(why) => Err(why),
        _ => Err(unread("a name that is not a string", None)),
    }
}

fn unread(what: &str, at: Option<Place>) -> Unsupported {
    Unsupported {
        what: what.into(),
        at: at.unwrap_or_default(),
    }
}
