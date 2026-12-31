//! A simulated run as a scenario of a spec, in the source of Flick. It says
//! what the machine did, so whoever keeps it decides whether that is right.

use std::fmt::Write as _;

use flick_ir::Lit;
use flick_spec::{Channel, Term};

use crate::form::Inputs;
use crate::simulate::{Answer, Command, Moment, Step, Waits};

/// The scenario of these steps. It says nothing of a value that the code of a
/// spec could not write, and there is none of a run with such an input or with
/// an outcome that no command waits for.
pub fn written(
    inputs: Inputs<'_>,
    (start, asked): (&Moment, &[Term]),
    steps: &[Step],
    awaited: &[Waits],
    ended: &Term,
) -> String {
    let free = |step: &Step| step.channel == Channel::Completion && step.of.is_none();
    let writes = |value: &Term| inputs.seen(value) == *value;
    if steps
        .iter()
        .any(|step| free(step) || !writes(&step.own.input))
    {
        return String::new();
    }
    let named: Vec<&Waits> = (awaited.iter())
        .filter(|one| steps.iter().any(|step| step.of == Some(one.command)))
        .collect();
    let name = |command: Command| {
        let at = named.iter().position(|one| one.command == command)?;
        Some(format!("{}_{}", snake(&named[at].name), at + 1))
    };
    let mut lines = vec!["start".to_owned()];
    let commands = |lines: &mut Vec<String>, step: usize, commands: &[Term]| {
        if commands.is_empty() || !commands.iter().all(writes) {
            return;
        }
        let each = commands.iter().enumerate().map(|(place, command)| {
            match name(Command { step, place }) {
                Some(name) => format!("{} as {name}", source(command)),
                None => source(command),
            }
        });
        let each: Vec<_> = each.collect();
        lines.push(format!("expect commands [{}]", each.join(", ")));
    };
    commands(&mut lines, 0, asked);
    let mut phase = &start.phase;
    for (i, step) in steps.iter().enumerate() {
        let given = &step.own;
        let mut line = match step.of.and_then(name) {
            Some(name) => format!("complete {name} {}", source(&given.input)),
            None => format!("send {}", source(&given.input)),
        };
        let refused = match &step.answer {
            Answer::Accepted => None,
            Answer::Late { .. } => Some(String::new()),
            Answer::Rejected { .. } => {
                let why = given.refused.as_ref().filter(|why| writes(why));
                Some(why.map_or_else(String::new, reason))
            }
            Answer::QueueFull { .. } => Some(stopped("QueueFull")),
            Answer::EventRefused { .. } => Some(stopped("EventRefused")),
            Answer::StepsExceeded { .. } | Answer::Cycle { .. } => Some(stopped("StepsExceeded")),
        };
        if let Some(why) = refused {
            line.push_str(" expect rejected");
            if !why.is_empty() {
                write!(line, " {why}").expect("text");
            }
        }
        lines.push(line);
        commands(&mut lines, i + 1, &given.commands);
        if step.after.phase != *phase {
            phase = &step.after.phase;
            lines.push(format!("expect phase {phase}"));
        }
    }
    if let Term::Record(fields) = ended {
        // only these have an equality for sure
        let plain = fields
            .iter()
            .filter(|(_, value)| matches!(value, Term::Lit(lit) if finite(lit)));
        lines.extend(
            plain.map(|(label, value)| format!("expect state.{label} == {}", source(value))),
        );
    }
    // as deep as it stands in the block of a spec
    let mut text = "  scenario \"simulated\" {\n".to_owned();
    for line in lines {
        writeln!(text, "    {line}").expect("text");
    }
    text.push_str("  }\n");
    text
}

const fn finite(lit: &Lit) -> bool {
    match lit {
        Lit::Float(x) => x.is_finite(),
        Lit::Float32(x) => x.is_finite(),
        _ => true,
    }
}

/// The reason of a refusal, as a spec names it. A machine whose events may
/// end in a fault has its own reasons inside a `Because`.
fn reason(why: &Term) -> String {
    match why {
        Term::Con(why, held) => match &held[..] {
            [Term::Con(of, held)] if of.module == "Machine" => {
                let inside = held.first().map_or_else(String::new, |held| match held {
                    Term::Con(fault, _) if of.name == "Unsettled" => {
                        format!(" Machine.{}", fault.name)
                    }
                    reason => format!(" {}", atom(reason)),
                });
                format!("({} (Machine.{}{inside}))", why.name, of.name)
            }
            [reason] => format!("({} {})", why.name, atom(reason)),
            _ => why.name.clone(),
        },
        _ => String::new(),
    }
}

fn stopped(fault: &str) -> String {
    format!("(Denied (Machine.Unsettled Machine.{fault}))")
}

/// A value as code: the text of a term is for a reader, and there a negative
/// argument has no parentheses.
fn source(value: &Term) -> String {
    let all = |items: &[Term]| items.iter().map(source).collect::<Vec<_>>().join(", ");
    match value {
        Term::Con(con, held) => held.iter().fold(con.name.clone(), |text, held| {
            format!("{text} {}", atom(held))
        }),
        Term::Tuple(items) => format!("({})", all(items)),
        Term::List(items) => format!("[{}]", all(items)),
        Term::Record(fields) => {
            let fields = fields.iter();
            let fields = fields.map(|(label, value)| format!("{label} = {}", source(value)));
            format!("{{ {} }}", fields.collect::<Vec<_>>().join("; "))
        }
        other => other.to_string(),
    }
}

fn atom(value: &Term) -> String {
    let text = source(value);
    let alone = match value {
        Term::Con(_, held) => held.is_empty(),
        _ => !text.starts_with('-'),
    };
    if alone { text } else { format!("({text})") }
}

/// The name of a constructor as that of a value.
fn snake(name: &str) -> String {
    let mut text = String::new();
    for (i, c) in name.chars().enumerate() {
        if c.is_uppercase() && i > 0 {
            text.push('_');
        }
        text.extend(c.to_lowercase());
    }
    text
}
