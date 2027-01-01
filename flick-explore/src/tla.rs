//! A spec as a module of TLA+ that TLC checks. The states and the steps are
//! those of the search, so what TLC finds is of this graph and says nothing of
//! how it was made. The conditions are formulas for TLC to compute, as far as
//! TLA+ has a word for each of their parts.

use flick_spec::{Channel, Place, Reader, Term, Unsupported};
use sha2::{Digest, Sha256};

use crate::explored::Explored;
use crate::inputs::inputs;
use crate::record::Sample;
use crate::search::{Move, Reached, Search, Stop, search_whole};
use crate::spec::{Rule, Spec};

mod asked;
mod map;
mod value;
mod witness;

use asked::{Part, Writer, set};
pub use map::{Action, Exported, Exposed, Left, Map};
pub use value::BEYOND;
use value::expression;
pub use witness::Witness;

pub const FORMAT: &str = "flick-tla";
pub const VERSION: u32 = 1;

/// More steps than these make a module that TLC reads for minutes.
const MOST: usize = 100_000;

/// The module of `spec`. `names` calls each input as the description does,
/// and `system` is the digest of that. An error says why there is no module.
pub fn export(
    model: Explored<'_>,
    reader: &mut Reader<'_>,
    (of, spec): (&str, &Spec),
    system: &str,
    names: &dyn Fn(&Term) -> String,
) -> Result<Exported, Unsupported> {
    let found = search_whole(model, reader, spec);
    if let Some(gap) = &found.gap {
        return Err(gap.clone());
    }
    let at = Place::default();
    let written = write_module(model, reader, (of, spec), system, names, found);
    written.map_err(|what| Unsupported { what, at })
}

fn write_module(
    model: Explored<'_>,
    reader: &mut Reader<'_>,
    (of, spec): (&str, &Spec),
    system: &str,
    names: &dyn Fn(&Term) -> String,
    found: Search,
) -> Result<Exported, String> {
    match found.stop {
        Stop::Finished | Stop::Depth => {}
        Stop::States => return Err("more states than `max_states`".into()),
        Stop::Size => return Err("states that are too large to keep them all".into()),
        Stop::Settled | Stop::Unstarted => {
            return Err("a limit of `explore` that no search can have".into());
        }
    }
    let reached = &found.reached;
    if reached.steps.len() > MOST {
        return Err(format!(
            "{} steps, and TLC gets {MOST} at most",
            reached.steps.len()
        ));
    }
    let given = inputs(model, &spec.domains);
    let part = Part {
        sampled: given.given.iter().any(|given| !given.complete),
        untried: [given.missing, given.crowded].concat(),
    };
    let mut writer = Writer {
        found: &found,
        reader,
        body: String::new(),
        config: "SPECIFICATION Spec\n".to_owned(),
        properties: Vec::new(),
        left: Vec::new(),
    };
    for (i, property) in spec.properties.iter().enumerate() {
        if let Err(why) = writer.property(model, spec, &part, i + 1, property) {
            let property = property.name.clone();
            writer.left.push(Left { property, why });
        }
    }
    let fairness = writer.fairness(&spec.fairness)?;
    writer.config.push_str("CHECK_DEADLOCK FALSE\n");
    let actions = actions(&reached.inputs, names);
    let name = module_name(of);
    // two inputs that join the same states are one step to TLC, which then
    // names only one of them in a run that has to be fair to both
    let last = (spec.properties.iter()).any(|one| match one.rule {
        Rule::Each(_) => true,
        Rule::Eventually(_) | Rule::LeadsTo(..) => !spec.fairness.is_empty(),
        _ => false,
    });
    let about = about(of, &found, &part.untried);
    let (head, variables) = head(
        writer.reader,
        reached,
        (&name, &about),
        &actions,
        &fairness,
        last,
    )?;
    let module = format!("{head}{}====\n", writer.body);
    let text = |of: &str| format!("{:x}", Sha256::digest(of.as_bytes()));
    Ok(Exported {
        map: Map {
            format: FORMAT.to_owned(),
            version: VERSION,
            system: system.to_owned(),
            spec: of.to_owned(),
            text: text(&module),
            config: text(&writer.config),
            module: name,
            states: reached.states.len(),
            steps: reached.steps.len(),
            graph: reached.digest.clone(),
            max_depth: (found.stop == Stop::Depth).then_some(reached.depth),
            variables,
            sampled: (found.given.iter())
                .filter(|given| !given.complete)
                .map(|given| Sample {
                    field: given.field.clone(),
                    values: given.values.clone(),
                })
                .collect(),
            untried: part.untried,
            inputs: reached.inputs.clone(),
            actions,
            properties: writer.properties,
            left: writer.left,
        },
        config: writer.config,
        module,
        found,
    })
}

/// The module of the spec `of`: its name, unless that is a word of TLA+ or a
/// module of its library.
pub fn module_name(of: &str) -> String {
    let word = !of.contains(|c: char| c.is_ascii_lowercase());
    let known = ["Bags", "Integers", "Json", "Naturals", "Reals", "Sequences"].contains(&of)
        || ["WF_", "SF_", "FiniteSets", "TLC"]
            .iter()
            .any(|start| of.starts_with(start));
    if word || known {
        format!("Spec_{of}")
    } else {
        of.to_owned()
    }
}

/// What the module says of itself: which part of the runs it has, as TLC says
/// "no error" of these alone.
fn about(of: &str, found: &Search, untried: &[String]) -> String {
    let mut lines = vec![
        format!("The spec {of}, written by flick. The map beside this file says what the"),
        "names and the numbers are in the program.".to_owned(),
    ];
    if found.stop == Stop::Depth {
        let depth = found.reached.depth;
        lines.push(format!(
            "Only runs of up to {depth} steps are here: `max_depth`."
        ));
    }
    let sampled = found.given.iter().filter(|given| !given.complete);
    lines.extend(sampled.map(|given| {
        let values: Vec<_> = given.values.iter().map(ToString::to_string).collect();
        format!(
            "`{}` has only the values [{}].",
            given.field,
            values.join(", ")
        )
    }));
    lines.extend((untried.iter()).map(|input| format!("`{input}` was never given.")));
    let line = |line: String| format!("\\* {}\n", line.replace(char::is_control, " "));
    lines.into_iter().map(line).collect()
}

/// An action for the inputs of one channel that the description calls alike.
fn actions(inputs: &[(Channel, Term)], names: &dyn Fn(&Term) -> String) -> Vec<Action> {
    let mut all: Vec<Action> = Vec::new();
    for (i, (channel, input)) in inputs.iter().enumerate() {
        let id = names(input);
        let same = |of: &Action| of.id == id && inputs[of.inputs[0] - 1].0 == *channel;
        if let Some(action) = all.iter_mut().find(|action| same(action)) {
            action.inputs.push(i + 1);
            continue;
        }
        let mut name = format!("Do_{}", id.replace('.', "_"));
        while all.iter().any(|action| action.name == name) {
            name.push('_');
        }
        all.push(Action {
            name,
            id,
            inputs: vec![i + 1],
        });
    }
    all
}

/// The graph and what a run of it is. `last`, the step before, is kept only
/// for a condition that asks of it, as it makes one state several. With the
/// names of the variables.
fn head(
    reader: &Reader<'_>,
    reached: &Reached,
    (name, about): (&str, &str),
    actions: &[Action],
    fairness: &str,
    last: bool,
) -> Result<(String, Vec<String>), String> {
    let mut out = vec![Vec::new(); reached.states.len()];
    for step in &reached.steps {
        let commands = expression(reader, &Term::List(step.commands.clone()), "")?;
        out[step.from].push(format!(
            "<<{}, {}, {commands}>>",
            step.input + 1,
            step.to + 1
        ));
    }
    let out = out.iter().map(|steps| format!("<<{}>>", steps.join(", ")));
    let values = |all: &[Term]| -> Result<String, String> {
        let all: Vec<String> = (all.iter())
            .map(|value| expression(reader, value, ""))
            .collect::<Result<_, _>>()?;
        Ok(all.join(",\n  "))
    };
    let mut kept = vec![
        ("at", "1", "Out[at][n][2]"),
        ("state", "State[1]", "State[at']"),
        ("shown", "Shown[1]", "Shown[at']"),
    ];
    let still = |step: &Move| step.from == step.to && !step.commands.is_empty();
    if reached.steps.iter().any(still) {
        // to ask for something is a step, also where the state stays
        let turn = "IF at' = at /\\ Out[at][n][3] # <<>> THEN 1 - turn ELSE turn";
        kept.push(("turn", "0", turn));
    }
    let names = |kept: &[(&str, &str, &str)]| -> String {
        let names: Vec<&str> = kept.iter().map(|(name, ..)| *name).collect();
        names.join(", ")
    };
    let changes = names(&kept);
    if last {
        kept.push(("last", "<<>>", "<<at, n>>"));
    }
    let lines = |line: &dyn Fn(&(&str, &str, &str)) -> String| {
        let lines: Vec<String> = kept.iter().map(line).collect();
        format!("\n  /\\ {}", lines.join("\n  /\\ "))
    };
    let each = actions.iter().map(|Action { name, inputs, .. }| {
        (
            // TLC names a step after the last definition that is a conjunction
            format!("{name}(i) == TRUE /\\ Take({{i}})\n"),
            format!("\n  \\/ \\E i \\in {} : {name}(i)", set(inputs)),
        )
    });
    let (each, mut next): (String, String) = each.unzip();
    if next.is_empty() {
        next = format!(" FALSE /\\ UNCHANGED <<{}>>", names(&kept));
    }
    // what the program does not show is no part of a message
    let whole = values(&reached.whole)
        .map_err(|_| "its state has a value that TLC cannot have".to_owned())?;
    let module = format!(
        "---- MODULE {name} ----
{about}EXTENDS Integers, Sequences

VARIABLES {}

\\* The steps from each state: the input, the next state and the commands.
Out == <<
  {}
>>

State == <<
  {}
>>

\\* What the program shows of each state.
Shown == <<
  {}
>>

Init =={}

Take(inputs) == \\E n \\in 1..Len(Out[at]) :
  /\\ Out[at][n][1] \\in inputs{}

{each}
Next =={next}

changes == <<{changes}>>

Spec == Init /\\ [][Next]_{}{fairness}

",
        names(&kept),
        out.collect::<Vec<_>>().join(",\n  "),
        whole,
        values(&reached.states)?,
        lines(&|(name, first, _)| format!("{name} = {first}")),
        lines(&|(name, _, next)| format!("{name}' = {next}")),
        if last { "<<changes, last>>" } else { "changes" },
    );
    let variables = kept.iter().map(|(name, ..)| (*name).to_owned());
    Ok((module, variables.collect()))
}

#[cfg(test)]
mod tests {
    use flick_ir::Lit;

    use super::*;

    #[test]
    fn a_word_of_tla_is_no_name_of_a_module() {
        let names = ["Upload", "THEOREM", "WF_Upload", "TLC", "Sequences", "A"];
        let all = names.map(module_name);
        assert_eq!(all[0], "Upload");
        assert!(
            all[1..]
                .iter()
                .zip(&names[1..])
                .all(|(to, of)| *to == format!("Spec_{of}"))
        );
    }

    #[test]
    fn names_that_look_alike_in_a_module_stay_apart() {
        let mut inputs = [1, 2, 3, 4].map(|n| (Channel::Event, Term::Lit(Lit::Int(n))));
        inputs[3].0 = Channel::Completion;
        let names = |input: &Term| match input {
            Term::Lit(Lit::Int(1)) => "Wire.Sent".to_owned(),
            _ => "Wire_Sent".to_owned(),
        };
        let actions = actions(&inputs, &names).into_iter();
        let actions: Vec<_> = actions.map(|one| (one.name, one.id, one.inputs)).collect();
        let action = |name: &str, id: &str, inputs| (name.to_owned(), id.to_owned(), inputs);
        assert_eq!(
            actions,
            [
                action("Do_Wire_Sent", "Wire.Sent", vec![1]),
                action("Do_Wire_Sent_", "Wire_Sent", vec![2, 3]),
                action("Do_Wire_Sent__", "Wire_Sent", vec![4]),
            ]
        );
    }
}
