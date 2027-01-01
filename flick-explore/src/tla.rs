//! A spec as a module of TLA+ that TLC checks. Either the states and the steps
//! are those of the search, so what TLC finds is of this graph and says nothing
//! of how it was made; or the module has the rules, and TLC finds the states
//! itself. The conditions are formulas for TLC to compute, as far as TLA+ has a
//! word for each of their parts.

use flick_spec::{Channel, Given, Place, Reader, Term, Unsupported};
use sha2::{Digest, Sha256};

use crate::explored::Explored;
use crate::inputs::{Inputs, inputs};
use crate::record::Sample;
use crate::search::{Search, limits, search_whole};
use crate::spec::{Rule, Spec};

mod asked;
mod map;
mod rules;
mod table;
mod value;
mod witness;

use asked::{Writer, set};
pub use map::{Action, Exported, Exposed, Left, Map, Stops, Table};
pub use value::BEYOND;
pub use witness::Witness;

pub const FORMAT: &str = "flick-tla";
pub const VERSION: u32 = 1;

/// The module of `spec` with each state and step, and the search that found
/// them. `names` calls each input as the description does, and `system` is the
/// digest of that. An error says why there is no module.
pub fn export(
    model: Explored<'_>,
    reader: &mut Reader<'_>,
    spec: (&str, &Spec),
    system: &str,
    names: &dyn Fn(&Term) -> String,
) -> Result<(Exported, Search), Unsupported> {
    let found = search_whole(model, reader, spec.1);
    if let Some(gap) = &found.gap {
        return Err(gap.clone());
    }
    let exported = write_module(model, reader, spec, system, names, Some(&found))?;
    Ok((exported, found))
}

/// The same with the rules in place of the states and the steps. Nothing is
/// searched.
pub fn export_rules(
    model: Explored<'_>,
    reader: &mut Reader<'_>,
    spec: (&str, &Spec),
    system: &str,
    names: &dyn Fn(&Term) -> String,
) -> Result<Exported, Unsupported> {
    write_module(model, reader, spec, system, names, None)
}

/// What the steps of a module are made of.
struct Steps {
    /// The definitions before `Init`.
    given: String,
    /// What takes one of `inputs`, before what it makes of each variable.
    take: String,
    /// The variables, each with its first value and the next one.
    kept: Vec<(&'static str, String, String)>,
    /// What `last` keeps of a step.
    last: &'static str,
    stops: Vec<Stops>,
}

fn write_module(
    model: Explored<'_>,
    reader: &mut Reader<'_>,
    (of, spec): (&str, &Spec),
    system: &str,
    names: &dyn Fn(&Term) -> String,
    found: Option<&Search>,
) -> Result<Exported, Unsupported> {
    let no_module = |what: String| Unsupported {
        what,
        at: Place::default(),
    };
    let depth = match found {
        Some(found) => table::depth(found),
        None => limits(spec).map(|(depth, _)| depth),
    };
    let depth = depth.map_err(no_module)?;
    let given = inputs(model, &spec.domains);
    let first;
    let (steps, shown) = if let Some(found) = found {
        let steps = table::steps(reader, &found.reached).map_err(no_module)?;
        (steps, &found.reached.states[..])
    } else {
        let view = model.shown(reader);
        first = [view.clone().given(Given::State, model.initial())];
        if let Some(why) = first[0].unknown() {
            let what = format!("{}, which every state needs to be shown", why.what);
            return Err(Unsupported { what, at: why.at });
        }
        let steps = rules::steps(model, reader, &given.all, names, depth, &view);
        (steps, &first[..])
    };
    let mut writer = Writer {
        found,
        shown,
        given: &given,
        depth,
        reader,
        body: String::new(),
        config: "SPECIFICATION Spec\n".to_owned(),
        properties: Vec::new(),
        left: Vec::new(),
        stops: steps.stops.clone(),
    };
    for (i, property) in spec.properties.iter().enumerate() {
        if let Err(why) = writer.property(model, spec, i + 1, property) {
            let property = property.name.clone();
            writer.left.push(Left { property, why });
        }
    }
    let fairness = writer.fairness(&spec.fairness).map_err(no_module)?;
    writer.config.push_str("CHECK_DEADLOCK FALSE\n");
    let actions = actions(&given.all, names);
    let name = module_name(of);
    // two inputs that join the same states are one step to TLC, which then
    // names only one of them in a run that has to be fair to both
    let last = (spec.properties.iter()).any(|one| match one.rule {
        Rule::Each(_) => true,
        Rule::Eventually(_) | Rule::LeadsTo(..) => !spec.fairness.is_empty(),
        _ => false,
    });
    let about = about(of, (found.is_some(), depth), &given);
    let (head, variables) = head(steps, (&name, &about), &actions, &fairness, last);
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
            table: found.map(|found| Table {
                states: found.reached.states.len(),
                steps: found.reached.steps.len(),
                graph: found.reached.digest.clone(),
            }),
            max_depth: depth,
            variables,
            sampled: (given.given.iter())
                .filter(|given| !given.complete)
                .map(|given| Sample {
                    field: given.field.clone(),
                    values: given.values.clone(),
                })
                .collect(),
            untried: given.untried(),
            actions,
            properties: writer.properties,
            left: writer.left,
            stops: writer.stops,
            inputs: given.all.clone(),
        },
        config: writer.config,
        module,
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
fn about(of: &str, (listed, depth): (bool, Option<usize>), given: &Inputs) -> String {
    let mut lines = vec![
        format!("The spec {of}, written by flick. The map beside this file says what the"),
        "names and the numbers are in the program.".to_owned(),
    ];
    if !listed {
        lines.push("TLC finds the states: the module has the rules of the program.".to_owned());
    }
    if let Some(depth) = depth {
        lines.push(format!(
            "Only runs of up to {depth} steps are here: `max_depth`."
        ));
        if !listed {
            lines.push("TLC counts them right with one worker: `-workers 1`.".to_owned());
        }
    }
    let sampled = given.given.iter().filter(|given| !given.complete);
    lines.extend(sampled.map(|given| {
        let values: Vec<_> = given.values.iter().map(ToString::to_string).collect();
        format!(
            "`{}` has only the values [{}].",
            given.field,
            values.join(", ")
        )
    }));
    let untried = given.untried().into_iter();
    lines.extend(untried.map(|input| format!("`{input}` was never given.")));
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

/// The steps and what a run of them is. `last`, the step before, is kept only
/// for a condition that asks of it, as it makes one state several. With the
/// names of the variables.
fn head(
    steps: Steps,
    (name, about): (&str, &str),
    actions: &[Action],
    fairness: &str,
    last: bool,
) -> (String, Vec<String>) {
    let mut kept = steps.kept;
    let names = |kept: &[(&str, String, String)]| -> String {
        let names: Vec<&str> = kept.iter().map(|(name, ..)| *name).collect();
        names.join(", ")
    };
    let changes = names(&kept);
    if last {
        kept.push(("last", "<<>>".to_owned(), steps.last.to_owned()));
    }
    let lines = |line: &dyn Fn(&(&str, String, String)) -> String| {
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
    let module = format!(
        "---- MODULE {name} ----
{about}EXTENDS Integers, Sequences, TLC

VARIABLES {}

{}
Init =={}

Take(inputs) == {}{}

{each}
Next =={next}

changes == <<{changes}>>

Spec == Init /\\ [][Next]_{}{fairness}

",
        names(&kept),
        steps.given,
        lines(&|(name, first, _)| format!("{name} = {first}")),
        steps.take,
        lines(&|(name, _, next)| format!("{name}' = {next}")),
        if last { "<<changes, last>>" } else { "changes" },
    );
    let variables = kept.iter().map(|(name, ..)| (*name).to_owned());
    (module, variables.collect())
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
