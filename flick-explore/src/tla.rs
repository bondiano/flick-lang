//! A spec as a module of TLA+ that TLC checks. The states and the steps are
//! those of the search, so what TLC finds is of this graph and says nothing of
//! how it was made. The conditions are formulas for TLC to compute, as far as
//! TLA+ has a word for each of their parts.

use std::fmt::Write as _;

use flick_spec::{Channel, Given, Reader, Term};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::claim::Form;
use crate::explored::Explored;
use crate::inputs::inputs;
use crate::record::Sample;
use crate::search::{Move, Reached, Search, Stop, search_whole};
use crate::spec::{Fair, Property, Rule, Spec, Where, given, is_like};

mod value;

use value::expression;

pub const FORMAT: &str = "flick-tla";
pub const VERSION: u32 = 1;

/// More steps than these make a module that TLC reads for minutes.
const MOST: usize = 100_000;

/// The files of an exported spec.
pub struct Exported {
    pub module: String,
    pub config: String,
    pub map: Map,
}

/// What the names and numbers of a module mean in the program.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Map {
    /// Always [`FORMAT`].
    pub format: String,
    /// Always [`VERSION`]: a reader of another one refuses the file.
    pub version: u32,
    /// The digest of the description that the module was made from.
    pub system: String,
    pub spec: String,
    /// The module with the SHA-256 of its text and that of its configuration.
    pub module: String,
    pub text: String,
    pub config: String,
    pub states: usize,
    pub steps: usize,
    /// Of all states and steps, as evidence has it.
    pub graph: String,
    /// The steps that the states furthest from the start are away, when they
    /// got no input.
    pub max_depth: Option<usize>,
    /// The fields that got some values of their type.
    pub sampled: Vec<Sample>,
    /// The inputs that no state got.
    pub untried: Vec<String>,
    /// What the parameter of an action counts, from 1 on.
    pub inputs: Vec<(Channel, Term)>,
    pub actions: Vec<Action>,
    pub properties: Vec<Exposed>,
    /// What is asked of the machine and not of the module.
    pub left: Vec<Left>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Action {
    /// In the module.
    pub name: String,
    /// In the description: `Wire.Deliver`.
    pub id: String,
    pub inputs: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Exposed {
    /// In the module.
    pub name: String,
    pub property: String,
    pub form: Form,
    /// Whether TLC computes the condition. Else the module lists the states or
    /// the steps for which Flick did, for this reason.
    pub listed: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Left {
    pub property: String,
    pub why: String,
}

/// A module as it is written, with what its names mean.
struct Writer<'f, 'r, 'a> {
    found: &'f Search,
    reader: &'r mut Reader<'a>,
    /// The definitions of the properties.
    body: String,
    config: String,
    properties: Vec<Exposed>,
    left: Vec<Left>,
}

/// The module of `spec`. `names` calls each input as the description does,
/// and `system` is the digest of that. An error says why there is no module.
pub fn export(
    model: Explored<'_>,
    reader: &mut Reader<'_>,
    (of, spec): (&str, &Spec),
    system: &str,
    names: &dyn Fn(&Term) -> String,
) -> Result<Exported, String> {
    let found = search_whole(model, reader, spec);
    if let Some(gap) = &found.gap {
        return Err(gap.what.clone());
    }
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
        writer.property(model, spec, &part, i + 1, property)?;
    }
    let fairness = writer.fairness(&spec.fairness)?;
    writer.config.push_str("CHECK_DEADLOCK FALSE\n");
    let actions = actions(&reached.inputs, names);
    let name = module_name(of);
    let last = (spec.properties.iter()).any(|one| matches!(one.rule, Rule::Each(_)));
    let head = head(reached, (&name, of), &actions, &fairness, last)?;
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
    })
}

/// What a search does not give of all that there is.
struct Part {
    sampled: bool,
    untried: Vec<String>,
}

/// A name that no module of the standard library has.
fn module_name(of: &str) -> String {
    match of {
        "Integers" | "Naturals" | "Sequences" | "TLC" => format!("{of}_"),
        _ => of.to_owned(),
    }
}

/// An action for the inputs that the description calls alike.
fn actions(inputs: &[(Channel, Term)], names: &dyn Fn(&Term) -> String) -> Vec<Action> {
    let mut all: Vec<Action> = Vec::new();
    for (i, (_, input)) in inputs.iter().enumerate() {
        let id = names(input);
        if let Some(action) = all.iter_mut().find(|action| action.id == id) {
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
/// for a condition that asks of it, as it makes one state several.
fn head(
    reached: &Reached,
    (name, of): (&str, &str),
    actions: &[Action],
    fairness: &str,
    last: bool,
) -> Result<String, String> {
    let mut out = vec![Vec::new(); reached.states.len()];
    for step in &reached.steps {
        let commands = expression(&Term::List(step.commands.clone()), "")?;
        out[step.from].push(format!(
            "<<{}, {}, {commands}>>",
            step.input + 1,
            step.to + 1
        ));
    }
    let out = out.iter().map(|steps| format!("<<{}>>", steps.join(", ")));
    let values = |all: &[Term]| -> Result<String, String> {
        let all: Vec<String> = (all.iter())
            .map(|value| expression(value, ""))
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
    let changes = kept
        .iter()
        .map(|(name, ..)| *name)
        .collect::<Vec<_>>()
        .join(", ");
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
    let (each, next): (String, String) = each.unzip();
    Ok(format!(
        "---- MODULE {name} ----
\\* The spec {of}, written by flick. The map beside this file says what the
\\* names and the numbers are in the program.
EXTENDS Integers, Sequences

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
        kept.iter()
            .map(|(name, ..)| *name)
            .collect::<Vec<_>>()
            .join(", "),
        out.collect::<Vec<_>>().join(",\n  "),
        values(&reached.whole)?,
        values(&reached.states)?,
        lines(&|(name, first, _)| format!("{name} = {first}")),
        lines(&|(name, _, next)| format!("{name}' = {next}")),
        if last { "<<changes, last>>" } else { "changes" },
    ))
}

fn set(all: &[usize]) -> String {
    let all: Vec<String> = all.iter().map(ToString::to_string).collect();
    format!("{{{}}}", all.join(", "))
}

impl Writer<'_, '_, '_> {
    /// Writes what a property asks, or says why it stays with the machine.
    fn property(
        &mut self,
        model: Explored<'_>,
        spec: &Spec,
        part: &Part,
        n: usize,
        property: &Property,
    ) -> Result<(), String> {
        let is_part = part.sampled || !part.untried.is_empty();
        let why = match &property.rule {
            Rule::Settles => Some("the module has no rules inside a step"),
            Rule::GoesOn if is_part => Some("an input that was not tried may lead on"),
            Rule::Eventually(_) | Rule::LeadsTo(..) if self.found.stop == Stop::Depth => {
                Some("a run may go on after `max_depth`")
            }
            Rule::Eventually(_) | Rule::LeadsTo(..) if is_part && !spec.fairness.is_empty() => {
                Some("an input that was not tried may be one that is fair")
            }
            _ => None,
        };
        if let Some(why) = why {
            self.left.push(Left {
                property: property.name.clone(),
                why: why.to_owned(),
            });
            return Ok(());
        }
        let mut listed = None;
        let (kind, formula) = match &property.rule {
            Rule::Always(ways) => ("INVARIANT", self.like(ways, &mut listed)?),
            Rule::Eventually(ways) => ("PROPERTY", format!("<>{}", self.like(ways, &mut listed)?)),
            Rule::LeadsTo(from, to) => {
                let from = self.like(from, &mut listed)?;
                (
                    "PROPERTY",
                    format!("{from} ~> {}", self.like(to, &mut listed)?),
                )
            }
            Rule::Each(holds) => ("INVARIANT", self.each(property, holds, n, &mut listed)?),
            Rule::GoesOn => {
                listed = Some("`done` is of the whole state".to_owned());
                ("INVARIANT", self.goes_on(model)?)
            }
            Rule::Settles => return Ok(()),
        };
        let name = format!("Asked_{n}");
        // a name of the user may end a comment line and nothing else
        let said = property.name.replace(char::is_control, " ");
        write!(self.body, "\\* {said}\n{name} == {formula}\n\n").expect("a string");
        writeln!(self.config, "{kind} {name}").expect("a string");
        self.properties.push(Exposed {
            name,
            property: property.name.clone(),
            form: property.rule.form(),
            listed,
        });
        Ok(())
    }

    /// That a state is like one of `ways`: a formula of what it shows, or the
    /// list of these states.
    fn like(&mut self, ways: &[Where], listed: &mut Option<String>) -> Result<String, String> {
        let formula = ways.iter().map(|way| match way {
            Where::Phase(phase) => Ok(format!("(shown.phase = {})", expression(phase, "")?)),
            Where::Such(holds) => {
                let holds = self.reader.holds(holds, vec![Term::Given(Given::State)]);
                expression(&holds, "shown")
            }
        });
        let why = match formula.collect::<Result<Vec<_>, _>>() {
            Ok(formula) => return Ok(format!("({})", formula.join(" \\/ "))),
            Err(why) => why,
        };
        let states = (self.found.reached.states.iter().zip(1..)).filter_map(|(shown, n)| {
            match is_like(self.reader, ways, shown).as_bool() {
                Some(true) => Some(Ok(n)),
                Some(false) => None,
                None => Some(Err(why.clone())),
            }
        });
        let states = states.collect::<Result<Vec<usize>, _>>()?;
        listed.get_or_insert(why);
        Ok(format!("(at \\in {})", set(&states)))
    }

    /// That a condition holds of the step before, the same way.
    fn each(
        &mut self,
        property: &Property,
        holds: &Term,
        n: usize,
        listed: &mut Option<String>,
    ) -> Result<String, String> {
        let part = |name: &str| Term::Given(Given::State).field(name);
        let parts = ["before", "event", "after", "commands"].map(part);
        let formula = self.reader.holds(holds, parts.into());
        let reached = &self.found.reached;
        let event =
            |(channel, input): &(Channel, Term)| given(&property.module, *channel, input.clone());
        let events = reached
            .inputs
            .iter()
            .map(|input| expression(&event(input), ""));
        let written = expression(&formula, "step").and_then(|formula| {
            let events: Vec<String> = events.collect::<Result<_, _>>()?;
            Ok((formula, events.join(", ")))
        });
        let why = match written {
            Ok((formula, events)) => {
                let given =
                    format!("Event_{n} == <<{events}>>\nStep_{n}(step) ==\n  {formula}\n\n");
                self.body.push_str(&given);
                return Ok(format!(
                    "last = <<>> \\/\n  LET taken == Out[last[1]][last[2]] IN Step_{n}([before |-> Shown[last[1]],\n    event |-> Event_{n}[taken[1]], after |-> Shown[taken[2]], commands |-> taken[3]])"
                ));
            }
            Err(why) => why,
        };
        let mut place = vec![0; reached.states.len()];
        let mut steps = vec!["<<>>".to_owned()];
        for step in &reached.steps {
            place[step.from] += 1;
            let given = vec![
                reached.states[step.from].clone(),
                event(&reached.inputs[step.input]),
                reached.states[step.to].clone(),
                Term::List(step.commands.clone()),
            ];
            match self.reader.holds(holds, given).as_bool() {
                Some(true) => steps.push(format!("<<{}, {}>>", step.from + 1, place[step.from])),
                Some(false) => {}
                None => return Err(why),
            }
        }
        *listed = Some(why);
        Ok(format!("last \\in {{{}}}", steps.join(", ")))
    }

    /// That a step leads on from each state where something has to happen.
    fn goes_on(&mut self, model: Explored<'_>) -> Result<String, String> {
        let reached = &self.found.reached;
        let mut ends = Vec::new();
        for (i, state) in reached.whole.iter().enumerate() {
            let done = match model {
                Explored::System(system) => system.done(self.reader, state),
                Explored::Machine(_) => Term::bool(true),
            };
            // nothing was tried in a state at `max_depth`
            match done.as_bool() {
                Some(true) => ends.push(i + 1),
                _ if i >= reached.tried => ends.push(i + 1),
                Some(false) => {}
                None => {
                    let why = done.unknown().map(|why| why.what.clone());
                    return Err(why.unwrap_or_else(|| format!("`done`, which is {done}")));
                }
            }
        }
        let ends = set(&ends);
        Ok(format!(
            "at \\in {ends} \\/ \\E n \\in 1..Len(Out[at]) : Out[at][n][2] # at"
        ))
    }

    /// What no run puts off for ever: the inputs of each clause.
    fn fairness(&mut self, all: &[Fair]) -> Result<String, String> {
        let mut text = String::new();
        for fair in all {
            let mut takes = Vec::new();
            for (i, (channel, input)) in self.found.reached.inputs.iter().enumerate() {
                let is = fair.is(self.reader, *channel, input.clone());
                match is.as_bool() {
                    Some(true) => takes.push(i + 1),
                    Some(false) => {}
                    None => return Err(format!("`{}`, which nothing decides", fair.name)),
                }
            }
            let kind = if fair.strong { "SF" } else { "WF" };
            write!(text, "\n  /\\ {kind}_changes(Take({}))", set(&takes)).expect("a string");
        }
        Ok(text)
    }
}

#[cfg(test)]
mod tests {
    use flick_ir::Lit;

    use super::*;

    #[test]
    fn names_that_look_alike_in_a_module_stay_apart() {
        let inputs = [1, 2, 3].map(|n| (Channel::Event, Term::Lit(Lit::Int(n))));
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
            ]
        );
    }
}
