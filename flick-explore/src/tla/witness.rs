//! A run that TLC found and wrote as JSON, made again by the decisions of the
//! machine. The file says which inputs come and where the run repeats. What
//! follows from them, the machine says, and the file has to agree.

use std::collections::BTreeMap;

use flick_spec::{Channel, Decision, Reader, Term};
use serde_json::Value;

use super::Map;
use super::value::written;
use crate::explored::Explored;
use crate::inputs::inputs;
use crate::scenario::{Answer, Occurrence};
use crate::search::{Finding, asked, waits};
use crate::spec::{Property, Rule, Spec, is_like};
use crate::steps::{Step, Walk, walk_while};

/// A run of thousands of steps fits. TLC writes each state three times.
const LARGEST: usize = 64 << 20;

/// What `-dumpTrace json` of TLC 1.8.0 has of a run.
#[derive(Debug, PartialEq, Eq)]
pub struct Witness {
    /// The inputs of the steps, as the map counts them, from 0 on.
    inputs: Vec<usize>,
    /// The variables of the module in each state: one more than steps.
    seen: Vec<Value>,
    /// How many steps come before those that repeat for ever. All of them when
    /// nothing more happens, none for a run that is told up to a state.
    again: Option<usize>,
}

impl Witness {
    /// Reads the file. `map` is that of the module that TLC checked.
    pub fn read(text: &str, map: &Map) -> Result<Witness, String> {
        if text.len() > LARGEST {
            return Err(format!("it has more than {LARGEST} bytes"));
        }
        let file: Value = serde_json::from_str(text).map_err(|why| format!("no JSON: {why}"))?;
        let all = |name: &str| {
            let all = file["counterexample"][name].as_array();
            all.ok_or_else(|| format!("it has no list `counterexample.{name}`"))
        };
        let mut states = BTreeMap::new();
        for state in all("state")? {
            let (n, seen) = moment(state)?;
            if states.insert(n, seen).is_some() {
                return Err(format!("it has state {n} twice"));
            }
        }
        let last = states.len();
        if last == 0 || !states.keys().copied().eq(1..=last) {
            return Err("its states are not numbered from 1 on".into());
        }
        let mut steps = BTreeMap::new();
        let mut end = None;
        for action in all("action")? {
            let Some([before, taken, after]) = action.as_array().map(Vec::as_slice) else {
                return Err(format!("{action} is no step"));
            };
            let ((from, before), (to, after)) = (moment(before)?, moment(after)?);
            if states.get(&from) != Some(&before) || states.get(&to) != Some(&after) {
                return Err(format!("the step from {from} to {to} is of other states"));
            }
            let twice = if to == from + 1 {
                steps.insert(from, input(taken, map)?).is_some()
            } else if from == last && to <= from {
                // TLC names the last action again for a run that rests
                let back = if to == from {
                    None
                } else {
                    Some(input(taken, map)?)
                };
                end.replace((to, back)).is_some()
            } else {
                return Err(format!("a step leads from {from} to {to}"));
            };
            if twice {
                return Err(format!("two steps lead on from {from}"));
            }
        }
        if !steps.keys().copied().eq(1..last) {
            return Err("a step between two states is missing".into());
        }
        let mut inputs: Vec<usize> = steps.into_values().collect();
        let mut seen: Vec<Value> = states.into_values().cloned().collect();
        let again = end.map(|(to, back)| {
            if let Some(input) = back {
                inputs.push(input);
                seen.push(seen[to - 1].clone());
            }
            to - 1
        });
        Ok(Witness {
            inputs,
            seen,
            again,
        })
    }

    /// What the run shows of `property`, when the machine makes the same one
    /// and the property does not hold of it. An error says where they part.
    pub fn finding(
        &self,
        model: Explored<'_>,
        reader: &mut Reader<'_>,
        spec: &Spec,
        property: &Property,
        map: &Map,
    ) -> Result<Finding, String> {
        let given = self.inputs.iter().map(|&input| tried(&map.inputs[input]));
        let Walk { steps, states } = self.walked(model, reader, &given.collect::<Vec<_>>())?;
        let way: Vec<Occurrence> = steps.iter().map(Step::given).collect();
        let last = states.last().expect("the first state");
        let shown = model.show(reader, last).map_err(|why| why.what)?;
        let holds = match (&property.rule, self.again, way.last()) {
            (Rule::Eventually(_) | Rule::LeadsTo(..), Some(again), _) => {
                return waits(model, reader, spec, property, way, again).map(Finding::Waits);
            }
            (Rule::Always(ways), None, _) => is_like(reader, ways, &shown),
            (Rule::Each(holds), None, Some(last)) => reader.holds(holds, asked(property, last)),
            (Rule::GoesOn, None, _) => Term::bool(goes_on(model, reader, spec, last)?),
            _ => return Err("a run of this kind says nothing of the condition".into()),
        };
        match holds.as_bool() {
            Some(false) => Ok(Finding::Counterexample(way)),
            Some(true) => Err("the condition holds after its last step".into()),
            None => Err("nothing says whether the condition holds after its last step".into()),
        }
    }

    /// The same steps by the decisions of the machine.
    fn walked(
        &self,
        model: Explored<'_>,
        reader: &mut Reader<'_>,
        way: &[Occurrence],
    ) -> Result<Walk, String> {
        let differs = |n: usize, state: &Term, shown: &Term| {
            [("state", state), ("shown", shown)]
                .into_iter()
                .find_map(|(name, known)| {
                    let known = written(known)?;
                    let why = difference(name, &self.seen[n][name], &known)?;
                    Some(format!("in state {}, {why}", n + 1))
                })
        };
        let first = model.initial();
        let shown = model.show(reader, first).map_err(|why| why.what)?;
        if let Some(why) = differs(0, first, &shown) {
            return Err(why);
        }
        let (mut made, mut other) = (0, None);
        let walked = walk_while(model, reader, way, |step, state| {
            made = step.occurrence;
            other = differs(made, state, &step.after.shown);
            other.is_none()
        });
        match (walked, other) {
            (_, Some(why)) => Err(why),
            (Some(walked), None) => Ok(walked),
            (None, None) => Err(format!(
                "the machine does not take `{}` in state {}",
                way[made].input,
                made + 1
            )),
        }
    }
}

/// The number of a state with the variables.
fn moment(of: &Value) -> Result<(usize, &Value), String> {
    let number = of[0].as_u64().and_then(|n| usize::try_from(n).ok());
    match (number, of.get(1).filter(|seen| seen.is_object())) {
        (Some(n), Some(seen)) => Ok((n, seen)),
        _ => Err(format!("{of} is no state")),
    }
}

/// The input that an action takes.
fn input(taken: &Value, map: &Map) -> Result<usize, String> {
    let name = taken["name"].as_str().unwrap_or_default();
    let action = map.actions.iter().find(|action| action.name == name);
    let action = action.ok_or_else(|| format!("`{name}` is no action of the module"))?;
    let given = taken["context"]["i"]
        .as_u64()
        .and_then(|n| usize::try_from(n).ok());
    let given = given.filter(|n| action.inputs.contains(n));
    let given = given.filter(|n| (1..=map.inputs.len()).contains(n));
    let given = given.ok_or_else(|| format!("`{name}` has no input {}", taken["context"]["i"]))?;
    Ok(given - 1)
}

/// An input whose outcome nobody has seen yet.
fn tried((channel, input): &(Channel, Term)) -> Occurrence {
    let nothing = Term::Tuple(Vec::new());
    Occurrence {
        channel: *channel,
        input: input.clone(),
        command: None,
        before: nothing.clone(),
        after: nothing,
        answer: Answer::Accepted(Vec::new()),
        inside: Vec::new(),
    }
}

/// The first part of a value that is not as the machine has it.
fn difference(at: &str, seen: &Value, known: &Value) -> Option<String> {
    let parts: Vec<(String, &Value, &Value)> = match (seen, known) {
        (Value::Array(seen), Value::Array(known)) if seen.len() == known.len() => {
            let parts = seen.iter().zip(known).zip(1..);
            parts
                .map(|((seen, known), n)| (format!("{at}[{n}]"), seen, known))
                .collect()
        }
        (Value::Object(seen), Value::Object(known))
            if seen.len() == known.len() && known.keys().all(|name| seen.contains_key(name)) =>
        {
            let parts = known.iter();
            parts
                .map(|(name, known)| (format!("{at}.{name}"), &seen[name], known))
                .collect()
        }
        _ if seen == known => return None,
        _ => return Some(format!("`{at}` is {seen}, and the machine has {known}")),
    };
    (parts.iter()).find_map(|(at, seen, known)| difference(at, seen, known))
}

/// Whether nothing more has to happen in a state, or an input leads on.
fn goes_on(
    model: Explored<'_>,
    reader: &mut Reader<'_>,
    spec: &Spec,
    state: &Term,
) -> Result<bool, String> {
    let done = match model {
        Explored::System(system) => system.done(reader, state).as_bool(),
        Explored::Machine(_) => Some(true),
    };
    if done.ok_or("nothing says whether the system is done")? {
        return Ok(true);
    }
    for (channel, input) in &inputs(model, &spec.domains).all {
        match model.decide(reader, *channel, state, input) {
            Ok(Decision::Accepted { state: next, .. }) if next != *state => return Ok(true),
            Ok(_) => {}
            Err(why) => return Err(why.what),
        }
    }
    Ok(false)
}
