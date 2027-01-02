//! What the findings of a spec rest on.

use flick_explore::{Fair, Finding, Search, Spec, Stop};
use flick_spec::{Channel, Machine};

/// How far a search went, what it did not try and what it takes as given.
pub fn extent(found: &Search, machine: &Machine, spec: &Spec) {
    let proved = found
        .findings
        .iter()
        .any(|one| matches!(one, Finding::Proved(_)));
    if proved {
        println!("  proved together, for runs of any length and all values of the types");
    }
    let completions = machine.rules.iter();
    let mut completions = completions.map(|rule| rule.channel);
    let assumed = "  assumed: any outcome of any command may come in any state";
    if found.reached.states.is_empty() && proved {
        if completions.any(|channel| channel == Channel::Completion) {
            println!("{assumed}");
        }
        return;
    }
    println!(
        "  {} states, {} steps, the furthest state {} from the start",
        found.reached.states.len(),
        found.reached.steps.len(),
        found.reached.depth
    );
    if found.stop == Stop::Depth {
        println!("  the search ended there, at `max_depth`");
    }
    for given in found.given.iter().filter(|given| !given.complete) {
        if given.values.is_empty() {
            println!("  `{}` had no value", given.field);
            continue;
        }
        let values: Vec<_> = given.values.iter().map(ToString::to_string).collect();
        println!("  `{}` was only {}", given.field, values.join(", "));
    }
    let mut inputs = found.reached.inputs.iter();
    if spec.system.is_some() {
        println!("  assumed: nothing happens but the actions of the system");
    } else if inputs.any(|(channel, _)| *channel == Channel::Completion) {
        println!("{assumed}");
    }
    if !spec.fairness.is_empty() {
        let fair = spec.fairness.iter().map(fairness).collect::<Vec<_>>();
        println!("  assumed: {}", fair.join(", "));
    }
}

fn fairness(fair: &Fair) -> String {
    let how = if fair.strong { "strong" } else { "weak" };
    format!("`fairness {how} {}`", fair.name)
}
