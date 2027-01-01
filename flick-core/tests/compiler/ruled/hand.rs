//! Modules that somebody wrote by hand, without a look at how Flick makes one:
//! the program has the same states, steps and answers.

use std::fs;

use super::Case;
use super::tlc::{ALL, answers, both, found, graph, place, tlc};
use crate::specs::upload;
use crate::systems::LAMP;

/// The values of these fields or variables in a state of TLC.
fn words(state: &str, names: &[&str]) -> String {
    let value = |name: &&str| {
        let ways = [format!("{name} |-> "), format!("{name} = ")];
        let mut rest = ways.iter().filter_map(|way| state.split(&**way).nth(1));
        let rest = rest.next().unwrap_or_else(|| panic!("{name} in {state}"));
        let word = rest.split(|c: char| !c.is_alphanumeric()).next();
        word.expect("a word").to_owned()
    };
    names.iter().map(value).collect::<Vec<_>>().join(" ")
}

fn gate(state: &str) -> String {
    words(state, &["open", "first", "second"])
}

fn switches(state: &str) -> String {
    words(state, &["left", "right"])
}

/// A module by hand with what it asks for, and how to read its states.
struct Hand {
    name: &'static str,
    text: &'static str,
    /// The lines of a configuration for all of its steps.
    all: String,
    asked: String,
    state: fn(&str) -> String,
}

/// The program has the graph of `hand`, and all answer the same to `property`.
fn is_as(hand: &Hand, case: &Case, property: &str, expected: &str) {
    let dir = place(&format!("{} by hand", case.name));
    let own = graph(&dir, hand.name, hand.text, &hand.all, hand.state);
    fs::write(dir.join("one.cfg"), &hand.asked).expect("write");
    let (code, said) = tlc(&dir, &["-config", "one.cfg", hand.name]);
    let answer = match code {
        Some(0) => "it holds",
        Some(12) => "a counterexample",
        Some(13) => "it may wait for ever",
        _ => panic!("{}: {said}", case.name),
    };
    assert_eq!(answer, expected, "{} by hand", case.name);
    assert_eq!(found(case)[property], expected, "{} in Flick", case.name);
    for (kind, of) in ["states", "rules"].into_iter().zip(both(case)) {
        let name = format!("{} by {kind}", case.name);
        let dir = place(&name);
        let graph = graph(&dir, &of.map.module, &of.module, ALL, hand.state);
        assert_eq!(graph, own, "{name}");
        let said = answers(&dir, case, &of).remove(property);
        assert_eq!(said, Some(Ok(expected)), "{name}");
    }
}

/// What is taken as fair decides, and the gate is open again and again but
/// never all the time.
#[test]
#[ignore = "needs Java and TLC"]
fn tlc_sends_a_letter_when_it_would_by_hand() {
    let waits = "it may wait for ever";
    for (fair, by_hand, expected) in [
        ("", "Base", waits),
        ("weak Send Turns.First", "FirstAlone", waits),
        ("weak Flip, weak Send Turns.First", "Weak", waits),
        ("weak Flip, strong Send Turns.First", "Strong", "it holds"),
        ("weak Flip, strong Send _", "Family", waits),
        (
            "weak Flip, strong Send Turns.First, strong Send Turns.Second",
            "Each",
            "it holds",
        ),
        ("strong Report", "Reports", waits),
        ("strong Rest", "Rests", waits),
    ] {
        let fair = fair.split(", ").filter(|fair| !fair.is_empty());
        let fair: Vec<_> = fair.map(|fair| format!("  fairness {fair}\n")).collect();
        let fair = fair.concat();
        let rules = format!(
            "import App.Turns as Turns\n\nspec Rules for Upload {{\n  adapter Turns.turns\n  temporal \"sent\" = eventually state.first\n{fair}}}\n"
        );
        let turns = include_str!("../systems/Turns.fl").to_owned();
        let modules = [("Upload", upload()), ("Turns", turns)];
        let hand = Hand {
            name: "Gate",
            text: include_str!("Gate.tla"),
            all: "SPECIFICATION Base\n".to_owned(),
            asked: format!("SPECIFICATION {by_hand}\nPROPERTY Sent\nCHECK_DEADLOCK FALSE\n"),
            state: gate,
        };
        is_as(
            &hand,
            &Case::new(by_hand, &modules, rules),
            "sent",
            expected,
        );
    }
}

#[test]
#[ignore = "needs Java and TLC"]
fn tlc_leaves_a_lamp_stuck_where_it_is_by_hand() {
    let rules = "import App.Lamp as Lamp\n\nspec Rules for Upload {\n  adapter Lamp.lamp\n}\n";
    let modules = [("Upload", upload()), ("Lamp", LAMP.to_owned())];
    let over = Case::new("an end", &modules, rules.to_owned());
    let never = over.changed(1, " -> world.left && world.right", " -> false");
    for (case, end, expected) in [
        (&over, "TRUE", "it holds"),
        (&never, "FALSE", "a counterexample"),
    ] {
        let all = format!("SPECIFICATION Base\nCONSTANT End = {end}\n");
        let hand = Hand {
            name: "Switches",
            text: include_str!("Switches.tla"),
            asked: format!("{all}INVARIANT GoesOn\nCHECK_DEADLOCK FALSE\n"),
            all,
            state: switches,
        };
        is_as(&hand, case, "no deadlock", expected);
    }
}
