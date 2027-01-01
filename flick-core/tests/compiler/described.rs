//! What a tool outside the compiler gets of a spec: the system that it is
//! checked on, and which edits make that another one.

use std::collections::BTreeMap;

use flick_core::project::{Descriptions, Kind, KnownSpec, SystemDescription};
use flick_core::source::SourceMap;

use crate::machines::compiled;
use crate::specs::upload;

const CLIENT: &str = include_str!("channels/Client.fl");
const RULES: &str = "module App.Rules exposing (..)

import App.Client as Client
import App.Upload as Upload
import Machine.Channel as Channel
import Machine.Spec exposing (plugin spec)

spec Rules for Upload {
  adapter Client.volatile
  model Wire = Channel.bounded { capacity = 2; attempts = 3; duplicates = true }

  invariant \"one outstanding commit\" on state = state.recipient.pending_count <= 1

  temporal \"an answer comes\" = phase Uncertain leads_to phase Published

  fairness weak Wire.deliver
}
";

/// The one spec of `App.Rules`, or why it cannot be checked.
fn described(client: &str, rules: &str) -> Result<SystemDescription, String> {
    let mut sources = SourceMap::default();
    let upload = upload();
    let modules = [("Upload", &*upload), ("Client", client), ("Rules", rules)];
    let compilation = compiled(&modules, &mut sources);
    let code = Descriptions::new(&compilation.modules);
    let (machines, specs) = (code.machines(), code.specs());
    let mut reader = code.reader();
    KnownSpec::new(&machines, &mut reader, &specs[0])
        .and_then(|known| known.described(&mut reader, &sources))
        .map_err(|why| why.what)
}

fn edited(text: &str, from: &str, to: &str) -> String {
    assert_eq!(text.matches(from).count(), 1, "`{from}` once");
    text.replace(from, to)
}

#[test]
fn a_description_names_the_choices_the_calls_and_what_is_asked() {
    let described = described(CLIENT, RULES).expect("a system");
    let system = &described.system;
    let inputs: BTreeMap<_, _> = (system.inputs.iter())
        .map(|input| (&*input.id, (input.model.as_deref(), input.values)))
        .collect();
    let wire = Some("wire");
    assert_eq!(
        inputs,
        BTreeMap::from([
            ("Cancel", (None, 1)),
            ("Publish", (None, 1)),
            ("Wire.Create", (wire, 8)),
            ("Wire.Deliver", (wire, 4)),
            ("Wire.Lose", (wire, 4)),
            ("Wire.Repeat", (wire, 4)),
        ])
    );
    let [model] = &system.models[..] else {
        panic!("one model: {:?}", system.models);
    };
    assert_eq!(model.name, "wire");
    assert_eq!(model.choices, ["create", "deliver", "lose", "repeat"]);
    // the library leaves a call that waits by one of its own
    assert_eq!(
        system.calls,
        ["App.Client.Wire.receive", "Machine.Service.Wait.wait"]
    );
    let asked: Vec<_> = system.properties.iter().map(|one| &*one.name).collect();
    assert_eq!(
        asked,
        ["one outstanding commit", "an answer comes", "no deadlock"]
    );
    assert_eq!(system.fairness[0].action, "Wire.deliver");

    // every place is of the text that the file names
    for kind in [
        Kind::Spec,
        Kind::Machine,
        Kind::System,
        Kind::Rule,
        Kind::Call,
        Kind::Property,
        Kind::Fairness,
    ] {
        let places = &described.source.places;
        let of = places.iter().find(|place| place.kind == kind);
        let of = of.unwrap_or_else(|| panic!("a place of {kind:?}"));
        assert!(described.source.files.contains_key(&of.file), "{kind:?}");
    }
    let text = serde_json::to_string(&described).expect("JSON");
    assert_eq!(serde_json::from_str(&text).ok(), Some(described));
}

/// The layout moves the places. A change of a private helper, of a model or
/// of what is asked is another system.
#[test]
fn only_a_change_of_what_is_done_makes_another_description() {
    let first = described(CLIENT, RULES).expect("a system");
    let moved = format!("{CLIENT}\n// a remark\n");
    let laid = edited(RULES, "spec Rules", "\n\nspec Rules");
    let same = described(&moved, &laid).expect("a system");
    assert_eq!(same.digest, first.digest);
    assert_ne!(same.source, first.source);

    let others = [
        (
            edited(CLIENT, "if attempt != issued", "if attempt > issued"),
            RULES.to_owned(),
        ),
        (
            CLIENT.to_owned(),
            edited(RULES, "capacity = 2", "capacity = 1"),
        ),
        (
            CLIENT.to_owned(),
            edited(RULES, "pending_count <= 1", "pending_count <= 2"),
        ),
        (CLIENT.to_owned(), edited(RULES, "weak Wire", "strong Wire")),
    ];
    for (client, rules) in others {
        let other = described(&client, &rules).expect("a system");
        assert_ne!(other.digest, first.digest);
    }
}

/// Nothing is made up for a service whose model is still to be written.
#[test]
fn a_system_without_a_model_is_not_described() {
    let bounded = "Channel.bounded { capacity = 2; attempts = 3; duplicates = true }";
    let rules = edited(RULES, bounded, "todo");
    let why = described(CLIENT, &rules).expect_err("no model");
    assert!(why.contains("todo"), "{why}");
}
