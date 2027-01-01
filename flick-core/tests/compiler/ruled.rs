//! A module of TLA+ with the rules of a program: what they say in each state
//! that a search reaches is what the program decides there.

use flick_explore::{Explored, search_whole};
use flick_spec::{Decision, Given, Term};

use crate::specs::{read_with, upload};
use crate::{charts, systems};

mod hand;
mod made;
mod tlc;

/// A program and the spec of it, without the head of their modules.
pub struct Case {
    name: String,
    modules: Vec<(&'static str, String)>,
    rules: String,
}

impl Case {
    fn new(name: &str, modules: &[(&'static str, String)], rules: String) -> Case {
        Case {
            name: name.to_owned(),
            modules: modules.to_vec(),
            rules,
        }
    }

    /// The program with `to` in the place of `from`, which it has once.
    fn changed(&self, module: usize, from: &str, to: &str) -> Case {
        let mut modules = self.modules.clone();
        modules[module].1 = charts::changed(&modules[module].1, from, to);
        Case::new(
            &format!("{}: {to}", self.name),
            &modules,
            self.rules.clone(),
        )
    }

    fn modules(&self) -> Vec<(&str, &str)> {
        let modules = self.modules.iter();
        modules.map(|(name, text)| (*name, &**text)).collect()
    }
}

/// The client of the example with one of its adapters.
fn client(of: &str, asked: &str) -> Case {
    let rules = format!(
        "import App.Client as Client\n\nspec Rules for Upload {{\n  adapter Client.{of}\n{asked}}}\n"
    );
    Case::new(of, &systems::client(), rules)
}

/// A client whose answers come through a channel. Each bit of `policy` is one
/// of its settings.
fn channel(policy: u32) -> Case {
    let yes = |bit: u32| policy & bit != 0;
    let rules = format!(
        "import App.Client as Client exposing (Answer(..))
import Machine.Channel as Channel exposing (Choice(..), Place(..))

spec Rules for Upload {{
  adapter Client.volatile
  model Wire = Channel.make {{
    capacity = {}
    attempts = 2
    duplicates = {}
    in_order = {}
    losses = {}
  }}
}}
",
        if yes(8) { 2 } else { 1 },
        yes(1),
        yes(2),
        yes(4)
    );
    let client = include_str!("channels/Client.fl").to_owned();
    let modules = [("Upload", upload()), ("Client", client)];
    Case::new(&format!("channel {policy}"), &modules, rules)
}

/// A rule gives in a known state what the program decides there, and it says
/// what it knows of the state, not which state it is.
fn rules_decide(case: &Case) {
    let name = &case.name;
    read_with(&case.modules(), &case.rules, |machine, reader, spec, _| {
        let model = Explored::of(machine, spec);
        let found = search_whole(model, reader, spec);
        assert_eq!(found.gap, None, "{name}");
        let reached = found.reached;
        assert!(reached.whole.len() > 1, "{name}: nothing to compare");
        let given = |term: &Term, state: &Term| term.clone().given(Given::State, state);
        let view = model.shown(reader);
        for (state, shown) in reached.whole.iter().zip(&reached.states) {
            assert_eq!(given(&view, state), *shown, "{name}: {state}");
        }
        for (channel, input) in &reached.inputs {
            let rule = model.rule_for(reader, *channel, input);
            for state in &reached.whole {
                let decided = match model.decide(reader, *channel, state, input) {
                    Ok(Decision::Accepted { state, commands }) => {
                        ("Accepted", vec![state, Term::List(commands)])
                    }
                    Ok(Decision::Rejected(why)) => ("Rejected", vec![why]),
                    Err(why) => panic!("{name}: {input} in {state}: {}", why.what),
                };
                match given(&rule, state) {
                    Term::Con(con, fields) => {
                        assert_eq!((&*con.name, fields), decided, "{name}: {input} in {state}");
                    }
                    other => panic!("{name}: {input} in {state} is {other}"),
                }
            }
        }
    });
}

#[test]
fn a_rule_decides_as_the_program_does() {
    let empty = "spec Rules for Upload {\n}\n".to_owned();
    let alone = Case::new("a machine", &systems::client()[..1], empty);
    let clients = ["volatile", "faulty"].map(|of| client(of, ""));
    let channels = [0, 7, 13].map(channel);
    let all = [alone].into_iter().chain(clients).chain(channels);
    for case in all.chain((0..4).map(made::machine)) {
        rules_decide(&case);
    }
}
