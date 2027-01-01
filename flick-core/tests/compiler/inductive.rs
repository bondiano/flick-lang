//! Proofs by induction over the steps of a machine: what every state of every
//! run is like, for all values.

use flick_core::project::machine_induction::{Answer, Witness, on_deep_stack};
use flick_core::project::{Descriptions, KnownSpec};
use flick_core::source::SourceMap;

use crate::machines::compiled;

/// An upload that may take up to 1000 bytes, `used` of them by now.
const UPLOAD: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Upload {
  data { used : Int; left : Int; name : String }
  initial Open { used = 0; left = 1000; name = \"\" }

  event
    | Append Int
    | Rename String
    | Finish

  command | Store Int

  state Open | Done

  on Open + Append size when size > 0 && size <= data.left
    -> stay { used = data.used + size; left = data.left - size } emit Store size
  on Open + Rename name when name != data.name -> stay { name }
  on Open + Finish -> Done
  otherwise reject
}
";

const RULES: &str = "module App.Rules exposing (..)

import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec Rules for Upload {
  invariant \"within the budget\" on state = state.used <= 1000

  invariant \"all bytes are counted\" on state = state.used + state.left == 1000

  invariant \"nothing below zero\" on state = state.used >= 0 && state.left >= 0

  invariant \"done is the end\" on before, event, after, commands =
    before.phase != Upload.Done || after.phase == Upload.Done

  invariant \"stores what it counts\" on before, event, after, commands =
    match commands with
    | [Upload.Store size] -> after.used == before.used + size
    | _ -> after.used == before.used
}
";

/// What is known of each condition of each spec: the name of the condition with
/// the answer. Each pair is the text of a machine and that of its spec.
fn answers(pairs: &[(&str, &str)]) -> Vec<Vec<(String, Answer)>> {
    let files: Vec<(String, String)> = (pairs.iter().enumerate())
        .flat_map(|(i, (upload, rules))| {
            let of = |text: &str| {
                let named = text.replace("App.Upload", &format!("App.Upload{i}"));
                named.replace("App.Rules", &format!("App.Rules{i}"))
            };
            [
                (format!("Upload{i}"), of(upload)),
                (format!("Rules{i}"), of(rules)),
            ]
        })
        .collect();
    let files: Vec<(&str, &str)> = files
        .iter()
        .map(|(name, text)| (&**name, &**text))
        .collect();
    let mut sources = SourceMap::default();
    let compilation = compiled(&files, &mut sources);
    on_deep_stack(|| {
        let code = Descriptions::new(&compilation.modules);
        let (machines, mut specs) = (code.machines(), code.specs());
        specs.sort_by_key(|spec| spec.value.module.clone());
        let mut reader = code.reader();
        let of = specs.iter().map(|spec| {
            let known = KnownSpec::new(&machines, &mut reader, spec).expect("a spec");
            let found = known.inductive(&mut reader);
            let found = found.unwrap_or_else(|why| panic!("{}", why.what));
            let proved = found.answers.contains(&Answer::Proved);
            assert_eq!(found.proofs.is_some(), proved);
            let names = known.spec.properties.iter().map(|one| one.name.clone());
            names.zip(found.answers).collect()
        });
        of.collect()
    })
}

/// The text with another part, which has to be there once.
fn changed(text: &str, from: &str, to: &str) -> String {
    assert_eq!(text.matches(from).count(), 1, "{from}");
    text.replace(from, to)
}

/// Each answer in a word, with the state and the input of a step.
fn told(answers: &[(String, Answer)]) -> Vec<String> {
    let step = |of: &Witness| format!("{} + {}", of.state, of.input);
    let word = |answer: &Answer| match answer {
        Answer::Proved => "proved".to_owned(),
        Answer::Broken => "broken".to_owned(),
        Answer::Step(of) => format!("step {}", step(of)),
        Answer::Range(of, _) => format!("range {}", step(of)),
        Answer::Needs(name) => format!("needs {name}"),
        Answer::Runs => "runs".to_owned(),
        Answer::Unsupported(why) => format!("unsupported {}", why.what),
        Answer::Exhausted => "exhausted".to_owned(),
    };
    let all = answers.iter();
    all.map(|(name, answer)| format!("{name}: {}", word(answer)))
        .collect()
}

#[test]
fn a_budget_holds_for_every_run_and_a_broken_rule_has_no_proof() {
    let first = changed(UPLOAD, "left = 1000; name", "left = 999; name");
    let guard = changed(UPLOAD, " && size <= data.left", " && size <= 1000");
    let reopened = changed(
        UPLOAD,
        "  otherwise",
        "  on Done + Finish -> Open\n  otherwise",
    );
    let counted = changed(UPLOAD, "data.left - size }", "data.left - size + 1 }");
    let lemma =
        "  invariant \"all bytes are counted\" on state = state.used + state.left == 1000\n";
    let alone = changed(RULES, lemma, "");
    let found = answers(&[
        (UPLOAD, RULES),
        (&first, RULES),
        (&guard, RULES),
        (&reopened, RULES),
        (&counted, RULES),
        (UPLOAD, &alone),
    ]);
    let found: Vec<_> = found.iter().map(|one| told(one)).collect();
    insta::assert_debug_snapshot!(found);
}
