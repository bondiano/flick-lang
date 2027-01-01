//! A service that a check goes through as a value of `Machine.Service`: its
//! answers, its choices, and what a claim about it depends on.

use std::collections::BTreeSet;

use flick_core::project::{Compilation, Descriptions};
use flick_explore::{Explored, Finding, search};
use flick_spec::Term;

use crate::handled::gives;
use crate::saved_machines::{Saved, packaged};
use crate::specs::{read_with, upload};
use crate::systems::checked;

const ANSWERS: &str = include_str!("modelled/Answers.fl");
const CLIENT: &str = include_str!("modelled/Client.fl");
const LINE: &str = include_str!("modelled/Line.fl");

const RULES: &str = "import App.Answers as Answers
import App.Line as Line

spec Rules for Upload {
  adapter Line.once
  scenario \"a copy of the first answer\" {
    start
    send Publish
    send Wire Answers.Repeat
    send Read
    send Publish
    send Wire Answers.Arrive
    send Read
    expect commands [Stale 1]
    expect phase Publishing
  }
  scenario \"nothing to read, and no more copies\" {
    start
    send Read expect rejected Unhandled
    send Publish
    send Wire Answers.Repeat
    send Wire Answers.Repeat expect rejected Unhandled
  }
  invariant \"two attempts\" on state = state.issued <= 2
}
";

/// The program prints the same on every target: `tests/run/machine/service.fl`.
#[test]
fn a_model_answers_a_check_as_it_does_the_program() {
    gives(
        include_str!("../../../tests/run/machine/service.fl"),
        include_str!("../../../tests/run/machine/service.stdout"),
    );
}

fn modules(answers: &str) -> [(&str, String); 4] {
    [
        ("Upload", upload()),
        ("Answers", answers.to_owned()),
        ("Client", CLIENT.to_owned()),
        ("Line", LINE.to_owned()),
    ]
}

#[test]
fn what_happens_to_a_service_by_itself_is_tried_in_each_order() {
    insta::assert_snapshot!(checked(&modules(ANSWERS), RULES));
}

/// The counts are those of a search written apart from this one. What the
/// service keeps tells two states apart that show the same.
#[test]
fn states_that_show_the_same_go_on_by_what_the_service_keeps() {
    for (copies, states, steps, views) in [(0, 7, 6, 7), (1, 21, 24, 11), (2, 44, 59, 15)] {
        let line = LINE.replace("copies = 1", &format!("copies = {copies}"));
        let upload = upload();
        let modules = [
            ("Upload", &*upload),
            ("Answers", ANSWERS),
            ("Client", CLIENT),
            ("Line", &line),
        ];
        let rules = "import App.Line as Line\n\nspec Rules for Upload {\n  adapter Line.once\n}\n";
        let found = read_with(&modules, rules, |machine, reader, spec, _| {
            let found = search(Explored::of(machine, spec), reader, spec);
            assert_eq!(found.findings, [Finding::VerifiedFinite]);
            let shown: BTreeSet<_> = found.reached.states.iter().map(Term::to_string).collect();
            let reached = found.reached;
            (reached.states.len(), reached.steps.len(), shown.len())
        });
        assert_eq!(found, (states, steps, views), "{copies}");
    }
}

/// A claim is about the code of the model too, wherever that comes from.
#[test]
fn a_model_of_a_package_is_a_part_of_what_the_claim_is_about() {
    let own = |text: &str| text.replace("App.Answers", "Answers");
    let whole = |rules: &str| format!("module App.Rules exposing (Rules)\n\n{rules}");
    let rules = whole(&own(RULES).replace(
        "spec Rules",
        "import App.Upload as Upload\nimport Machine.Spec exposing (plugin spec)\n\nspec Rules",
    ));
    let (upload, line) = (
        upload(),
        own(LINE).replace("import Answers as Answers", "import Answers"),
    );
    let rules = rules.replace("import Answers as Answers", "import Answers");
    let app = [
        ("Upload", &*upload),
        ("Client", CLIENT),
        ("Line", &line),
        ("Rules", &rules),
    ];
    let digest = |compilation: &Compilation| {
        let found = Descriptions::new(&compilation.modules).specs();
        let system = found[0].system.as_ref().expect("a system");
        system.digest.clone().expect("a digest")
    };
    let package = own(ANSWERS);
    let from = |source: Option<&str>, saved: &Saved| {
        let run = packaged(("Answers", source), &app, "one", saved);
        let (compilation, saved) = run.expect("a clean run");
        (digest(&compilation), saved)
    };
    let (first, saved) = from(Some(&package), &Saved::new());
    // the interface and the code of the saved package, without its sources
    let (again, fresh) = from(None, &saved);
    assert!(fresh.is_empty());
    assert_eq!(first, again);
    let laid_out = package.replace("let state = {", "// one copy less\n        let state = {");
    assert_ne!(package, laid_out);
    assert_eq!(first, from(Some(&laid_out), &Saved::new()).0);
    let changed = package.replace("kept.copies - 1", "kept.copies - 2");
    assert_ne!(package, changed);
    assert_ne!(first, from(Some(&changed), &Saved::new()).0);
}
