//! State machines in the browser REPL: one typed as a phrase, and a program
//! with one, as a page compiles it to stop at its steps.

use serde_json::Value;

use super::ReplSession;
use crate::tests::populate_test_package;

const UPLOADER: &str = include_str!("../../../docs/e2e/fixtures/uploader.fl");

fn json(text: &str) -> Value {
    let answer: Value = serde_json::from_str(text).expect("valid JSON");
    assert_ne!(answer["ok"], false, "{answer}");
    answer
}

fn session() -> ReplSession {
    let mut wasm = ReplSession::new();
    populate_test_package(
        &mut wasm.virtual_pkgs.lock().expect("packages"),
        "machine",
        flick_plugin_machine::MachinePlugin,
    );
    let selected = wasm.select_packages(vec!["machine".to_owned()]);
    assert_eq!(selected, ["std", "machine"]);
    wasm
}

#[test]
fn a_program_with_a_machine_runs_under_the_debugger() {
    let mut wasm = session();
    assert_eq!(json(&wasm.save_program(UPLOADER))["module"], "Main");
    let resolved = json(&wasm.debug_command(":break machine Main"));
    assert_eq!(resolved["input"], ":break machine Main");
    let run = json(&wasm.submit("Main.main ()"));
    assert!(run["vm"]["memory_ir_cbor_b64"].is_string(), "{run}");
    let sources = json(&wasm.debug_sources());
    let mut sources = sources.as_array().expect("sources").iter();
    assert!(sources.any(|one| one["path"] == "repl/Main.fl"));
}

#[test]
fn a_machine_typed_as_a_phrase_declares_its_names() {
    let mut wasm = session();
    json(&wasm.submit("import Machine exposing (plugin machine)"));
    let lamp = "machine Lamp {
  initial Dark
  state Dark | Light
  event Press
  on Dark + Press -> Light
  otherwise reject
}";
    assert_eq!(json(&wasm.submit(lamp))["phrase"]["expression"], false);
    let step = json(&wasm.submit("step initial Press"));
    assert_eq!(step["phrase"]["expression"], true, "{step}");
    let resolved = json(&wasm.debug_command(":break machine Repl.P2"));
    assert_eq!(resolved["input"], ":break machine Repl.P2");
}
