//! The evidence of the induction experiment in the reference model: the same
//! files as the compiler's tests read (`tests/index_induction`), replayed by
//! the model's own rule and reducer over definitions it translated itself.

use std::collections::HashMap;
use std::fs;
use std::path::{Path as FsPath, PathBuf};
use std::thread;

use flick_core::iface::Namespace;
use flick_core::logic::conversion::digest;
use flick_core::types::Form;
use flick_model::decls::Decls;
use flick_model::run;
use flick_model::type_let::conversion::Verdict;
use flick_model::type_let::induction::{Reader, eliminated, replay};
use flick_model::type_let::kinds::check_positivity;
use serde_json::Value;

const MODULE: &str = "App.IndexInduction";

fn file(name: &str) -> String {
    let path: PathBuf = FsPath::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/index_induction")
        .join(name);
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The definitions of `source` as the model reads them, and the digest the
/// compiler gives each.
fn checked(source: &str) -> (Decls, HashMap<String, String>) {
    let modules = run::compile_source(source).expect("the definitions check");
    let digests = (modules.iter())
        .flat_map(|m| &m.declarations.exports)
        .filter(|e| e.entity.namespace == Namespace::Type)
        .filter_map(|e| match &e.definition.as_ref()?.form {
            Form::TypeLet {
                body: Some(body), ..
            } => Some((e.entity.name.clone(), digest(body))),
            _ => None,
        })
        .collect();
    (run::decls(&modules), digests)
}

fn examples(name: &str) -> Vec<Value> {
    serde_json::from_str(&file(name)).expect("a list of examples")
}

fn answer((decls, digests): &(Decls, HashMap<String, String>), example: &Value) -> &'static str {
    let reader = Reader {
        module: MODULE,
        decls,
        digests,
    };
    match replay(&reader, &example["goal"], &example["evidence"]) {
        Verdict::Proved => "proved",
        Verdict::Disproved => "disproved",
        Verdict::Unproved => "unproved",
        Verdict::OutsideDomain(_) => "outside",
        Verdict::BudgetExhausted => "exhausted",
        Verdict::InvalidCertificate(_) => "malformed",
    }
}

/// A reduction as deep as the budget allows takes more than a test's stack
/// without optimization.
const DEEP: usize = 64 << 20;

#[test]
fn the_model_answers_as_the_compiler_and_lean_do() {
    let test = thread::Builder::new().stack_size(DEEP).spawn(compare);
    let answers = test.expect("a thread").join();
    assert!(answers.is_ok(), "the model answers otherwise");
}

fn compare() {
    let definitions = checked(&file("Defs.fl"));
    let mut wrong = Vec::new();
    for example in [examples("proved.json"), examples("refused.json")].concat() {
        let got = answer(&definitions, &example);
        if example["answer"] != got {
            wrong.push(format!(
                "{}: {got}, not {}",
                example["name"], example["answer"]
            ));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[test]
fn the_model_refuses_evidence_of_a_changed_definition() {
    let changed = checked(&file("Defs.fl").replace("| 0 -> b", "| 0 -> 0"));
    let mut example = (examples("proved.json").into_iter())
        .find(|e| e["name"] == "add_comm")
        .expect("the example");
    assert_eq!(answer(&changed, &example), "malformed");
    example["evidence"]["definitions"]["Add"] = changed.1["Add"].clone().into();
    assert_eq!(answer(&changed, &example), "disproved");
}

#[test]
fn the_kinds_a_proof_eliminates_are_strictly_positive() {
    let flags = check_positivity(&eliminated(), &HashMap::new());
    assert!(flags.is_ok(), "{flags:?}");
}
