//! What the experiment answers, kept as data for the reference model and as
//! Lean. `just formal-proofs` writes both again.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;
use std::{env, fs};

use super::cases::{Example, at_number, examples};
use super::evidence::Evidence;
use super::lean::lean;
use super::prover::evidence;
use super::{Definitions, Equation, replay};
use crate::iface::Namespace;
use crate::ir::tests::check_text;
use crate::logic::Failure;
use crate::logic::conversion::digest;
use crate::source::{SourceMap, Span};
use crate::types::Form;

const MODULE: &str = "App.IndexInduction";

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn source() -> String {
    fs::read_to_string(root().join("tests/index_induction/Defs.fl")).expect("the definitions")
}

/// The definitions of `source`, checked again each time: a reader shares
/// nothing with the prover but the data.
fn checked(source: &str) -> Definitions {
    let (_, interface) = check_text(MODULE, source).expect("the definitions check");
    let mut equations: Vec<Equation> = (interface.exports.iter())
        .filter(|e| e.entity.namespace == Namespace::Type)
        .filter_map(|e| match &e.definition.as_ref()?.form {
            Form::TypeLet {
                body: Some(body), ..
            } => Some(Equation {
                module: e.entity.module.clone(),
                name: e.entity.name.clone(),
                digest: digest(body),
                body: Arc::clone(body),
            }),
            _ => None,
        })
        .collect();
    equations.sort_by(|a, b| a.name.cmp(&b.name));
    Definitions {
        module: MODULE.to_owned(),
        equations,
        span: Span::new(SourceMap::default().add("t.fl", ""), 0, 0),
    }
}

/// The answer of a reader of `example`, who gets it as data.
fn answer(definitions: &Definitions, example: &Example) -> &'static str {
    let Ok(evidence) = serde_json::from_value::<Evidence>(example.evidence.clone()) else {
        return "malformed";
    };
    match replay(definitions, &example.goal, &evidence) {
        Ok(()) => "proved",
        Err(Failure::Disproved { .. }) => "disproved",
        Err(Failure::Unproved { .. }) => "unproved",
        Err(Failure::Refused(_)) => "outside",
        Err(Failure::Exhausted { .. }) => "exhausted",
        Err(Failure::Invalid { .. }) => "malformed",
        Err(other) => panic!("{}: {other:?}", example.name),
    }
}

/// Compares `path` with `text`, or writes it when asked to.
fn kept(path: &Path, text: &str) {
    if env::var_os("FLICK_FORMAL_PROOFS").is_some() {
        fs::write(path, text).expect("write the evidence");
        return;
    }
    let kept = fs::read_to_string(path).unwrap_or_default();
    assert!(
        kept == text,
        "{} is stale: run `just formal-proofs`",
        path.display()
    );
}

/// The kept evidence, read from its files.
fn exported() -> Vec<Example> {
    let read = |file: &str| {
        let text = fs::read_to_string(root().join("tests/index_induction").join(file));
        serde_json::from_str::<Vec<Example>>(&text.expect("the evidence"))
            .expect("a list of examples")
    };
    [read("proved.json"), read("refused.json")].concat()
}

#[test]
fn the_evidence_is_kept_as_data_and_as_lean() {
    let definitions = checked(&source());
    let examples = examples(&definitions);
    let (proved, refused): (Vec<_>, Vec<_>) = examples.iter().partition(|e| e.answer == "proved");
    for (file, examples) in [("proved.json", proved), ("refused.json", refused)] {
        let lines: Vec<String> = (examples.iter())
            .map(|e| serde_json::to_string(e).expect("an example is data"))
            .collect();
        kept(
            &root().join("tests/index_induction").join(file),
            &format!("[\n{}\n]\n", lines.join(",\n")),
        );
    }
    let lean = lean(&definitions, &examples).expect("the examples have a Lean form");
    kept(&root().join("formal/FormalCert/Gen/Induction.lean"), &lean);
}

#[test]
fn exported_evidence_replays_over_definitions_checked_again() {
    let definitions = checked(&source());
    let wrong: Vec<String> = (exported().iter())
        .filter(|e| answer(&definitions, e) != e.answer)
        .map(|e| {
            let got = answer(&definitions, e);
            format!("{}: {got}, not {}", e.name, e.answer)
        })
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Evidence for one version of a definition proves nothing about another,
/// also with the digest of the new one written into it.
#[test]
fn evidence_of_a_changed_definition_is_refused() {
    let changed = source().replace("| 0 -> b", "| 0 -> 0");
    let definitions = checked(&changed);
    let mut example = (exported().into_iter())
        .find(|e| e.name == "add_comm")
        .expect("the example");
    assert_eq!(answer(&definitions, &example), "malformed");
    let new = (definitions.equations.iter())
        .find(|e| e.name == "Add")
        .expect("the definition");
    example.evidence["definitions"]["Add"] = new.digest.clone().into();
    assert_eq!(answer(&definitions, &example), "disproved");
}

/// The checker of programs knows nothing of the lemmas: the lengths stay
/// different types there, and only the reduction of `Add` relates them, also
/// where a branch says that a length is `Succ m`.
#[test]
fn ordinary_conversion_does_not_use_the_lemma() {
    let append = "append : forall n m a. Vec n a -> Vec m a -> Vec (Add n m) a\n\
                  let rec append xs ys =\n  match xs with\n  | VNil -> ys\n  \
                  | VCons x rest -> VCons x (append rest ys)\n";
    let appended = check_text(MODULE, &format!("{}\n{append}", source()));
    assert!(appended.is_ok(), "{:?}", appended.err());
    let with = |ty: &str| format!("{}\nmove : {ty}\nlet move v = v\n", source());
    let refused = check_text(MODULE, &with("Vec (Add n 0) a -> Vec n a"));
    let codes = refused.map_or_else(
        |all| all.iter().map(|d| d.code.to_string()).collect(),
        |_| Vec::new(),
    );
    assert_eq!(codes, ["FLICK-T101"]);
    for ty in [
        "Vec (Add 0 n) a -> Vec n a",
        "Vec (Add (Succ n) m) a -> Vec (Succ (Add n m)) a",
    ] {
        assert!(check_text(MODULE, &with(ty)).is_ok(), "{ty}");
    }
}

/// `cargo test --release -p flick-core --lib induction::tests::costs -- --ignored --nocapture`
#[test]
#[ignore = "a measurement"]
fn costs() {
    let definitions = checked(&source());
    let time = |goal: &_, evidence: &Evidence| {
        let mut best = f64::INFINITY;
        for _ in 0..200 {
            let start = Instant::now();
            let _ = replay(&definitions, goal, evidence);
            best = best.min(start.elapsed().as_secs_f64() * 1e6);
        }
        best
    };
    let row = |name: &str, e: &Evidence| {
        let goal = &e.lemmas.last().expect("a lemma").statement;
        let (rules, steps) = (e.lemmas.iter())
            .map(|l| l.proof.size())
            .fold((0, 0), |(r, s), (a, b)| (r + a, s + b));
        let bytes = serde_json::to_string(e).expect("data").len();
        let answer = match replay(&definitions, goal, e) {
            Ok(()) => "proved",
            Err(Failure::Exhausted { .. }) => "exhausted",
            Err(_) => "refused",
        };
        println!(
            "| `{name}` | {answer} | {rules} | {steps} | {bytes} | {:.1} |",
            time(goal, e)
        );
    };
    for example in exported().iter().filter(|e| e.answer == "proved") {
        let evidence = serde_json::from_value(example.evidence.clone()).expect("evidence");
        row(&example.name, &evidence);
    }
    for n in [10, 100, 300, 500] {
        let [conversion, lemma] = at_number(n);
        for (how, lemmas) in [("conversion", conversion), ("lemma", lemma)] {
            let evidence = evidence(&definitions, lemmas).expect("a proof");
            row(&format!("Add {n} 0 = {n}, by {how}"), &evidence);
        }
    }
}
