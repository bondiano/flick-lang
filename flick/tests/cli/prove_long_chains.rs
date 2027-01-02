//! `flick prove` on long chains of operators: one nested too deeply for the
//! prover is out of its budget, and never ends the process.

use crate::common::{flick_in, project};
use crate::prove_contracts::{LIB, json_diagnostics};

/// `n + 1 + 1 + …` with `additions` operators.
fn sum(additions: usize) -> String {
    format!("n{}", " + 1".repeat(additions))
}

/// `f` with `body`, a contract with `ensure`, and the helper `long`.
fn module(long: &str, ensure: &str, body: &str) -> String {
    format!(
        "module App.Main exposing (f, long)\n\nlong : Int -> Int\nlet long n = {long}\n\n\
         f : Int -> Int\nlet f n\nwhere\n  require (0 <= n && n <= 10)\n  ensure (fun r -> {ensure})\n=\n  {body}\n"
    )
}

/// The exit code of `flick prove` and the codes of its diagnostics; a process
/// that a signal ended has no exit code.
fn prove(name: &str, source: &str) -> (Option<i32>, Vec<String>) {
    let files = [("flick.toml", LIB), ("src/App/Main.fl", source)];
    let dir = project(&format!("prove_long_chains_{name}"), &files);
    let out = flick_in(&dir, &["--diagnostics", "json", "prove"]);
    let codes = json_diagnostics(&out.stderr)
        .iter()
        .map(|d| d["code"].as_str().expect("a code").to_owned())
        .collect();
    (out.status.code(), codes)
}

/// The answer to a proof that is out of its budget.
fn exhausted() -> (Option<i32>, Vec<String>) {
    (Some(1), vec!["FLICK-T084".to_owned()])
}

#[test]
fn a_chain_past_the_budget_is_not_proved() {
    for additions in [600, 1000, 1500] {
        let source = module("n", "n <= r", &sum(additions));
        let answer = prove(&format!("body_{additions}"), &source);
        assert_eq!(answer, exhausted(), "{additions} additions");
    }
}

#[test]
fn a_chain_of_thousands_is_not_proved() {
    let source = module("n", "n <= r", &sum(5000));
    assert_eq!(prove("thousands", &source), exhausted());
}

#[test]
fn a_helper_or_a_clause_may_have_the_chain() {
    let helper = module(&sum(1500), "n <= r", "long n");
    assert_eq!(prove("helper", &helper), exhausted());
    let clause = module("n", &format!("{} > r", sum(1500)), "n");
    assert_eq!(prove("clause", &clause), exhausted());
}

#[test]
fn a_chain_within_the_budget_is_proved() {
    let source = module("n", "n <= r", &sum(80));
    assert_eq!(prove("within", &source), (Some(0), Vec::new()));
}
