//! Whether a pair of functions has a meaning to compare. The cases are those of
//! the decision table of the specification that `own` settles.

use super::super::definitions::main_with;
use super::{MAIN, defined};
use crate::logic::contract::{Breach, INT_MAX, INT_MIN, Value, Verdict};
use crate::project::Definitions;
use crate::project::comparison::{Own, Pairs};

const ALLOWED: &str = "0 <= used && used <= available";
const BASELINE: &str = "if used == available then 0 else available - used";

/// A `consume` of an inventory, named `f`.
fn consume(require: &str, body: &str) -> String {
    format!(
        "f : Int -> Int -> Int\nlet f available used\nwhere\n  require ({require})\n  \
         ensure (fun remaining -> 0 <= remaining && remaining + used == available)\n=\n  {body}\n"
    )
}

/// What `own` is of `f`, given as the source of each revision.
fn own(old: &str, new: &str) -> Own {
    let [old, new] = [old, new].map(|rest| defined(&[(MAIN, &main_with("f", rest))]));
    let key = |revision: &Definitions| revision.key("App.Main", "f");
    let (from, to) = (key(&old).expect("declared"), key(&new).expect("declared"));
    Pairs::new(&old, &new).own(&from, &to)
}

fn breach(input: [i128; 2], value: Option<i128>) -> Verdict<Breach> {
    Verdict::Refuted(Breach {
        input: input.map(Value::Int).to_vec(),
        value: value.map(Value::Int),
    })
}

#[test]
fn a_pair_that_keeps_its_contracts_can_be_compared() {
    let old = consume(ALLOWED, BASELINE);
    assert_eq!(own(&old, &consume(ALLOWED, "available - used")), Own::Met);
    // the candidate may allow less, or have no contract at all
    let fewer = consume(&format!("{ALLOWED} && used == 0"), "available - used");
    assert_eq!(own(&old, &fewer), Own::Met);
    let bare = |body: &str| format!("f : Int -> Int -> Int\nlet f a b = {body}\n");
    assert_eq!(own(&bare("a"), &bare("if a < b then a else b")), Own::Met);
}

#[test]
fn a_candidate_that_breaks_an_allowed_input_is_a_change() {
    let old = consume(ALLOWED, BASELINE);
    let new = consume(ALLOWED, "available - used + 1 - 1");
    let found = breach([INT_MAX, 0], None);
    assert_eq!(
        own(&old, &new),
        Own::Candidate {
            found,
            allowed: true
        }
    );
}

#[test]
fn a_candidate_that_breaks_only_what_was_not_allowed_is_an_error_of_its_own() {
    let old = consume(ALLOWED, BASELINE);
    let new = consume("0 <= used", BASELINE);
    let Own::Candidate { found, allowed } = own(&old, &new) else {
        panic!("the candidate breaks its contract");
    };
    let Verdict::Refuted(Breach { input, .. }) = found else {
        panic!("{found:?}");
    };
    let [Value::Int(available), Value::Int(used)] = input[..] else {
        panic!("{input:?}");
    };
    assert!(!allowed && 0 <= used && available < used, "{input:?}");
    // the only such input
    let one = format!("used == 1 && available == {INT_MIN}");
    let found = breach([INT_MIN, 1], None);
    let new = consume(&one, BASELINE);
    assert_eq!(
        own(&old, &new),
        Own::Candidate {
            found,
            allowed: false
        }
    );
}

#[test]
fn a_baseline_that_breaks_its_contract_has_nothing_to_preserve() {
    let one = "used == 1 && available == 1";
    let (wrong, right) = (consume(one, "available"), consume(one, "available - used"));
    let found = || breach([1, 1], Some(1));
    assert_eq!(own(&wrong, &right), Own::Baseline(found()));
    assert_eq!(own(&wrong, &wrong), Own::Baseline(found()));
}

#[test]
fn a_contract_without_inputs_says_nothing() {
    let none = consume("used < 0 && 0 < used", "available - used");
    assert_eq!(own(&none, &none), Own::Empty);
    // also when the candidate allows some, whatever it does there
    assert_eq!(own(&none, &consume(ALLOWED, "available")), Own::Empty);
    // and the domain that counts is that of the baseline
    let old = consume(ALLOWED, BASELINE);
    assert_eq!(own(&old, &none), Own::Met);
}

#[test]
fn a_revision_outside_the_domain_leaves_it_open() {
    let (inside, outside) = (
        consume(ALLOWED, "available - used"),
        consume(ALLOWED, "available * 1 - used"),
    );
    let Own::Candidate { found, allowed } = own(&inside, &outside) else {
        panic!("refused");
    };
    assert!(
        matches!(found, Verdict::Refused(_)) && !allowed,
        "{found:?}"
    );
    let found = own(&outside, &inside);
    assert!(
        matches!(found, Own::Baseline(Verdict::Refused(_))),
        "{found:?}"
    );
}

#[test]
fn a_constant_is_compared_and_a_function_of_the_host_is_not() {
    let constant = |value: i32| format!("f : Int\nlet f = {value}\n");
    assert_eq!(own(&constant(1), &constant(2)), Own::Met);
    let host = "f : Int -> Int\nforeign pure f from inline \"(n) => n\"\n";
    let flick = "f : Int -> Int\nlet f n = if n < 0 then 0 else n\n";
    let Own::Baseline(Verdict::Refused(refused)) = own(host, flick) else {
        panic!("refused");
    };
    assert!(refused.why.contains("foreign"), "{}", refused.why);
}
