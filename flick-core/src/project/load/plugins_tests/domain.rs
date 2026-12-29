//! Whether the contract of a source allows any input.

use super::definitions::{contracted, defined, main_with};
use super::host;
use crate::logic::contract::{ContractFailure, Domain, Value};

/// What is found of `f` in a module that has `rest`.
fn domain_of(rest: &str) -> Result<Domain, ContractFailure> {
    let found = defined(&host(&main_with("f", rest)));
    let key = found.key("App.Main", "f").expect("declared");
    found.reading().domain(&key).expect("a function")
}

/// What is found of an `f : Int -> Int` with these clauses.
fn with(clauses: &[&str]) -> Result<Domain, ContractFailure> {
    domain_of(&contracted("f", clauses, "n"))
}

fn only(value: i128) -> Domain {
    Domain::Inhabited(vec![Value::Int(value)])
}

#[test]
fn an_allowed_input_is_named() {
    let any = domain_of("f : Int -> Bool -> Int\nlet f n _ = n + 1\n");
    assert!(matches!(any, Ok(Domain::Inhabited(input)) if input.len() == 2));
    assert_eq!(
        with(&["require (n == 2147483647)"]),
        Ok(only(2_147_483_647))
    );
    assert_eq!(
        with(&["require (n <= -2147483648)"]),
        Ok(only(-2_147_483_648))
    );
    assert_eq!(with(&["require ((n < 0 && 0 < n) || n == 5)"]), Ok(only(5)));
    // an effect of the body says nothing of the clauses
    let effect = "\
import Host exposing (Console)

f : Int ->{Console} Unit
let f n
where
  require (n == 3)
=
  if n == 4 then Console.stdout_line \"four\"
";
    assert_eq!(domain_of(effect), Ok(only(3)));
}

#[test]
fn clauses_that_contradict_each_other_allow_none() {
    let ensures = "ensure (fun r -> r == 7)";
    for clauses in [
        &["require false", ensures][..],
        &["require (n < 0)", "require (n > 0)", ensures],
        &["require (n < 0 && n > 0)"],
        &["require (n - 1 >= 2147483647)"],
    ] {
        assert_eq!(with(clauses), Ok(Domain::Empty), "{clauses:?}");
    }
    let flags = "\
f : Bool -> Int
let f flag
where
  require flag
  require (not flag)
=
  1
";
    assert_eq!(domain_of(flags), Ok(Domain::Empty));
}

#[test]
fn a_clause_reads_a_function_as_far_as_the_logic_knows_it() {
    let calls = |helper: &str| {
        let f = contracted("f", &["require (n == 2)", "require (step n == 3)"], "n");
        domain_of(&format!("{helper}{f}"))
    };
    let exact = contracted(
        "step",
        &["ensure (fun r -> r == n + 1)"],
        "if n < 9 then n + 1 else n",
    );
    let kept = exact.replace("ensure (", "require (n < 9)\n  ensure (");
    assert_eq!(calls(&kept), Ok(only(2)));
    // its contract is not kept, so what it returns is unknown
    assert!(matches!(calls(&exact), Err(ContractFailure::Refused(_))));
}
