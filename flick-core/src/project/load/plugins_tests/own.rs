//! Whether a function of a source keeps its own contract, and where it does
//! not. Each expectation follows from the source alone.

use super::definitions::{contracted, defined, main_with};
use super::host;
use crate::logic::contract::{Breach, INT_MAX, INT_MIN, Value, Verdict};

/// What is found of `f` in a module that has `rest`.
fn own(rest: &str) -> Verdict<Breach> {
    let found = defined(&host(&main_with("f", rest)));
    let key = found.key("App.Main", "f").expect("declared");
    found.reading().own(&key)
}

fn breach(input: &[i128], value: Option<i128>) -> Verdict<Breach> {
    Verdict::Refuted(Breach {
        input: input.iter().copied().map(Value::Int).collect(),
        value: value.map(Value::Int),
    })
}

/// A `consume` of an inventory, named `f`.
fn consume(require: &str, body: &str) -> String {
    format!(
        "f : Int -> Int -> Int\nlet f available used\nwhere\n  require ({require})\n  \
         ensure (fun remaining -> 0 <= remaining && remaining + used == available)\n=\n  {body}\n"
    )
}

const ALLOWED: &str = "0 <= used && used <= available";

#[test]
fn a_function_that_keeps_its_contract_is_proved() {
    assert_eq!(own(&consume(ALLOWED, "available - used")), Verdict::Proved);
    // without a contract it has to give a value for every argument
    assert_eq!(
        own("f : Int -> Int\nlet f n = if n < 0 then 0 else n\n"),
        Verdict::Proved
    );
    assert_eq!(
        own("f : a -> Bool -> (a, Bool)\nlet f x b = (x, not b)\n"),
        Verdict::Proved
    );
    let helper = contracted(
        "low",
        &["require (n < 9)", "ensure (fun r -> r == n + 1)"],
        "n + 1",
    );
    let calls = format!("{helper}f : Int -> Int\nlet f n = if n < 5 then low n else 5\n");
    assert_eq!(own(&calls), Verdict::Proved);
}

#[test]
fn a_breach_names_an_allowed_input_and_what_comes_of_it() {
    // only the largest number leaves the range, on the way to a result in it
    let cancelled = own(&consume(ALLOWED, "available - used + 1 - 1"));
    assert_eq!(cancelled, breach(&[INT_MAX, 0], None));
    assert_eq!(
        own("f : Int -> Int\nlet f n = n + 1\n"),
        breach(&[INT_MAX], None)
    );
    assert_eq!(
        own("f : Int -> Int\nlet f n = n - 1\n"),
        breach(&[INT_MIN], None)
    );

    let wrong = own(&consume(
        "0 <= used && used <= 1 && available == 1",
        "available",
    ));
    assert_eq!(wrong, breach(&[1, 1], Some(1)));

    // the clause is over the integers, and the body is not
    let next = contracted("f", &["require (0 <= n + 1 && n != -1)"], "n + 1");
    assert_eq!(own(&next), breach(&[INT_MAX], None));

    let one = |body: &str| contracted("f", &["require (n == 3)", "ensure (fun r -> n <= r)"], body);
    assert_eq!(own(&one("n")), Verdict::Proved);
    assert_eq!(own(&one("n - 1")), breach(&[3], Some(2)));
}

#[test]
fn a_result_that_only_a_contract_allows_is_no_breach() {
    // it returns 0 here and promises less
    let part = contracted(
        "part",
        &["ensure (fun r -> 0 <= r)"],
        "if n < 9 then 0 else 1",
    );
    let calling = |promise: &str| {
        let f = contracted("f", &["require (n == 2)", promise], "part n");
        own(&format!("{part}{f}"))
    };
    assert_eq!(calling("ensure (fun r -> r == 0)"), Verdict::Unproved);
    assert_eq!(calling("ensure (fun r -> r == 1)"), breach(&[2], Some(0)));
    // the call itself is not allowed, and nothing comes of it
    let part = contracted("part", &["require (0 < n)"], "1");
    let f = contracted("f", &["ensure (fun r -> r == 1)"], "part n");
    assert_eq!(own(&format!("{part}{f}")), Verdict::Unproved);
}

#[test]
fn a_function_outside_the_domain_is_refused() {
    let effect = "\
import Host exposing (Console)

f : Int ->{Console} Unit
let f n = if n == 4 then Console.stdout_line \"four\"
";
    let recursive = "f : Int -> Int\nlet f n = if n < 1 then 0 else f (n - 1)\n";
    for rest in [effect, recursive, "f : Int -> Int\nlet f n = n * n\n"] {
        let found = own(rest);
        assert!(matches!(found, Verdict::Refused(_)), "{rest}: {found:?}");
    }
}
