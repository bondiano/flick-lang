//! Whether a function of a source gives the same value in two revisions.
//! Each expectation follows from the two sources alone.

use super::comparison::{Files, LOW, MAIN, defined};
use super::definitions::{contracted, main_with};
use crate::logic::contract::{
    Budgets, Closed, ContractFailure, Difference, INT_MAX, Value, Verdict, same_value,
};
use crate::project::Definitions;

/// `f` of the main module.
fn closed(found: &Definitions, revision: &str) -> Result<Closed, ContractFailure> {
    let key = found.key("App.Main", "f").expect("declared");
    found.reading().closed(&key, revision)
}

/// What is found of `f` in two revisions of a project, for what the first
/// one requires.
fn compared(old: Files, new: Files) -> Verdict<Difference> {
    let (from, to) = (defined(old), defined(new));
    let [old, new] = [closed(&from, "baseline"), closed(&to, "candidate")]
        .map(|one| one.unwrap_or_else(|why| panic!("{why:?}")));
    let key = from.key("App.Main", "f").expect("declared");
    let assumed = from
        .reading()
        .required(&key, &[], "baseline")
        .expect("closed");
    same_value(&old, &new, &assumed, &to.lang, Budgets::default())
}

/// What is found of `f` in two versions of the main module.
fn main_of(old: &str, new: &str) -> Verdict<Difference> {
    let [old, new] = [old, new].map(|rest| main_with("f", rest));
    compared(&[(MAIN, &old)], &[(MAIN, &new)])
}

/// Two bodies of one signature.
fn bodies(signature: &str, old: &str, new: &str) -> Verdict<Difference> {
    let [old, new] = [old, new].map(|body| format!("f : {signature}\nlet f {body}\n"));
    main_of(&old, &new)
}

/// The witness, as the source would write its values.
fn differs(verdict: &Verdict<Difference>) -> (Vec<String>, String, Option<String>) {
    let Verdict::Refuted(found) = verdict else {
        panic!("{verdict:?}");
    };
    (
        found.input.iter().map(Value::to_string).collect(),
        found.baseline.to_string(),
        found.candidate.as_ref().map(Value::to_string),
    )
}

fn witness(input: &[&str], old: &str, new: &str) -> (Vec<String>, String, Option<String>) {
    let input = input.iter().map(|&value| value.to_owned()).collect();
    (input, old.to_owned(), Some(new.to_owned()))
}

const CLAMP: &str = "low high n = if n < low then low else if high < n then high else n";

#[test]
fn another_spelling_of_the_same_function_is_proved() {
    for (signature, old, new) in [
        ("Int -> Int", "n = if n == 3 then 3 else n", "n = n"),
        (
            "Bool -> Bool -> Bool",
            "paid held = if paid then not held else false",
            "paid held = paid && not held",
        ),
        (
            "Int -> Int -> Int -> Int",
            CLAMP,
            "a b c = if a <= c then (if c <= b then c else b) else a",
        ),
        (
            "Int -> Int -> (Int, Bool)",
            "a b = (if a < b then a else b, a == b)",
            "a b = if a < b then (a, false) else (b, b == a)",
        ),
        (
            "a -> a -> Bool -> a",
            "one other first = if first then one else other",
            "x y swap = if not swap then y else x",
        ),
        ("Unit -> Unit", "u = u", "_ = ()"),
        ("Int -> Int", "_ = 1", "n = if n < 0 then 1 else 1"),
    ] {
        assert_eq!(bodies(signature, old, new), Verdict::Proved, "{new}");
    }
}

#[test]
fn a_difference_is_shown_at_an_input_with_both_values() {
    // only one input has another result
    let bound = bodies("Int -> Bool", "n = n < 7", "n = n <= 7");
    assert_eq!(differs(&bound), witness(&["7"], "false", "true"));
    let one = bodies("Int -> Int", "n = n", "n = if n == 41 then 0 else n");
    assert_eq!(differs(&one), witness(&["41"], "41", "0"));
    let owed = "paid n = if paid then n else 0";
    let off = "paid n = if paid then n else if n == -8 then 1 else 0";
    assert_eq!(
        differs(&bodies("Bool -> Int -> Int", owed, off)),
        witness(&["false", "-8"], "0", "1")
    );
    let least = bodies("Int -> Bool", "n = n < -2147483647", "_ = false");
    assert_eq!(differs(&least), witness(&["-2147483648"], "true", "false"));
    // the result may keep a weak promise and still differ
    let clamp = "low high n = if n < low then low else if high < n then low else n";
    let Verdict::Refuted(found) = bodies("Int -> Int -> Int -> Int", CLAMP, clamp) else {
        panic!("it differs above the range");
    };
    let [Value::Int(low), Value::Int(high), Value::Int(n)] = found.input[..] else {
        panic!("{found:?}");
    };
    assert!(low <= n && high < n && low != high, "{found:?}");
    assert_eq!(found.baseline, Value::Int(high));
    assert_eq!(found.candidate, Some(Value::Int(low)));
}

#[test]
fn arguments_are_matched_by_position_and_not_by_name() {
    let signature = "Int -> Int -> Int";
    assert_eq!(bodies(signature, "a b = a", "b a = b"), Verdict::Proved);
    let turned = bodies(signature, "a b = a", "b a = a");
    let Verdict::Refuted(found) = turned else {
        panic!("{turned:?}");
    };
    assert_eq!(found.baseline, found.input[0]);
    assert_eq!(found.candidate.as_ref(), Some(&found.input[1]));
    // one that the baseline does not name decides the result
    let used = bodies(signature, "_ b = b", "a b = if a == 9 then 0 else b");
    let (input, _, _) = differs(&used);
    assert_eq!(input[0], "9");
}

#[test]
fn a_helper_is_read_in_its_own_revision() {
    let main = "\
module App.Main exposing (f)

import App.Low as Low

step : Int -> Int
let step n = if n < 0 then 0 else n

f : Int -> Int
let f n = step (Low.step n)
";
    let low = |limit: &str| {
        format!(
            "module App.Low exposing (step)\n\n\
             step : Int -> Int\nlet step n = if {limit} < n then {limit} else n\n"
        )
    };
    let (ten, eleven) = (low("10"), low("11"));
    let found = compared(
        &[(MAIN, main), (LOW, &ten)],
        &[(MAIN, main), (LOW, &eleven)],
    );
    let Verdict::Refuted(found) = found else {
        panic!("{found:?}");
    };
    assert!(matches!(found.input[..], [Value::Int(n)] if n > 10));
    assert_eq!(found.baseline, Value::Int(10));
    assert_eq!(found.candidate, Some(Value::Int(11)));

    let alone = "\
module App.Main exposing (f)

f : Int -> Int
let f n = if n < 0 then 0 else if n < 10 then n else 10
";
    let found = compared(&[(MAIN, main), (LOW, &ten)], &[(MAIN, alone)]);
    assert_eq!(found, Verdict::Proved);
}

#[test]
fn what_a_contract_promises_does_not_stand_for_what_a_helper_returns() {
    let calling = |body: &str| {
        let helper = contracted("part", &["ensure (fun r -> 0 <= r || r < 0)"], body);
        format!("{helper}f : Int -> Int\nlet f n = part n\n")
    };
    let old = calling("if n < 5 then n else 5");
    let same = calling("if 5 < n then 5 else n");
    assert_eq!(main_of(&old, &same), Verdict::Proved);
    let Verdict::Refuted(found) = main_of(&old, &calling("n")) else {
        panic!("both keep the promise and differ above 5");
    };
    assert_eq!(found.baseline, Value::Int(5));
    assert_eq!(found.candidate.as_ref(), Some(&found.input[0]));
}

#[test]
fn data_is_compared_by_constructors_and_fields() {
    let types = "type Size =\n  | Small\n  | Large Int Bool\n\n";
    let sized = |body: &str| format!("{types}f : Int -> Size\nlet f n = {body}\n");
    let old = sized("if n < 10 then Small else Large n true");
    let same = sized("if 9 < n then Large n (9 < n) else Small");
    assert_eq!(main_of(&old, &same), Verdict::Proved);
    let field = sized("if n < 10 then Small else Large n (n != 12)");
    assert_eq!(
        differs(&main_of(&old, &field)),
        witness(&["12"], "Large 12 true", "Large 12 false")
    );
    let other = sized("if n < 10 then Small else if n == 12 then Small else Large n true");
    assert_eq!(
        differs(&main_of(&old, &other)),
        witness(&["12"], "Large 12 true", "Small")
    );
}

#[test]
fn a_data_type_within_a_function_belongs_to_its_revision() {
    let with = |types: &str, first: &str, last: &str| {
        format!(
            "{types}\n\nstate : Int -> State\nlet state n = if n < 0 then {first} else {last}\n\n\
             f : Int -> Bool\nlet f n = match state n with\n  | {first} -> true\n  | {last} -> false\n"
        )
    };
    // the type has the same name in both and shares no constructor
    let old = with("type State =\n  | Low\n  | High", "Low", "High");
    let renamed = with("type State =\n  | Cold\n  | Warm", "Cold", "Warm");
    assert_eq!(main_of(&old, &renamed), Verdict::Proved);
    let turned = renamed.replace("Cold -> true", "Cold -> n == -3");
    let found = main_of(&old, &turned);
    let (_, old, new) = differs(&found);
    assert_eq!((&*old, new.as_deref()), ("true", Some("false")));
}

#[test]
fn a_type_that_only_a_field_names_belongs_to_its_revision() {
    let main = main_with(
        "f",
        "import App.Low as Low\n\nf : Int -> Int\nlet f n = Low.least n\n",
    );
    let low = |inner: &str| {
        format!(
            "\
module App.Low exposing (least)

type Inner = {inner}

type Outer = Plain Int | Held Inner

outer : Int -> Outer
let outer n = if n < 3 then Plain n else Plain 3

least : Int -> Int
let least n =
  match outer n with
  | Plain m -> m
  | Held _ -> 0
"
        )
    };
    let [old, new] = ["Few Int | Many", "Many | Few Bool"].map(low);
    let [old, new] = [
        [(MAIN, &*main), (LOW, &*old)],
        [(MAIN, &*main), (LOW, &*new)],
    ];
    assert_eq!(compared(&old, &new), Verdict::Proved);
    for (files, revision) in [(&old, "baseline"), (&new, "candidate")] {
        let closed = closed(&defined(files), revision).expect("in the domain");
        let shown = format!("{closed:?}");
        let own = format!("(\"{revision} App.Low\", \"Inner\")");
        assert!(shown.contains(&own), "{shown}");
        assert!(!shown.contains("\"App.Low\""), "{shown}");
    }
}

#[test]
fn a_value_that_does_not_exist_equals_none() {
    let left = bodies("Int -> Int", "n = n", "n = n + 1 - 1");
    let Verdict::Refuted(found) = left else {
        panic!("{left:?}");
    };
    assert_eq!(found.input, [Value::Int(INT_MAX)]);
    assert_eq!(found.baseline, Value::Int(INT_MAX));
    assert_eq!(found.candidate, None);
}

#[test]
fn a_clause_is_assumed_and_met_over_the_integers() {
    // at the greatest `Int` the program could not compute the sum
    let f = |body: &str| contracted("f", &["require (0 <= n + 1)"], body);
    let old = f("n");
    // it differs where the clause is false alone
    assert_eq!(
        main_of(&old, &f("if n < -1 then 0 else n")),
        Verdict::Proved
    );
    for n in ["2147483646", "2147483647"] {
        let there = f(&format!("if n == {n} then 0 else n"));
        assert_eq!(differs(&main_of(&old, &there)), witness(&[n], n, "0"));
    }
}

/// Why what `f` requires cannot be assumed.
fn not_assumed(rest: &str) -> ContractFailure {
    let found = defined(&[(MAIN, &main_with("f", rest))]);
    let key = found.key("App.Main", "f").expect("declared");
    (found.reading().required(&key, &[], "baseline")).expect_err(rest)
}

#[test]
fn a_clause_that_reaches_arithmetic_of_a_helper_is_not_assumed() {
    // the program wraps there, so the clause is `true` for more than it is
    // over the integers
    let total = "total : Int -> Int -> Int\nlet total a b = a + b + b\n\n";
    let less = "less : Int -> Int -> Int\nlet less a b = a - b - b\n\n";
    let turned = "turned : Int -> Int\nlet turned n = -n\n\n";
    let class = "class Weighed a =\n  weight : a -> Int\n\n\
                 instance Weighed Int =\n  let weight n = n + n\n\n";
    for (helper, clauses) in [
        (total, &["require (total n 1 <= 10)"][..]),
        // the first path has none and decides whether an input is allowed
        (
            total,
            &["require (if n < 0 then true else total n 1 <= 10)"],
        ),
        (total, &["require (0 <= n)", "require (total n 1 <= 10)"]),
        (less, &["require (0 <= less n 1)"]),
        (turned, &["require (turned n <= 10)"]),
        (class, &["require (weight n <= 10)"]),
    ] {
        let why = not_assumed(&format!("{helper}{}", contracted("f", clauses, "n")));
        let ContractFailure::Refused(refused) = why else {
            panic!("{clauses:?}: {why:?}");
        };
        assert!(refused.why.contains("arithmetic inside"), "{refused:?}");
    }
}

#[test]
fn a_clause_that_calls_a_function_outside_its_contract_is_not_assumed() {
    let clauses = ["require (n < 100)", "ensure (fun r -> n < r)"];
    let part = contracted("part", &clauses, "1 + n");
    let f = |clauses: &[&str], body: &str| format!("{part}{}", contracted("f", clauses, body));
    let why = not_assumed(&f(&["require (part n <= 10)"], "n"));
    assert!(
        matches!(why, ContractFailure::Precondition { .. }),
        "{why:?}"
    );

    let within = ["require (n < 100)", "require (part n <= 10)"];
    let old = f(&within, "n");
    let above = f(&within, "if 10 <= n then 0 else n");
    assert_eq!(main_of(&old, &above), Verdict::Proved);
    let last = main_of(&old, &f(&within, "if n == 9 then 0 else n"));
    assert_eq!(differs(&last), witness(&["9"], "9", "0"));
}

#[test]
fn the_baseline_alone_says_what_is_compared() {
    let f = |limit: &str, body: &str| {
        let clauses = ["require (0 <= n)", "require (few n)"];
        format!(
            "type Size =\n  | Few\n  | Many\n\n\
             size : Int -> Size\nlet size n = if n < {limit} then Few else Many\n\n\
             few : Int -> Bool\nlet few n = match size n with\n  | Few -> true\n  | Many -> false\n\n{}",
            contracted("f", &clauses, body)
        )
    };
    let old = f("10", "n");
    assert_eq!(
        main_of(&old, &f("20", "if n == 10 then 0 else n")),
        Verdict::Proved
    );
    assert_eq!(
        main_of(&old, &f("20", "if n < 0 then 0 else n")),
        Verdict::Proved
    );
    let within = main_of(&old, &f("5", "if n == 9 then 0 else n"));
    assert_eq!(differs(&within), witness(&["9"], "9", "0"));
}

#[test]
fn a_function_outside_the_domain_is_refused_with_its_reason() {
    let refused = |rest: &str| {
        let found = defined(&[(MAIN, &main_with("f", rest))]);
        match closed(&found, "candidate") {
            Err(ContractFailure::Refused(refused)) => refused.why,
            other => panic!("{rest}: {other:?}"),
        }
    };
    let bound = |from: &str| format!("outer : Int -> Int\nforeign pure outer from {from}\n\n");
    let host = bound("inline \"(n) => n\"");
    let file = bound("\"./host.mjs\" \"outer\"");
    let helper = "helper : Int -> Int\nlet helper n = outer n + 1\n\n";
    for (rest, why) in [
        (
            format!("{host}f : Int -> Int\nlet f n = outer n\n"),
            "foreign",
        ),
        (
            format!("{file}{helper}f : Int -> Int\nlet f n = helper n + 2\n"),
            "foreign",
        ),
        (
            "f : Int -> Int\nlet f n = if n < 1 then 0 else f (n - 1)\n".into(),
            "recurs",
        ),
        ("f : Int -> Int\nlet f n = n * 2\n".into(), "`*`"),
        ("f : String -> String\nlet f s = s\n".into(), "String"),
    ] {
        let said = refused(&rest);
        assert!(said.contains(why), "{rest}: {said}");
    }
    // whatever the body and the target say
    for target in ["js", "go"] {
        let native = |name: &str| {
            format!(
                "{name} : Int -> Int\nlet {name} n = n\n  @native \"./host.mjs\" \"{name}\" when {target}\n\n"
            )
        };
        let caller = format!("{}f : Int -> Int\nlet f n = inner n\n", native("inner"));
        for rest in [native("f"), caller] {
            let said = refused(&rest);
            assert!(said.contains("`@native` code"), "{target}: {said}");
        }
    }
}

#[test]
fn a_refusal_is_at_the_bytes_of_its_own_revision() {
    let source = |comment: &str| {
        let rest = format!("// {comment}\nf : Int -> Int\nlet f n = 1 + n * 2\n");
        main_with("f", &rest)
    };
    for text in [source("price"), source("цена в €, 価格 🧾")] {
        let found = defined(&[(MAIN, &text)]);
        let Err(ContractFailure::Refused(refused)) = closed(&found, "candidate") else {
            panic!("{text}");
        };
        let span = refused.span;
        assert_eq!(&text[span.start as usize..span.end as usize], "n * 2");
    }
}
