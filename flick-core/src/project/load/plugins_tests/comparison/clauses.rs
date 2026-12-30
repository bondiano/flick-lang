//! What a comparison says of two contracts. Each expectation follows from the
//! clauses alone; most of the bodies are the same.

use Outcome::{Changed, Incomplete, Preserved};
use Status::{Proved, Refused, Refuted, Unproved};

use super::super::definitions::{contracted, main_with};
use super::outcome::{of, said};
use super::{Files, MAIN, defined, function, paths};
use crate::logic::contract::{INT_MAX, Value};
use crate::project::comparison::{
    Compared, Outcome, Reason, Revision, Shows, Side, Status, functions,
};

const ALLOWED: &str = "require (0 <= used && used <= available)";
const PROMISE: &str = "ensure (fun left -> 0 <= left && left + used == available)";

/// A `consume` of an inventory, named `f`.
fn consume(clauses: &[&str]) -> String {
    format!(
        "f : Int -> Int -> Int\nlet f available used\nwhere\n  {}\n=\n  available - used\n",
        clauses.join("\n  ")
    )
}

fn all(domain: Status, guarantee: Status) -> [Status; 4] {
    [Proved, domain, guarantee, Proved]
}

/// The integers of a witness, with their names.
fn integers(arguments: &[(String, Value)]) -> Vec<(&str, i128)> {
    let each = arguments.iter().map(|(name, value)| match value {
        Value::Int(n) => (&**name, *n),
        other => panic!("{name}: {other}"),
    });
    each.collect()
}

fn input(found: &Compared) -> Vec<(&str, i128)> {
    let witness = found.witness.as_ref().expect("a witness");
    assert_eq!(witness.shows, Shows::Input, "{found:?}");
    integers(&witness.arguments)
}

/// The arguments and the result that only the candidate allows.
fn result(found: &Compared) -> (Vec<(&str, i128)>, i128) {
    let witness = found.witness.as_ref().expect("a witness");
    let Shows::Contract(Value::Int(result)) = witness.shows else {
        panic!("{found:?}");
    };
    (integers(&witness.arguments), result)
}

#[test]
fn another_spelling_of_a_contract_is_proved() {
    let old = consume(&[ALLOWED, PROMISE]);
    let turned = consume(&[
        "require (used <= available)",
        "require (0 <= used)",
        "ensure (fun r -> r == available - used)",
        "ensure (fun r -> not (r < 0))",
    ]);
    let names = turned.replace("available", "all").replace("used", "taken");
    for new in [&turned, &names] {
        for (old, new) in [(&old, new), (new, &old)] {
            let found = of(old, new);
            assert_eq!(said(&found), (Preserved, None, Some(all(Proved, Proved))));
            assert_eq!((found.witness, found.wider), (None, None));
        }
    }
    // a clause that says nothing may go
    let empty = consume(&[ALLOWED, PROMISE, "ensure (fun r -> r < r + 1)"]);
    let found = of(&empty, &old);
    assert_eq!(said(&found), (Preserved, None, Some(all(Proved, Proved))));
}

#[test]
fn an_input_that_is_not_allowed_any_more_is_named() {
    let old = consume(&[ALLOWED, PROMISE]);
    let new = consume(&[ALLOWED, "require (used == 0)", PROMISE]);
    let found = of(&old, &new);
    let lost = (Changed, Some(Reason::Domain), Some(all(Refuted, Proved)));
    assert_eq!(said(&found), lost);
    let [("available", available), ("used", used)] = input(&found)[..] else {
        panic!("{found:?}");
    };
    assert!(0 < used && used <= available);
    assert_eq!(found.wider, None);

    // the other way round the candidate only allows more
    let found = of(&new, &old);
    assert_eq!(said(&found), (Preserved, None, Some(all(Proved, Proved))));
    let wider = found
        .wider
        .expect("an input that the baseline did not allow");
    assert!(matches!(integers(&wider)[..], [_, (_, used)] if used != 0));

    let limit = |n: i128| contracted("f", &[&format!("require (n < {n})")], "n");
    let found = of(&limit(10), &limit(9));
    assert_eq!(input(&found), [("n", 9)]);
    assert_eq!(found.wider, None);
}

#[test]
fn a_weaker_promise_is_reported_although_the_bodies_are_equal() {
    let old = consume(&[ALLOWED, PROMISE]);
    let weaker = consume(&[ALLOWED, "ensure (fun left -> 0 <= left)"]);
    let deleted = consume(&[ALLOWED]);
    for new in [&weaker, &deleted] {
        let found = of(&old, new);
        let lost = (Changed, Some(Reason::Guarantee), Some(all(Proved, Refuted)));
        assert_eq!(said(&found), lost);
        let (arguments, result) = result(&found);
        let [("available", available), ("used", used)] = arguments[..] else {
            panic!("{found:?}");
        };
        assert!(0 <= used && used <= available, "{found:?}");
        // the new promise allows it, and the body of neither returns it
        assert!(new == &deleted || 0 <= result, "{found:?}");
        assert!(result < 0 || result + used != available, "{found:?}");
        assert_eq!(
            said(&of(new, &old)),
            (Preserved, None, Some(all(Proved, Proved)))
        );
    }
    // without any clause left
    let promise = |rest: &str| contracted("f", &[&format!("ensure (fun r -> {rest})")], "n");
    let found = of(&promise("r <= n"), &function("f", "n"));
    let lost = (Changed, Some(Reason::Guarantee), Some(all(Proved, Refuted)));
    assert_eq!(said(&found), lost);
    let (arguments, result) = result(&found);
    assert!(
        matches!(arguments[..], [("n", n)] if n < result),
        "{found:?}"
    );
}

#[test]
fn both_contracts_may_lose_something() {
    let old = consume(&[ALLOWED, PROMISE]);
    let new = consume(&[
        ALLOWED,
        "require (used == 0)",
        "ensure (fun left -> 0 <= left)",
    ]);
    let found = of(&old, &new);
    let lost = (Changed, Some(Reason::Domain), Some(all(Refuted, Refuted)));
    assert_eq!(said(&found), lost);
    assert!(input(&found)[1].1 != 0);
}

#[test]
fn a_clause_is_read_over_the_integers() {
    // at the greatest `Int` the program could not compute the sum
    let next = contracted(
        "f",
        &["require (0 <= n + 1)", "ensure (fun r -> r < n + 1)"],
        "n",
    );
    let same = contracted("f", &["require (-1 <= n)", "ensure (fun r -> r <= n)"], "n");
    for (old, new) in [(&next, &same), (&same, &next)] {
        let found = of(old, new);
        assert_eq!(said(&found), (Preserved, None, Some(all(Proved, Proved))));
        assert_eq!(found.wider, None);
    }
    let below = contracted("f", &["require (n + 1 <= 2147483647)"], "n");
    let found = of(&function("f", "n"), &below);
    assert_eq!(input(&found), [("n", INT_MAX)]);
}

#[test]
fn a_clause_reads_the_helpers_of_its_own_revision() {
    let f = |limit: &str| {
        let few = format!("few : Int -> Bool\nlet few = (< {limit})\n\n");
        let clauses = ["require (few n)", "ensure (fun r -> few r)"];
        format!("{few}{}", contracted("f", &clauses, "n"))
    };
    let (ten, twenty) = (f("10"), f("20"));
    let found = of(&twenty, &ten);
    let lost = (Changed, Some(Reason::Domain), Some(all(Refuted, Proved)));
    assert_eq!(said(&found), lost);
    assert!(matches!(input(&found)[..], [("n", 10..20)]), "{found:?}");
    let found = of(&ten, &twenty);
    let lost = (Changed, Some(Reason::Guarantee), Some(all(Proved, Refuted)));
    assert_eq!(said(&found), lost);
    let (arguments, result) = result(&found);
    assert!(
        arguments[0].1 < 10 && (10..20).contains(&result),
        "{found:?}"
    );
    let wider = found.wider.as_deref().map(integers);
    assert!(
        matches!(wider.as_deref(), Some([("n", 10..20)])),
        "{found:?}"
    );
}

#[test]
fn a_result_may_have_fields() {
    let types = "type Size =\n  | Small\n  | Large Int\n\n";
    let f = |promise: &str| {
        format!(
            "{types}f : Int -> Size\nlet f n\nwhere\n  ensure (fun r -> match r with\n    \
             | Small -> true\n    | Large size -> {promise})\n=\n  \
             if n < 10 then Small else Large n\n"
        )
    };
    let found = of(&f("9 < size"), &f("8 < size"));
    let lost = (Changed, Some(Reason::Guarantee), Some(all(Proved, Refuted)));
    assert_eq!(said(&found), lost);
    let Shows::Contract(result) = &found.witness.expect("a witness").shows else {
        panic!("a result that the contract allows");
    };
    assert_eq!(result.to_string(), "Large 9");
    let found = of(&f("8 < size"), &f("not (size <= 9)"));
    assert_eq!(said(&found), (Preserved, None, Some(all(Proved, Proved))));
}

#[test]
fn clauses_are_compared_although_the_bodies_are_not() {
    let f = |clause: &str| {
        format!(
            "import Host exposing (Console)\n\nf : Int ->{{Console}} Int\nlet f n\nwhere\n  \
             require ({clause})\n=\n  let () = Console.stdout_line \"f\"\n  n\n"
        )
    };
    let found = of(&f("0 <= n"), &f("0 < n"));
    let each = Some([Refused, Refuted, Proved, Refused]);
    assert_eq!(said(&found), (Changed, Some(Reason::Domain), each));
    assert_eq!(input(&found), [("n", 0)]);
}

const TOTAL: &str = "total : Int -> Int -> Int\nlet total a b = a + b + b\n\n";
const PART: &str = "part : Int -> Int\nlet part n\nwhere\n  require (0 <= n)\n  \
     ensure (fun r -> r == n)\n=\n  n\n\n";

#[test]
fn arithmetic_of_a_helper_is_found_on_a_path_that_no_body_takes() {
    let f = |clauses: &[&str]| format!("{TOTAL}{}", contracted("f", clauses, "4"));
    let hidden = "ensure (fun r -> r < 5 || total r 1 <= 10)";
    let (alone, after) = (f(&[hidden]), f(&["ensure (fun r -> r < 5)", hidden]));
    for (old, new, side) in [
        (&after, &alone, Side::Candidate),
        (&alone, &f(&["ensure (fun r -> 0 <= r)"]), Side::Baseline),
    ] {
        let found = of(old, new);
        let open = (
            Incomplete,
            Some(Reason::OutsideFragment),
            Some(all(Proved, Refused)),
        );
        assert_eq!(said(&found), open);
        let refusal = found.refusal.expect("a place");
        assert_eq!(refusal.side, side);
        assert!(refusal.why.contains("arithmetic inside"), "{refusal:?}");
    }
    // the clause before it leaves that path out
    let found = of(&alone.replace(hidden, "ensure (fun r -> r < 6)"), &after);
    assert_eq!(said(&found), (Preserved, None, Some(all(Proved, Proved))));
}

#[test]
fn a_call_outside_a_contract_is_found_at_a_result_that_no_body_returns() {
    let f = |clauses: &[&str]| format!("{PART}{}", contracted("f", clauses, "4"));
    let call = "ensure (fun r -> part r == r)";
    let (alone, after) = (f(&[call]), f(&["ensure (fun r -> 0 <= r)", call]));
    let found = of(&after, &alone);
    let open = (
        Incomplete,
        Some(Reason::Unproved),
        Some(all(Proved, Unproved)),
    );
    assert_eq!(said(&found), open);
    // the clause before it leaves such a result out
    let found = of(&alone, &after);
    assert_eq!(said(&found), (Preserved, None, Some(all(Proved, Proved))));
}

#[test]
fn a_promise_that_the_program_breaks_beyond_a_contract_is_not_lost_silently() {
    // over the integers `r <= succ r` is true of every `r`; in the program the
    // sum wraps at the greatest one, where the contract of `succ` ends
    let succ = contracted(
        "succ",
        &["require (n <= 100)", "ensure (fun r -> r == n + 1)"],
        "n + 1",
    );
    let f = |promise: &str| {
        let promise = format!("ensure (fun r -> {promise})");
        format!("{succ}{}", contracted("f", &[&promise], "4"))
    };
    let found = of(&f("r <= succ r"), &f("r < r + 1"));
    let open = (
        Incomplete,
        Some(Reason::Unproved),
        Some(all(Proved, Unproved)),
    );
    assert_eq!(said(&found), open);
    // a result that the new promise keeps within that contract is another case
    let found = of(&f("r <= succ r"), &f("r < 7"));
    assert_eq!(said(&found), (Preserved, None, Some(all(Proved, Proved))));
}

#[test]
fn a_data_type_within_a_clause_belongs_to_its_revision() {
    // one name, other constructors, in clauses that say `limit <= n` and
    // `limit <= r`; `state` is known by its contract alone, which leaves its
    // constructor open
    let f = |types: &str, limit: &str, state: &str, below: &str| {
        let high = |of: &str| format!("match state {of} with | {below} -> false | _ -> true");
        let clauses = [
            format!("require ({})", high("n")),
            format!("ensure (fun r -> {})", high("r")),
        ];
        format!(
            "type State =\n{types}\n\nstate : Int -> State\nlet state n\nwhere\n  \
             ensure (fun s -> match s with | {below} -> n < {limit} | _ -> {limit} <= n)\n=\n  \
             if n < {limit} then {state}\n\n{}",
            contracted("f", &clauses.each_ref().map(|c| &**c), "n")
        )
    };
    let old = f("  | Low\n  | High", "3", "Low else High", "Low");
    let new = |limit: &str| {
        let types = "  | High Int\n  | Hot\n  | Low Bool";
        f(types, limit, "Low (n < 0) else High n", "Low _")
    };
    assert_eq!(
        said(&of(&old, &new("3"))),
        (Preserved, None, Some(all(Proved, Proved)))
    );
    let found = of(&old, &new("4"));
    assert_eq!(
        said(&found),
        (Changed, Some(Reason::Domain), Some(all(Refuted, Proved)))
    );
    assert_eq!(input(&found), [("n", 3)]);
    let found = of(&old, &new("2"));
    assert_eq!(
        said(&found),
        (Changed, Some(Reason::Guarantee), Some(all(Proved, Refuted)))
    );
    let (arguments, result) = result(&found);
    assert!(result == 2 && 2 < arguments[0].1, "{found:?}");
}

/// Whether both revisions have one contract of `f`, and all it reaches.
fn same_contract(old: Files, new: Files) -> bool {
    let (from, to) = (defined(old), defined(new));
    let selected = [paths(old), paths(new)];
    let revision = |definitions, selected| Revision {
        definitions: Some(definitions),
        selected,
    };
    let (baseline, candidate) = (revision(&from, &selected[0]), revision(&to, &selected[1]));
    let found = functions(baseline, candidate, true);
    (found.iter().find(|f| f.name == "f").expect("selected")).same_contract
}

fn same_in_main(old: &str, new: &str) -> bool {
    let [old, new] = [old, new].map(|rest| main_with("f", rest));
    same_contract(&[(MAIN, &old)], &[(MAIN, &new)])
}

#[test]
fn a_contract_that_did_not_change_needs_no_proof() {
    // `part` is called outside its contract for a result that is negative
    let clauses = ["require (0 <= n)", "ensure (fun r -> part r == r)"];
    let f = |part: &str, body: &str| format!("{part}{}", contracted("f", &clauses, body));
    let old = f(PART, "n");
    let edited = f(PART, "if n == 3 then 3 else n");
    assert!(same_in_main(&old, &edited));
    assert_eq!(
        said(&of(&old, &edited)),
        (Preserved, None, Some(all(Proved, Proved)))
    );
    // the names of the parameters and of the result do not count
    let renamed = edited
        .replace(
            "let f n\nwhere\n  require (0 <= n)",
            "let f m\nwhere\n  require (0 <= m)",
        )
        .replace("fun r -> part r == r", "fun out -> part out == out")
        .replace("if n == 3 then 3 else n", "if m == 3 then 3 else m");
    assert!(renamed.contains("part out") && !renamed.contains("else n"));
    assert!(same_in_main(&old, &renamed));
    let found = of(&old, &renamed);
    assert_eq!(said(&found), (Preserved, None, Some(all(Proved, Proved))));

    // the same text about another `part` is another contract
    let part = PART.replace("=\n  n\n", "=\n  if n == 7 then 7 else n\n");
    let other = f(&part, "if n == 3 then 3 else n");
    assert!(!same_in_main(&old, &other));
    let open = (
        Incomplete,
        Some(Reason::Unproved),
        Some(all(Proved, Unproved)),
    );
    assert_eq!(said(&of(&old, &other)), open);
}

#[test]
fn a_contract_that_names_its_own_function_changes_with_it() {
    // no proof reads such a clause
    let f = |body: &str| contracted("f", &["ensure (fun r -> f 0 == 0)"], body);
    assert!(!same_in_main(&f("n"), &f("if n == 0 then 1 else n")));
    let other = contracted("f", &["ensure (fun r -> 0 == 0)"], "n");
    let edited = contracted("f", &["ensure (fun r -> 0 == 0)"], "n + 0");
    assert!(same_in_main(&other, &edited));
}

#[test]
fn a_clause_that_cannot_be_assumed_leaves_the_body_open() {
    let f = |body: &str| {
        let clauses = ["require (total n 1 <= 10)"];
        format!("{TOTAL}{}", contracted("f", &clauses, body))
    };
    // the contract is the same, and still no basis for a proof of the body
    let found = of(&f("n"), &f("if 10 <= n then 0 else n"));
    let each = Some([Refused, Proved, Proved, Refused]);
    let open = (Incomplete, Some(Reason::OutsideFragment), each);
    assert_eq!(said(&found), open);
}
