//! What a comparison says of a function, and of all of them.

use Outcome::{Added, Changed, Incomplete, Preserved, Unchanged};
use Status::{EmptyDomain, NotChecked, Proved, Refused, Refuted, Unproved};

use super::super::definitions::{contracted, main_with};
use super::{Files, MAIN, defined, function, paths};
use crate::logic::contract::{INT_MAX, Value};
use crate::project::comparison::{
    Compared, Gives, Obligations, Outcome, Reason, Revision, Shows, Side, Status, Witness, compare,
    overall,
};

/// What is said of each selected function of two main modules, which offer
/// `f`, each given as its rest.
pub(super) fn of(old: &str, new: &str) -> Compared {
    let [old, new] = [old, new].map(|rest| main_with("f", rest));
    let mut found = all(&[(MAIN, &old)], &[(MAIN, &new)], true);
    let at = found.iter().position(|f| f.name == "f").expect("selected");
    found.swap_remove(at)
}

fn all(old: Files, new: Files, isolated: bool) -> Vec<Compared> {
    let (from, to) = (defined(old), defined(new));
    let baseline = Revision {
        definitions: Some(&from),
        selected: &paths(old),
    };
    let candidate = Revision {
        definitions: Some(&to),
        selected: &paths(new),
    };
    compare(baseline, candidate, isolated)
}

/// The outcome, its reason and the four obligations, own first.
pub(super) fn said(found: &Compared) -> (Outcome, Option<Reason>, Option<[Status; 4]>) {
    let obligations = found
        .obligations
        .map(|o: Obligations| o.all().map(|(_, s)| s));
    (found.outcome, found.reason, obligations)
}

fn at(arguments: &[(&str, i128)], baseline: Gives, candidate: Gives) -> Witness {
    let named = |(name, n): &(&str, i128)| ((*name).to_owned(), Value::Int(*n));
    Witness {
        arguments: arguments.iter().map(named).collect(),
        shows: Shows::Behavior {
            baseline,
            candidate,
        },
    }
}

fn gives(n: i128) -> Gives {
    Gives::Value(Value::Int(n))
}

#[test]
fn a_pair_without_clauses_is_compared_on_every_input() {
    let old = function("f", "if n == 3 then 3 else n");
    let same = of(&old, &function("f", "n"));
    assert_eq!(said(&same), (Preserved, None, Some([Proved; 4])));
    assert_eq!((same.witness, same.refusal), (None, None));

    let other = of(&old, &function("f", "if n == 41 then 0 else n"));
    let refuted = Some([Proved, Proved, Proved, Refuted]);
    assert_eq!(said(&other), (Changed, Some(Reason::Body), refuted));
    assert_eq!(other.witness, Some(at(&[("n", 41)], gives(41), gives(0))));

    // the names of the working tree, and a place for one without a name
    let two = |head: &str| format!("f : Int -> Int -> Int\nlet f {head}\n");
    let unnamed = of(
        &two("a b = b"),
        &two("_ kept = if kept == 7 then 8 else kept"),
    );
    let witness = unnamed.witness.expect("they differ at 7");
    let names: Vec<_> = witness.arguments.iter().map(|(name, _)| &**name).collect();
    assert_eq!(names, ["argument 1", "kept"]);
    assert_eq!(witness.arguments[1].1, Value::Int(7));
}

#[test]
fn helpers_that_swap_their_bodies_change_what_calls_them() {
    let main = |a: &str, b: &str, calls: &str| {
        let helpers = [function("a", a), function("b", b)].concat();
        format!("{helpers}{}", function("f", &format!("{calls} n")))
    };
    let (kept, cut) = ("n", "if n < 7 then n else 7");
    let old = main(kept, cut, "a");
    // `f` is the same text, and so are the names it reaches
    let swapped = of(&old, &main(cut, kept, "a"));
    let refuted = Some([Proved, Proved, Proved, Refuted]);
    assert_eq!(said(&swapped), (Changed, Some(Reason::Body), refuted));
    let Some(Witness { arguments, shows }) = &swapped.witness else {
        panic!("{swapped:?}");
    };
    let [(name, Value::Int(n))] = &arguments[..] else {
        panic!("{swapped:?}");
    };
    assert!(name == "n" && 7 < *n, "{swapped:?}");
    let (baseline, candidate) = (gives(*n), gives(7));
    let shown = Shows::Behavior {
        baseline,
        candidate,
    };
    assert_eq!(*shows, shown);

    // where `f` follows the body to its new name, the value is the same
    let followed = of(&old, &main(cut, kept, "b"));
    assert_eq!(said(&followed), (Preserved, None, Some([Proved; 4])));
}

#[test]
fn a_refuted_contract_stops_the_other_obligations() {
    let stopped = |own| Some([own, NotChecked, NotChecked, NotChecked]);
    let f = |clauses: &[&str], body: &str| contracted("f", clauses, body);
    let promise = "ensure (fun r -> r == n)";
    let old = f(&["require (0 <= n)", promise], "n");
    let new = f(&["require (0 <= n)", promise], "n + 1 - 1");
    let broken = of(&old, &new);
    assert_eq!(
        said(&broken),
        (Changed, Some(Reason::Own), stopped(Refuted))
    );
    let input = [("n", INT_MAX)];
    assert_eq!(
        broken.witness,
        Some(at(&input, Gives::Unknown, Gives::Nothing))
    );
    // it has nothing to preserve
    let from_broken = of(&new, &old);
    assert_eq!(
        said(&from_broken),
        (Incomplete, Some(Reason::Own), stopped(Refuted))
    );
    assert_eq!(
        from_broken.witness,
        Some(at(&input, Gives::Nothing, Gives::Unknown))
    );
    // the baseline did not allow the one input that fails
    let wider = f(&["require (n == -1)", promise], "0");
    let own_error = of(&old, &wider);
    assert_eq!(
        said(&own_error),
        (Incomplete, Some(Reason::Own), stopped(Refuted))
    );
    assert_eq!(
        own_error.witness,
        Some(at(&[("n", -1)], Gives::Unknown, gives(0)))
    );

    let never = f(&["require (n < 0 && 0 < n)", promise], "n");
    assert_eq!(
        said(&of(&never, &old)),
        (Incomplete, Some(Reason::EmptyDomain), stopped(EmptyDomain))
    );
}

#[test]
fn a_pair_with_a_contract_is_compared_where_the_baseline_allows_it() {
    let f = |body: &str| contracted("f", &["require (0 <= n)", "ensure (fun r -> r <= n)"], body);
    let old = f("if n == 3 then 3 else n");
    let outside = f("if n == -4 then -5 else n");
    assert_eq!(
        said(&of(&old, &outside)),
        (Preserved, None, Some([Proved; 4]))
    );
    // it keeps its contract and gives another value
    let less = of(&old, &f("if n == 5 then 4 else n"));
    let refuted = Some([Proved, Proved, Proved, Refuted]);
    assert_eq!(said(&less), (Changed, Some(Reason::Body), refuted));
    assert_eq!(less.witness, Some(at(&[("n", 5)], gives(5), gives(4))));
}

#[test]
fn what_is_outside_the_fragment_is_named_with_its_revision() {
    let (inside, outside) = (function("f", "n"), function("f", "n * 2"));
    let refused = Some([Refused, Proved, Proved, Refused]);
    let fragment = Some(Reason::OutsideFragment);
    for (old, new, side) in [
        (&inside, &outside, Side::Candidate),
        (&outside, &inside, Side::Baseline),
        (&outside, &function("f", "n * 3"), Side::Candidate),
    ] {
        let found = of(old, new);
        assert_eq!(said(&found), (Incomplete, fragment, refused));
        let refusal = found.refusal.expect("a place");
        assert_eq!(refusal.side, side);
        assert!(refusal.why.contains("`*`"), "{refusal:?}");
        assert!(refusal.place.is_some(), "{refusal:?}");
    }
    // the sources of the project do not have the place of this one
    let own = "module App.Main exposing (min)\n\n\
        min : Int -> Int -> Int\nlet min a b = if a <= b then a else b\n";
    let passes = "module App.Main exposing (min)\n\nimport Int exposing (min)\n";
    let found = all(&[(MAIN, own)], &[(MAIN, passes)], true).remove(0);
    assert_eq!(said(&found), (Incomplete, fragment, refused));
    let refusal = found.refusal.expect("a reason");
    assert!(refusal.why.contains("built-in `Int`"), "{refusal:?}");
    assert_eq!(refusal.place, None);
}

#[test]
fn an_open_contract_does_not_hide_a_difference() {
    let part = contracted(
        "part",
        &["ensure (fun r -> 0 <= r)"],
        "if n < 9 then 0 else 1",
    );
    let f = |body: &str| {
        format!(
            "{part}{}",
            contracted("f", &["ensure (fun r -> r <= 1)"], body)
        )
    };
    // no contract says that `part n` is at most 1
    let same = of(&f("part n"), &f("if n < 0 then part n else part n"));
    assert_eq!(
        said(&same),
        (
            Incomplete,
            Some(Reason::Unproved),
            Some([Unproved, Proved, Proved, Proved])
        )
    );
    let other = of(&f("part n"), &f("if n == 4 then 1 else part n"));
    assert_eq!((other.outcome, other.reason), (Changed, Some(Reason::Body)));
}

#[test]
fn a_function_of_one_revision_is_added_or_changed() {
    let kept = function("kept", "n");
    let with = |rest: &str| [&*kept, rest].concat();
    let main = |exposed: &str, rest: &str| main_with(exposed, &with(rest));
    let of_f = |old: &str, new: &str, isolated| {
        let found = all(&[(MAIN, old)], &[(MAIN, new)], isolated);
        let f = found.iter().find(|f| f.name == "f").expect("selected");
        said(f)
    };
    let (none, f) = (
        main("kept", ""),
        main("kept, f", &function("f", "n + n + 1")),
    );
    assert_eq!(of_f(&none, &f, true), (Added, None, None));
    assert_eq!(
        of_f(&f, &none, true),
        (Changed, Some(Reason::Removed), None)
    );
    let hidden = main_with(
        "kept",
        &with(&function("f", "n + n + 1")).replace("= n\n", "= f n - 1\n"),
    );
    assert_eq!(
        of_f(&f, &hidden, true),
        (Changed, Some(Reason::NoLongerExposed), None)
    );
    let retyped = main("kept, f", "f : Int -> Bool\nlet f n = 1 < n && n < 5\n");
    assert_eq!(
        of_f(&f, &retyped, true),
        (Changed, Some(Reason::Signature), None)
    );

    // a contract of its own has to be kept, also when nothing asks for it
    let promising = |body: &str| {
        let promise = ["require (n < 9)", "ensure (fun r -> r == n + 1)"];
        main("kept", &contracted("f", &promise, body))
    };
    assert_eq!(of_f(&none, &promising("n + 1"), true), (Added, None, None));
    let own = Some([Refuted, NotChecked, NotChecked, NotChecked]);
    assert_eq!(
        of_f(&none, &promising("n"), true),
        (Incomplete, Some(Reason::Own), own)
    );
}

#[test]
fn a_broken_revision_leaves_every_function_open() {
    let main = main_with("f", &function("f", "n"));
    let files = [(MAIN, &*main)];
    let found = defined(&files);
    let selected = paths(&files);
    let whole = Revision {
        definitions: Some(&found),
        selected: &selected,
    };
    let broken = Revision {
        definitions: None,
        selected: &[],
    };
    for (old, new, reason) in [
        (broken, whole, Reason::BaselineBroken),
        (whole, broken, Reason::CandidateBroken),
    ] {
        let found = compare(old, new, true);
        let said: Vec<_> = found.iter().map(said).collect();
        assert_eq!(said, [(Incomplete, Some(reason), None)]);
        assert_eq!(overall(&found), Incomplete);
    }
}

#[test]
fn one_function_decides_what_all_of_them_come_to() {
    let of = |outcomes: &[Outcome]| {
        let one = |outcome: &Outcome| Compared {
            module: "App.Main".to_owned(),
            name: "f".to_owned(),
            outcome: *outcome,
            reason: None,
            obligations: None,
            witness: None,
            refusal: None,
            wider: None,
        };
        overall(&outcomes.iter().map(one).collect::<Vec<_>>())
    };
    assert_eq!(of(&[Unchanged, Unchanged]), Preserved);
    assert_eq!(of(&[Unchanged, Preserved, Added]), Preserved);
    assert_eq!(of(&[Preserved, Incomplete, Added]), Incomplete);
    assert_eq!(of(&[Incomplete, Changed, Preserved]), Changed);
    // no function is no comparison
    assert_eq!(of(&[]), Incomplete);
}
