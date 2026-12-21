//! Completion inside an incomplete section: the fields after `_.`, `_1.` or
//! `_2.` come from that parameter's type, as the expected callback gives it.

use super::CompletionKind;
use super::tests::fixture_of;

const HEAD: &str = "module App.Main exposing (..)

import List

type alias Address = { city : String; zip : String }

type alias Profile = { bio : String }

type alias User = { name : String; address : Address; profile : Option Profile; home : Option Address }

type alias Order = { customer : User; total : Int }

type alias Payment = { amount : Int; payer : String }

pairs : (Order -> Payment -> Bool) -> List Bool
let pairs f = []

";

/// The field labels offered at the end of `line`, written after `HEAD`.
fn fields(line: &str) -> Vec<String> {
    let text = format!("{HEAD}{line}");
    let f = fixture_of(&[("src/App/Main.fl", &text)]);
    let file = f.file("App.Main");
    let at = u32::try_from(
        text.rfind('.')
            .filter(|_| !line.contains("(_.n)"))
            .unwrap_or_else(|| text.find("(_.n)").expect("n") + 2),
    )
    .expect("small");
    (f.ide().complete(file, at, true).into_iter())
        .filter(|c| c.kind == CompletionKind::Field)
        .map(|c| c.label)
        .collect()
}

/// The labels, kinds and details offered at the end of `line`, written
/// after `HEAD`, other names aside.
fn names(line: &str) -> Vec<(String, CompletionKind, Option<String>)> {
    let text = format!("{HEAD}{line}");
    let f = fixture_of(&[("src/App/Main.fl", &text)]);
    let file = f.file("App.Main");
    let at = u32::try_from(text.len()).expect("small");
    (f.ide().complete(file, at, false).into_iter())
        .filter(|c| c.kind == CompletionKind::Field || c.label.starts_with('_'))
        .map(|c| (c.label, c.kind, c.detail))
        .collect()
}

#[test]
fn the_fields_after_a_placeholder_are_its_parameters() {
    let user = ["address", "home", "name", "profile"];
    for (line, want) in [
        (
            "names : List User -> List String\nlet names users = users |> List.map (_.",
            &user[..],
        ),
        (
            "names : List User -> List String\nlet names users = List.map (_.) users\nlet y = 1",
            &user[..],
        ),
        (
            "cities : List User -> List String\nlet cities users = users |> List.map (_1.address.",
            &["city", "zip"][..],
        ),
        (
            "cities : List (Option User) -> List (Option String)\nlet cities users = users |> List.map (_.?home.?",
            &["city", "zip"][..],
        ),
        (
            "bios : List User -> List (Option String)\nlet bios users = users |> List.map (_1.profile.?",
            &["bio"][..],
        ),
    ] {
        assert_eq!(fields(line), want, "{line}");
    }
}

#[test]
fn the_fields_after_the_second_placeholder_are_the_second_parameters() {
    let second = fields("matched : List Bool\nlet matched = pairs (_1.customer.name == _2.");
    assert_eq!(second, ["amount", "payer"]);
    // the first parameter's fields are not the second's
    assert!(
        !second.iter().any(|l| l == "customer" || l == "total"),
        "{second:?}"
    );
}

#[test]
fn an_update_of_a_placeholder_offers_the_fields_not_yet_set() {
    let set = names(
        "moved : List User -> List User\nlet moved users = users |> List.map ({ ..._1; name = _1.name; ",
    );
    let labels: Vec<&str> = set.iter().map(|(l, ..)| l.as_str()).collect();
    assert_eq!(labels, ["address", "home", "profile"]);
    assert!(
        set.iter()
            .all(|(_, kind, _)| *kind == CompletionKind::Field)
    );
}

#[test]
fn a_placeholder_name_reuses_an_index_or_takes_the_next_one() {
    let offered = names("matched : List Bool\nlet matched = pairs (_1.total == _");
    assert_eq!(
        offered,
        [
            (
                "_1".to_owned(),
                CompletionKind::Local,
                Some("Order".to_owned())
            ),
            (
                "_2".to_owned(),
                CompletionKind::Local,
                Some("Payment".to_owned())
            ),
        ]
    );
    // an editor asks at the start of the word too
    let text = format!("{HEAD}matched : List Bool\nlet matched = pairs (_1.total == _)\n");
    let f = fixture_of(&[("src/App/Main.fl", &text)]);
    let at = u32::try_from(text.rfind("_)").expect("the word")).expect("small");
    let labels: Vec<String> = (f.ide().complete(f.file("App.Main"), at, false).into_iter())
        .filter(|c| c.label.starts_with('_'))
        .map(|c| c.label)
        .collect();
    assert_eq!(labels, ["_1", "_2"]);
    // a section without one yet starts at `_1`, with no gap
    let first = names("matched : List Bool\nlet matched = pairs (_");
    assert_eq!(
        first.iter().map(|(l, ..)| l.as_str()).collect::<Vec<_>>(),
        ["_1"]
    );
}

#[test]
fn an_unfinished_section_leaves_the_next_declaration_analysed() {
    for unfinished in ["(_1 +", "(_.price *", "({ ..._1; "] {
        let text = format!(
            "{HEAD}broken : List Int -> List Int\nlet broken xs = List.map {unfinished}\n\nlater : Payment -> Int\nlet later p = p.amount\n"
        );
        let f = fixture_of(&[("src/App/Main.fl", &text)]);
        let file = f.file("App.Main");
        let at = u32::try_from(text.rfind("p.amount").expect("a use") + 1).expect("small");
        let offered: Vec<String> = (f.ide().complete(file, at, true).into_iter())
            .map(|c| c.label)
            .collect();
        assert_eq!(offered, ["amount", "payer"], "{unfinished}");
    }
}

#[test]
fn complete_and_actions_do_not_panic_on_out_of_bounds_or_mid_utf8_offsets() {
    let text = format!("{HEAD}label : String\nlet label = \"привет 🦌\"\n");
    let f = fixture_of(&[("src/App/Main.fl", &text)]);
    let file = f.file("App.Main");
    let emoji = u32::try_from(text.find('🦌').expect("emoji")).expect("small");
    let past_eof = u32::try_from(text.len() + 64).expect("small");
    for offset in [emoji + 1, emoji + 2, emoji + 3, past_eof, u32::MAX] {
        let _ = f.ide().complete(file, offset, false);
        let _ = f.ide().complete(file, offset, true);
        let _ = f.ide().actions(file, offset, offset);
    }
}
