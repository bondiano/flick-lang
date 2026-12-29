//! What makes a pair of functions unchanged, affected or of another type.

use std::ptr;

use Standing::Signature;

use super::super::definitions::{contracted, main_with};
use super::{
    Affected, LOW, MAIN, Revision, Standing, TargetOverride, Unchanged, compared, defined,
    defined_for, function, functions, listed, named, paths, standing,
};

#[test]
fn a_pair_has_one_type_up_to_the_names_of_its_parameters() {
    let next = "f : Int -> Int\nlet f n = n + 1";
    let first = "f : a -> a -> a\nlet f one _ = one";
    let silent = "f : Int -> Unit\nlet f _ = ()";
    let changes = [
        (next, "f : Int -> Bool\nlet f n = n == 1", Signature),
        (next, "f : Int -> Int -> Int\nlet f n m = n + m", Signature),
        (next, "f : Float -> Int\nlet f _ = 1", Signature),
        (
            silent,
            "f : Int ->{Console} Unit\nlet f _ = Console.stdout_line \"\"",
            Signature,
        ),
        (first, "f : b -> b -> b\nlet f one _ = one", Unchanged),
        (first, "f : b -> b -> b\nlet f _ two = two", Affected),
        (first, "f : a -> b -> a\nlet f one _ = one", Signature),
    ];
    let main = |rest: &str| main_with("f", &format!("import Host exposing (Console)\n\n{rest}\n"));
    for (old, new, expected) in changes {
        let found = standing(&[(MAIN, &main(old))], &[(MAIN, &main(new))]);
        assert_eq!(found, expected, "{old}\n{new}");
    }
}

#[test]
fn a_data_type_is_the_same_with_its_constructors_and_their_fields() {
    let main = |level: &str| {
        main_with(
            "f",
            &format!("type Level {level}\n\nf : Int -> Level Int\nlet f _ = Low\n"),
        )
    };
    let old = main("a = Low | High a");
    for (level, expected) in [
        ("b = Low | High b", Unchanged),
        ("a = Low | High a | Top", Signature),
        ("a = Low | High a a", Signature),
        ("a = Low | High Int", Signature),
        ("a = Low | Top a", Signature),
        // the order is no part of the type, and a derived instance reads it
        ("a = High a | Low", Affected),
    ] {
        let found = standing(&[(MAIN, &old)], &[(MAIN, &main(level))]);
        assert_eq!(found, expected, "{level}");
    }
}

#[test]
fn a_change_to_anything_a_function_reaches_affects_it() {
    let main = |rest: &str| {
        let imports = "import App.Low exposing (helper, Level(..), Size, size)\n\n";
        main_with("f", &format!("{imports}{rest}"))
    };
    let low = |helper: &str, deeper: &str, levels: &str, size: &str| {
        format!(
            "module App.Low exposing (helper, Level(..), Size, size)\n\n\
             type Level = {levels}\n  deriving Eq, Ord\n\n\
             class Size a =\n  size : a -> Int\n\n\
             instance Size Level =\n  let size _ = {size}\n\n\
             {}{}",
            function("helper", helper),
            function("deeper", deeper)
        )
    };
    let base = low("deeper n + 1", "n + n + 2", "Bottom | Top", "1");
    let calls = main(&function("f", "helper n + 1"));
    let orders = main("f : Level -> Bool\nlet f one = one < Top\n");
    let sizes = main("f : Level -> Int\nlet f one = size one + 1\n");
    let of = |main: &str, low: &str| {
        let found = compared(&[(MAIN, main), (LOW, &base)], &[(MAIN, main), (LOW, low)]);
        let own = found.into_iter().find(|(name, _)| name == "App.Main.f");
        own.expect("exposed").1
    };

    assert_eq!(of(&calls, &base), Unchanged);
    assert_eq!(
        of(
            &calls,
            &low("deeper n + 2", "n + n + 2", "Bottom | Top", "1")
        ),
        Affected
    );
    assert_eq!(
        of(
            &calls,
            &low("deeper n + 1", "n + n + 3", "Bottom | Top", "1")
        ),
        Affected
    );
    let renamed = base.replace("deeper", "further");
    assert_eq!(of(&calls, &renamed), Affected);

    // what it does not reach may change
    let other = low("deeper n + 1", "n + n + 2", "Top | Bottom", "2");
    assert_eq!(of(&calls, &other), Unchanged);
    // the order of the constructors is that of the derived instance
    assert_eq!(of(&orders, &other), Affected);
    assert_eq!(of(&sizes, &other), Affected);
    let stepped = low("deeper n + 2", "n + n + 2", "Bottom | Top", "1");
    assert_eq!(of(&sizes, &stepped), Unchanged);
}

#[test]
fn a_change_to_a_contract_affects_its_function_and_what_calls_it() {
    let [allowed, bound] = ["require (0 <= n)", "ensure (fun r -> 0 <= r)"];
    let exact = "ensure (fun r -> r == n)";
    let of = |clauses: &[&str]| {
        let kept = contracted("kept", clauses, "n");
        let caller = "caller : Int -> Int\nlet caller _ = kept 1 + 1\n";
        main_with("kept, caller", &format!("{kept}{caller}"))
    };
    let base = of(&[allowed, bound, exact]);
    for (clauses, expected) in [
        (&[allowed, bound, exact][..], Unchanged),
        (&[allowed, exact], Affected),
        (&[bound], Affected),
        (&["require (1 <= n)", bound, exact], Affected),
    ] {
        assert_eq!(
            compared(&[(MAIN, &base)], &[(MAIN, &of(clauses))]),
            listed(&[("App.Main.caller", expected), ("App.Main.kept", expected)]),
            "{clauses:?}"
        );
    }
}

#[test]
fn layout_and_the_names_of_locals_change_nothing() {
    let old = main_with(
        "kept",
        "\
kept : Int -> Int
let kept n
where
  require (0 <= n)
  ensure (fun r -> r == n + 1)
=
  let next = n + 1
  match next == 0 with
  | true -> 0
  | false -> next
",
    );
    let new = main_with(
        "kept",
        "\
unrelated : Int
let unrelated = 1

// says more than before
kept : Int -> Int
let kept count
where
  require (0 <= count)
  ensure (fun result -> result == count + 1)
=
  let after = count + 1
  match after == 0 with
  | true -> 0
  | false -> after
",
    );
    assert_eq!(standing(&[(MAIN, &old)], &[(MAIN, &new)]), Unchanged);
    let swapped = main_with("f", "f : Int -> Int -> Int\nlet f a b = a - b\n");
    let back = main_with("f", "f : Int -> Int -> Int\nlet f b a = a - b\n");
    assert_eq!(standing(&[(MAIN, &swapped)], &[(MAIN, &back)]), Affected);
}

#[test]
fn the_standard_library_of_each_revision_is_compared() {
    let main = main_with(
        "f",
        "import Int\n\nf : Int -> Int\nlet f n = Int.max n 1 + 1\n",
    );
    let files = [(MAIN, &*main)];
    let other = TargetOverride {
        rt: Some(false),
        ..TargetOverride::default()
    };
    let (old, new) = (defined(&files), defined_for(&files, &[], Some(&other)));
    assert!(!ptr::eq(old.builtins, new.builtins));
    let selected = paths(&files);
    let revision = |definitions| Revision {
        definitions: Some(definitions),
        selected: &selected,
    };
    let found = named(functions(revision(&old), revision(&new), true));
    assert_eq!(found, listed(&[("App.Main.f", Unchanged)]));
}
