//! What makes a pair of functions unchanged, affected or of another type.

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::ptr;
use std::sync::LazyLock;

use flick_ir::{Item, ItemKind};

use Standing::Signature;

use super::super::definitions::{contracted, main_with};
use super::{
    Affected, LOW, MAIN, Revision, Standing, TargetOverride, Unchanged, compared, defined,
    defined_for, function, functions, listed, named, paths, standing,
};
use crate::ir::NativeAlternative;
use crate::logic::{TUPLES, Ty};
use crate::project::Definitions;
use crate::project::builtins::BuiltinModules;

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
fn the_order_of_the_declarations_is_no_part_of_a_type() {
    let main = |first: &str, second: &str| {
        let f = "f : Size Bool -> Int\nlet f _ = 0\n";
        main_with(
            "Size(..), Unit(..), f",
            &format!("{first}\n\n{second}\n\n{f}"),
        )
    };
    let unit = "type Unit = Piece | Box Bool";
    // a type that is declared further down, as a field, as what a function
    // field gives, and beside a function that has captures of its own
    for size in [
        "type Size a = Small | Of Int Unit",
        "type Size a = Size a (Int -> Unit)",
        "type Size a = Small Unit | Of Unit (Int -> a)",
    ] {
        let (before, after) = (main(size, unit), main(unit, size));
        for (old, new) in [(&before, &after), (&after, &before)] {
            assert_eq!(standing(&[(MAIN, old)], &[(MAIN, new)]), Unchanged, "{new}");
        }
    }
}

#[test]
fn a_written_capture_is_part_of_a_type() {
    let main = |held: &str| {
        let f = "f : Held Int -> Int\nlet f _ = 0\n";
        main_with("Held(..), f", &format!("{held}\n\n{f}"))
    };
    for (one, other) in [
        (
            "type Held a = Held (Int -> a)",
            "type Held a = Held ((Int -> a)^{})",
        ),
        ("type Held a = Held a", "type Held a = Held (a^{})"),
        (
            "type Held a =\n  | Held (Int -> Int) : Held a",
            "type Held a =\n  | forall (captures : CaptureRow) a. Held ((Int -> Int)^captures) : Held a",
        ),
        (
            "type Held a =\n  | Held Int : Held a",
            "type Held a =\n  | forall a (captures : CaptureRow). Held Int : Held a",
        ),
    ] {
        let (one, other) = (main(one), main(other));
        for (old, new) in [(&one, &other), (&other, &one)] {
            assert_eq!(standing(&[(MAIN, old)], &[(MAIN, new)]), Signature, "{new}");
        }
        assert_eq!(standing(&[(MAIN, &other)], &[(MAIN, &other)]), Unchanged);
    }
}

type Constructors = Vec<(String, Vec<Ty>)>;

/// The data types that the signature of `f` reaches, as the logic has them,
/// each with its constructors in the order of their names.
fn logic_types(of: &Definitions) -> BTreeMap<(String, String), Constructors> {
    let info = &of.function("App.Main", "f").expect("a function").info;
    let mut pending: Vec<Ty> = info.params.iter().chain([&info.result]).cloned().collect();
    let mut out = BTreeMap::new();
    while let Some(ty) = pending.pop() {
        let Ty::Data { module, name, args } = ty else {
            continue;
        };
        pending.extend(args);
        if module == TUPLES {
            continue;
        }
        let key = (module, name);
        let decl = info.data.get(&key).unwrap_or_else(|| panic!("{key:?}"));
        let mut constructors = decl.constructors.clone();
        constructors.sort_by(|one, other| one.0.cmp(&other.0));
        if let Entry::Vacant(new) = out.entry(key) {
            let fields = constructors.iter().flat_map(|(_, fields)| fields);
            pending.extend(fields.cloned());
            new.insert(constructors);
        }
    }
    out
}

#[test]
fn a_pair_of_one_type_has_the_same_data_types_in_the_logic() {
    let low = "module App.Low exposing (Size(..), Unit(..))\n\n";
    let main = "module App.Main exposing (Level(..), f)\n\nimport App.Low exposing (Size(..))\n\n";
    let old = [
        (
            LOW,
            &*format!("{low}type Unit = Piece | Box Bool\n\ntype Size = Small | Of Int Unit\n"),
        ),
        (
            MAIN,
            &*format!(
                "{main}type Level a = Low | High a Size\n\n\
                 f : Level Int -> Option Size -> (Level Bool, Int)\nlet f _ _ = (Low, 0)\n"
            ),
        ),
    ];
    // another order, a private type, an alias and another body
    let new = [
        (
            LOW,
            &*format!("{low}type Size = Of Int Unit | Small\n\ntype Unit = Box Bool | Piece\n"),
        ),
        (
            MAIN,
            &*format!(
                "{main}type Mine = Mine\n\ntype alias Asked = Option Size\n\n\
                 type Level a = High a Size | Low\n\n\
                 g : Mine -> Int\nlet g Mine = 1\n\n\
                 f : Level Int -> Asked -> (Level Bool, Int)\nlet f _ _ = (Low, g Mine)\n"
            ),
        ),
    ];
    assert_eq!(compared(&old, &new), listed(&[("App.Main.f", Affected)]));
    let [from, to] = [&old, &new].map(|files| logic_types(&defined(files)));
    let names: Vec<&str> = from.keys().map(|(_, name)| &**name).collect();
    assert_eq!(names, ["Size", "Unit", "Level", "Option"]);
    assert_eq!(from, to);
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

/// Where `source` stands when the new revision has a library of its own, a copy
/// that `edit` changed.
fn in_another_library(source: &str, edit: impl FnOnce(&mut BuiltinModules)) -> Standing {
    let files = [(MAIN, source)];
    let (old, mut new) = (defined(&files), defined(&files));
    let library = old.builtins;
    let mut copy = BuiltinModules {
        modules: library.modules.clone(),
        sources: Vec::new(),
        alternatives: library.alternatives.clone(),
        declarations: LazyLock::new(Box::new(|| library.declarations.clone())),
    };
    edit(&mut copy);
    new.builtins = Box::leak(Box::new(copy));
    let selected = paths(&files);
    let [old, new] = [&old, &new].map(|definitions| Revision {
        definitions: Some(definitions),
        selected: &selected,
    });
    functions(old, new, true)[0].standing
}

#[test]
fn a_built_in_function_is_compared_as_every_target_has_it() {
    let main = main_with(
        "f",
        "import Int\n\nf : Int -> Int\nlet f n = Int.abs n + 1\n",
    );
    let files = [(MAIN, &*main)];
    assert_eq!(standing(&files, &files), Unchanged);
    let edited = |edit: fn(&mut NativeAlternative)| {
        in_another_library(&main, |library| {
            let every = library.alternatives.iter_mut().zip(&library.modules);
            let int = every.filter(|(_, module)| module.name == "Int");
            let abs = int.flat_map(|(own, _)| own).find(|n| n.replaces("abs"));
            edit(abs.expect("a clause for some targets"));
        })
    };
    assert_eq!(edited(|_| {}), Unchanged);
    assert_eq!(
        edited(|abs| abs.fallback = abs.clauses[0].clone()),
        Affected
    );
    assert_eq!(edited(|abs| abs.conditions[0] = "js".to_owned()), Affected);
}

#[test]
fn what_only_the_body_of_a_built_in_function_calls_is_reached() {
    // the host has a function of its own for it, on the default target
    let main = main_with(
        "f",
        "import String\n\nf : String -> String\nlet f s = String.to_upper s\n",
    );
    let changed = in_another_library(&main, |library| {
        let mut modules = library.modules.iter_mut();
        let case = modules.find(|module| module.name == "String.Case");
        let items = &mut case.expect("a built-in module").items;
        let body = |items: &[Item], own: &str| {
            let mut found = items.iter().filter_map(|item| match &item.kind {
                ItemKind::Value { name, body, .. } if name == own => Some(body.clone()),
                _ => None,
            });
            found.next().expect("a function")
        };
        let lower = body(items, "lower");
        for item in items {
            match &mut item.kind {
                ItemKind::Value { name, body, .. } if name == "upper" => *body = lower.clone(),
                _ => {}
            }
        }
    });
    assert_eq!(changed, Affected);
}

#[test]
fn a_clause_for_another_target_than_that_of_the_project_is_not_compared() {
    let twice = |clause: &str| {
        let value = format!("twice : Int -> Int\nlet twice n = n * 2\n  {clause}\n");
        main_with("twice", &value)
    };
    let standing =
        |old: &str, new: &str| standing(&[(MAIN, &*twice(old))], &[(MAIN, &*twice(new))]);
    let [first, second] = ["first", "second"].map(|name| format!("@native \"kit\" \"{name}\""));
    let js = |clause: &str| format!("{clause} when js");
    assert_eq!(standing(&js(&first), &js(&second)), Affected);
    let vm = |clause: &str| format!("{clause} when vm");
    assert_eq!(standing(&vm(&first), &vm(&second)), Unchanged);
}
