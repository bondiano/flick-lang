use crate::diagnostics::apply_fixes;
use crate::ide::tests::{Fixture, fixture_of};

fn rewritten(f: &Fixture, module: &str, old: &str, new: &str) -> String {
    let file = f.file(module);
    let ide = f.ide();
    let mut edits = ide
        .module_rename_edits(&[(old, new)])
        .expect("unambiguous move");
    edits.retain(|e| e.span.file == file);
    apply_fixes(ide.text(file), vec![&edits])
}

#[test]
fn reexports_follow_a_move_but_independent_module_paths_do_not() {
    let facade = "module Gauge.Kit exposing (module Gauge)\nimport Gauge\n";
    let main = "module Main exposing (..)\nimport Gauge.Kit\nlet n = Gauge.read 1\n";
    let f = fixture_of(&[
        (
            "src/Gauge.fl",
            "module Gauge exposing (..)\nlet read x = x\n",
        ),
        ("src/Gauge/Kit.fl", facade),
        ("src/Main.fl", main),
    ]);
    assert_eq!(
        rewritten(&f, "Gauge.Kit", "Gauge", "Meter"),
        "module Gauge.Kit exposing (module Meter)\nimport Meter\n"
    );
    assert_eq!(
        rewritten(&f, "Main", "Gauge", "Meter"),
        main.replace("Gauge.read", "Meter.read")
    );
}

#[test]
fn moving_an_item_out_of_a_group_keeps_its_alias_and_siblings() {
    let main = "module Main exposing (..)\nimport App.{Other, Types as T exposing (Item)}\nlet x = T.one\n";
    let f = fixture_of(&[
        (
            "src/App/Types.fl",
            "module App.Types exposing (..)\ntype Item = Item\nlet one = Item\n",
        ),
        ("src/App/Other.fl", "module App.Other exposing (..)\n"),
        ("src/Main.fl", main),
    ]);
    assert_eq!(
        rewritten(&f, "Main", "App.Types", "Data.Items"),
        "module Main exposing (..)\nimport Data.Items as T exposing (Item)\nimport App.{Other}\nlet x = T.one\n"
    );
}

#[test]
fn unpack_binds_a_module_only_in_its_body_and_prevents_capture() {
    let source = "module Main exposing (..)\nimport Gauge\nlet run = unpack Gauge.value as Gauge in Gauge.read 1\nlet read = Gauge.read 2\n";
    let module = "module Gauge exposing (..)\nlet read x = x\nlet value = todo\n";
    let f = fixture_of(&[("src/Gauge.fl", module), ("src/Main.fl", source)]);
    assert_eq!(
        rewritten(&f, "Main", "Gauge", "Meter"),
        "module Main exposing (..)\nimport Meter\nlet run = unpack Meter.value as Gauge in Gauge.read 1\nlet read = Meter.read 2\n"
    );
    let capture = source.replace("as Gauge in", "as Meter in");
    let f = fixture_of(&[("src/Gauge.fl", module), ("src/Main.fl", &capture)]);
    assert!(f.ide().module_rename_edits(&[("Gauge", "Meter")]).is_none());
}

#[test]
fn a_longer_qualifier_reexported_by_a_facade_is_a_separate_module() {
    let main = "module Main exposing (..)\nimport Gauge\nimport Kit\nlet n = Gauge.read 1 + Gauge.Child.read 2\n";
    let f = fixture_of(&[
        (
            "src/Gauge.fl",
            "module Gauge exposing (..)\nlet read x = x\n",
        ),
        (
            "src/Gauge/Child.fl",
            "module Gauge.Child exposing (..)\nlet read x = x\n",
        ),
        (
            "src/Kit.fl",
            "module Kit exposing (module Gauge.Child)\nimport Gauge.Child\n",
        ),
        ("src/Main.fl", main),
    ]);
    assert_eq!(
        rewritten(&f, "Main", "Gauge", "Meter"),
        "module Main exposing (..)\nimport Meter\nimport Kit\nlet n = Meter.read 1 + Gauge.Child.read 2\n"
    );
}

#[test]
fn applications_import_the_template_and_arguments_by_path() {
    let source = "module App.Use exposing (Chosen)\nmodule Chosen = App.Table(App.Keys)\n";
    let f = fixture_of(&[
        ("src/App/Table.fl", "module App.Table exposing (..)\n"),
        ("src/App/Keys.fl", "module App.Keys exposing (..)\n"),
        ("src/App/Use.fl", source),
    ]);
    for name in ["App.Table", "App.Keys"] {
        assert_eq!(
            rewritten(&f, "App.Use", name, "Data.Next"),
            source.replace(name, "Data.Next")
        );
    }
}

#[test]
fn type_refinements_bind_members_but_can_use_imports_on_the_right() {
    let source = "module Main exposing (..)\nimport Gauge\ntype module Factory = (K : KeyPolicy) -> SetApi with type Gauge = Gauge.Item\n";
    let f = fixture_of(&[
        (
            "src/Gauge.fl",
            "module Gauge exposing (..)\ntype Item = Item\n",
        ),
        ("src/Main.fl", source),
    ]);
    assert_eq!(
        rewritten(&f, "Main", "Gauge", "Meter"),
        "module Main exposing (..)\nimport Meter\ntype module Factory = (K : KeyPolicy) -> SetApi with type Gauge = Meter.Item\n"
    );
}
