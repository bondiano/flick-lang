use super::{action, applied, fixture_of, main};
use crate::ide::CompletionKind;

#[test]
fn auto_import_of_a_bare_type_exposes_it_once() {
    let src = "module App.Main exposing (keep)\n\nkeep : NonEmpty Int -> NonEmpty Int\nlet keep xs = xs\n";
    let (f, _) = main(src);
    let at = f.at("App.Main", "NonEmpty", 0);
    let fix = action(&f, at + 8, at + 8, "import `NonEmpty` from `NonEmpty`").expect("type import");
    let fixed = applied(src, &fix);
    assert_eq!(
        fixed,
        src.replace(
            "\n\nkeep",
            "\n\nimport NonEmpty exposing (NonEmpty)\n\nkeep"
        )
    );
    let (checked, _) = main(&fixed);
    assert!(
        checked.analysis.diagnostics.is_empty(),
        "{:?}",
        checked.analysis.diagnostics
    );
    let at = checked.at("App.Main", "NonEmpty Int", 0);
    assert!(action(&checked, at, at, "import `NonEmpty`").is_none());
    let items = checked.ide().complete(checked.file("App.Main"), at, false);
    let ty = items
        .iter()
        .find(|c| c.label == "NonEmpty")
        .expect("in scope");
    assert_eq!(ty.kind, CompletionKind::Type);
    assert!(ty.edits.is_empty());
    let qualified = src.replace("NonEmpty", "NonEmpty.NonEmpty");
    let (f, _) = main(&qualified);
    let at = f.at("App.Main", "NonEmpty", 1);
    assert!(action(&f, at, at, "import `NonEmpty`").is_none());
}

#[test]
fn auto_import_extends_plain_aliased_and_grouped_type_imports() {
    for (ty, before, after) in [
        ("NonEmpty Int", "NonEmpty", "NonEmpty exposing (NonEmpty)"),
        (
            "NonEmpty Int",
            "NonEmpty as N exposing (head)",
            "NonEmpty as N exposing (head, NonEmpty)",
        ),
        (
            "Shape",
            "App.{Shapes as S}",
            "App.{Shapes as S exposing (Shape)}",
        ),
    ] {
        let src = format!(
            "module App.Main exposing (keep)\n\nimport {before}\n\nkeep : {ty} -> {ty}\nlet keep xs = xs\n"
        );
        let (f, _) = main(&src);
        let name = ty.split_whitespace().next().expect("type");
        let at = f.at("App.Main", &format!("{ty} ->"), 0);
        let fix = action(&f, at, at, &format!("import `{name}`")).expect("extend import");
        assert_eq!(applied(&src, &fix), src.replacen(before, after, 1));
        let items = f.ide().complete(f.file("App.Main"), at, false);
        let item = items
            .iter()
            .filter(|c| c.label == name)
            .min_by_key(|c| c.sort)
            .expect("type completion");
        assert_eq!(item.kind, CompletionKind::Type);
        assert_eq!(item.edits, fix.edits, "{before}");
        if before == "NonEmpty" {
            assert!(items.iter().any(|c| c.kind == CompletionKind::Module
                && c.label == name
                && c.edits.is_empty()
                && c.sort > item.sort));
        }
    }
}

#[test]
fn auto_import_distinguishes_the_instance_class_from_its_argument() {
    let mut src = "module App.Main exposing (..)\n\ninstance Numeric (NonEmpty Int)\n".to_owned();
    for name in ["Numeric", "NonEmpty"] {
        let (f, _) = main(&src);
        let at = f.at("App.Main", name, 0);
        let fix = action(&f, at, at, &format!("import `{name}`")).expect("import");
        src = applied(&src, &fix);
        assert!(
            src.contains(&format!("import {name} exposing ({name})")),
            "{src}"
        );
    }
}

#[test]
fn unresolved_class_can_be_imported() {
    let src =
        "module App.Main exposing (Expr(..))\n\ntype Expr a =\n  | Numeric a => Add a a : Expr a\n";
    let (f, text) = main(src);
    let at = f.at("App.Main", "Numeric", 0);
    let a = action(&f, at, at, "import `Numeric`").expect("class import");
    assert!(applied(&text, &a).contains("import Numeric exposing (Numeric)"));

    let existing = src.replace("\ntype Expr", "\nimport Numeric\n\ntype Expr");
    let (f, text) = main(&existing);
    let at = f.at("App.Main", "Numeric a", 0);
    let a = action(&f, at, at, "import `Numeric`").expect("extend import");
    assert!(applied(&text, &a).contains("import Numeric exposing (Numeric)"));

    let classes = "module App.Classes exposing (Named)\n\nclass Named a =\n  name : a -> String\n";
    let needs = "module App.Main exposing (Box(..))\n\nimport App.Classes\n\ntype Box a =\n  | Named a => Box a : Box a\n";
    let f = fixture_of(&[("src/App/Classes.fl", classes), ("src/App/Main.fl", needs)]);
    let at = f.at("App.Main", "Named a", 0);
    let a = action(&f, at, at, "import `Named`").expect("project class import");
    assert!(applied(needs, &a).contains("import App.Classes exposing (Named)"));
}
