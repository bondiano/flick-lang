use super::{action, applied, fixture_of, main};
use crate::diagnostics::codes;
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

#[test]
fn define_missing_type_counts_only_arguments_of_the_selected_head() {
    for (usage, declaration) in [
        ("Page", "type Page"),
        ("Page Int", "type Page a"),
        ("List (Page Int (List String))", "type Page a b"),
        ("List Page", "type Page"),
        ("(Page Int) String", "type Page a b"),
    ] {
        let src = format!(
            "module App.Main exposing (keep)\n\n/// Keep the value.\nkeep : {usage} -> {usage}\nlet keep xs = xs // end\n"
        );
        let (f, _) = main(&src);
        let at = f.at("App.Main", "Page", 0);
        let fix = action(&f, at + 4, at + 4, "define type `Page`").expect(usage);
        assert_eq!(fix.kind, "quickfix");
        let fixed = applied(&src, &fix);
        assert_eq!(fixed, format!("{src}\n{declaration}\n"));
        let (checked, _) = main(&fixed);
        assert!(
            checked.analysis.diagnostics.is_empty(),
            "{usage}: {:?}",
            checked.analysis.diagnostics
        );
        assert!(action(&checked, at, at, "define type").is_none());
    }
}

#[test]
fn define_missing_type_preserves_line_endings_and_unrelated_errors() {
    let src = "module App.Main exposing (keep)\r\n\r\nkeep : Page Int -> Page Int\r\nlet keep x = missing x";
    let (f, _) = main(src);
    let at = f.at("App.Main", "Page", 0);
    let fix = action(&f, at, at, "define type `Page`").expect("define Page");
    assert_eq!(applied(src, &fix), format!("{src}\r\n\r\ntype Page a"));
}

#[test]
fn define_missing_type_skips_imports_classes_qualified_names_and_conflicting_arities() {
    for (signature, name) in [
        ("NonEmpty Int -> NonEmpty Int", "NonEmpty"),
        ("AbsentClass a => a -> a", "AbsentClass"),
        ("Other.Page Int -> Other.Page Int", "Page"),
        ("Page Int -> Page Int String", "Page"),
        ("Int -> Int", "Int"),
    ] {
        let src =
            format!("module App.Main exposing (keep)\n\nkeep : {signature}\nlet keep x = x\n");
        let (f, _) = main(&src);
        let at = f.at("App.Main", name, 0);
        assert!(action(&f, at, at, "define type").is_none(), "{signature}");
    }
}

#[test]
fn define_missing_type_can_reveal_an_unknown_argument() {
    let src = "module App.Main exposing (keep)\n\nkeep : Page User -> Page User\nlet keep x = x\n";
    let (f, _) = main(src);
    let at = f.at("App.Main", "Page", 0);
    let fixed = applied(
        src,
        &action(&f, at, at, "define type `Page`").expect("Page"),
    );
    assert_eq!(fixed, format!("{src}\ntype Page a\n"));
    let (f, _) = main(&fixed);
    let at = f.at("App.Main", "User", 0);
    let fixed = applied(
        &fixed,
        &action(&f, at, at, "define type `User`").expect("User"),
    );
    assert!(fixed.ends_with("\ntype User\n"));
    assert!(main(&fixed).0.analysis.diagnostics.is_empty());
}

#[test]
fn define_missing_type_does_not_shadow_an_import_blocked_by_an_alias() {
    let src = "module App.Main exposing (keep)\n\nimport App.Shapes as NonEmpty\n\nkeep : NonEmpty Int -> NonEmpty Int\nlet keep x = x\n";
    let (f, _) = main(src);
    let at = f.at("App.Main", "NonEmpty Int", 0);
    assert!(action(&f, at, at, "import `NonEmpty`").is_none());
    assert!(action(&f, at, at, "define type").is_none());
}

#[test]
fn define_missing_type_prefers_an_unimported_project_module() {
    let src = "module App.Main exposing (keep)\n\nkeep : Shape -> Shape\nlet keep x = x\n";
    // fixture_of follows the last file's imports. Load both siblings into
    // the same analysis, as the LSP does, without importing Shapes in Main.
    let f = fixture_of(&[
        ("src/App/Shapes.fl", super::SHAPES),
        ("src/App/Main.fl", src),
        (
            "src/App/Root.fl",
            "module App.Root exposing (..)\nimport App.Shapes\nimport App.Main\n",
        ),
    ]);
    let at = f.at("App.Main", "Shape", 0);
    assert!(action(&f, at, at, "define type").is_none());
    let import = action(&f, at, at, "import `Shape` from `App.Shapes`").expect("project type");
    let fixed = applied(src, &import);
    assert_eq!(
        fixed,
        src.replace("\n\nkeep", "\n\nimport App.Shapes exposing (Shape)\n\nkeep")
    );
    let (checked, _) = main(&fixed);
    assert!(
        checked.analysis.diagnostics.is_empty(),
        "{:?}",
        checked.analysis.diagnostics
    );
}

#[test]
fn add_missing_type_parameters_in_first_use_order_on_each_occurrence() {
    for (before, after) in [
        ("type Box = Box a", "type Box a = Box a"),
        (
            "type Pick (t : Type) /* keep */ = First z t | Second b z",
            "type Pick (t : Type) z b /* keep */ = First z t | Second b z",
        ),
        (
            "type alias Row = { id : forall x. x -> x; value : z; more : (a, z) }",
            "type alias Row z a = { id : forall x. x -> x; value : z; more : (a, z) }",
        ),
        ("type alias Wrap = f a", "type alias Wrap f a = f a"),
    ] {
        let header = "module App.Main exposing (..)\n\n";
        let src = format!("{header}{before}\n");
        let (f, _) = main(&src);
        let mut count = 0;
        for d in &f.analysis.diagnostics {
            if d.code != codes::T001 {
                continue;
            }
            count += 1;
            let at = d.span.expect("unknown variable").start;
            let fix = action(&f, at, at, "add missing type parameter")
                .unwrap_or_else(|| panic!("{before}: {d:?}"));
            assert_eq!(fix.kind, "quickfix");
            let fixed = applied(&src, &fix);
            assert_eq!(fixed, format!("{header}{after}\n"));
            let (checked, _) = main(&fixed);
            assert!(
                checked.analysis.diagnostics.is_empty(),
                "{:?}",
                checked.analysis.diagnostics
            );
        }
        assert!(count > 0, "{before}: {:?}", f.analysis.diagnostics);
    }
}

#[test]
fn missing_parameter_action_leaves_scoped_variables_and_existing_uses_alone() {
    for (declaration, needle) in [
        ("type Box a = Box a", "a\n"),
        ("type Box = Box a : Box", "a : Box"),
        ("type alias Box = forall a. a -> a", "a\n"),
        ("id : a -> a\nlet id x = x", "a ->"),
        ("type Box = Box a\n\nid : Box -> Box\nlet id x = x", "a\n"),
        ("type Mixed t = Keep a | Only Int : Mixed Int", "a |"),
    ] {
        let src = format!("module App.Main exposing (..)\n\n{declaration}\n");
        let (f, _) = main(&src);
        let at = f.at("App.Main", needle, 0);
        assert!(
            action(&f, at, at, "add missing type parameter").is_none(),
            "{declaration}"
        );
    }
}

#[test]
fn adding_a_parameter_never_edits_another_unfinished_declaration() {
    let source = "module App.Main exposing (..)\n\ntype Box = Box a\n\ntype Other = Other b\n";
    let (f, _) = main(source);
    let at = f.at("App.Main", "a\n", 0);
    let fix = action(&f, at, at, "add missing type parameter").expect("fix first declaration");
    assert_eq!(
        applied(source, &fix),
        source.replace("type Box", "type Box a")
    );
}
