//! Static index composition requires an exact, total read of the corresponding element.
use super::list_shape_tests::{decl, validated};
use super::tests::release;

const HEADER: &str = "module App exposing (..)
import List
import Option

pick : List Int -> List Int -> List Int
let pick xs indices = List.map (fun i -> Option.with_default (-1) (List.at i xs)) indices

select : List Int -> List Int
";

#[test]
fn nested_gathers_compose_in_order_including_duplicates() {
    for (expr, result) in [
        ("pick (pick xs [4, 2, 0, 3]) [2, 1, 2]", "[0, 2, 0]"),
        (
            "pick (pick (pick xs [4, 2, 0, 3]) [2, 1, 2]) [1, 0]",
            "[2, 0]",
        ),
    ] {
        let src = format!("{HEADER}let select xs = {expr}\n");
        let ir = validated(&src);
        let select = ir
            .lines()
            .find(|line| line.starts_with("let select ="))
            .expect("select is exported");
        assert!(
            select.contains(result) && !select.contains("[4, 2, 0, 3]"),
            "{ir}"
        );
        let js = release(&src);
        let body = decl(&js, "select");
        assert!(
            body.contains(result) && !body.contains("[4, 2, 0, 3]"),
            "{body}"
        );
    }
}

#[test]
fn dynamic_invalid_and_shared_indices_keep_the_first_gather() {
    let invalid = release(&format!(
        "{HEADER}let select xs = pick (pick xs [4, 2, 0, 3]) [2, 4]\n"
    ));
    assert!(decl(&invalid, "select").contains("[2, 4]"), "{invalid}");
    for expr in [
        "pick (pick xs [4, 2, 0, 3]) [4, 1]",
        "pick (pick xs [4, 2, 0, 3]) [-1, 1]",
        "pick (pick xs [4, 2, 0, 3]) xs",
        "pick (pick xs [4, 2, 0, 3]) [List.length xs, 1]",
        "\n  let first = pick xs [4, 2, 0, 3]\n  pick first [2, 1] ++ first",
    ] {
        let js = release(&format!("{HEADER}let select xs = {expr}\n"));
        assert!(decl(&js, "select").contains("[4, 2, 0, 3]"), "{expr}\n{js}");
    }
}

#[test]
fn similar_helpers_must_not_lose_work() {
    for header in [
        HEADER.replace("List.at i xs", "List.at (i + 1) xs"),
        HEADER.replace("List.at i xs", "List.at i indices"),
        HEADER.replace("(-1)", "(List.length xs)"),
        HEADER
            .replace("(-1)", "(spin i)")
            .replace("pick :", "spin : Int -> Int\nlet spin i = spin i\n\npick :"),
        HEADER.replace("pick :", "@optimize(none)\npick :"),
        HEADER.replace("pick :", "@inline never\npick :"),
    ] {
        let js = release(&format!(
            "{header}let select xs = pick (pick xs [4, 2, 0, 3]) [2, 1]\n"
        ));
        assert!(
            decl(&js, "select").contains("[4, 2, 0, 3]"),
            "{header}\n{js}"
        );
    }
}

#[test]
fn shadowed_modules_do_not_supply_the_read_or_the_default() {
    use crate::ir::{lang_items, print, tests::check_text};
    use flick_backend_support::{Known, opt};

    let src = format!("{HEADER}let select xs = pick (pick xs [4, 2, 0, 3]) [2, 1]\n");
    let (module, _) = check_text("App", &src).expect("lowers");
    let table = lang_items();
    for own in ["List", "List.Core", "Option"] {
        let known = Known::of_program(&table, &["App", own]);
        let mut ir = module.clone();
        opt::optimize(
            &mut ir,
            &|_| true,
            &|_, _| None,
            &|_, _| None,
            &known,
            &|m| known.builtin(m),
        );
        let code = print(&ir);
        assert!(code.contains("[4, 2, 0, 3]"), "{own}\n{code}");
    }
}

#[test]
fn an_unselected_index_can_still_diverge() {
    let header = HEADER.replace("pick :", "spin : Int -> Int\nlet spin i = spin i\n\npick :");
    let js = release(&format!(
        "{header}let select xs = pick (pick xs [4, spin 2, 0, 3]) [2, 0]\n"
    ));
    assert!(decl(&js, "select").contains("spin"), "{js}");
}

#[test]
fn an_unselected_index_can_still_print() {
    let source = HEADER
        .replace("import List", "import Host\nimport List\nimport Platform")
        .replace(
            "select : List Int -> List Int",
            "@inline never
note : Int ->{Host.Console} Int
let note i =
  Platform.stdout_line (show i)
  i

select : List Int ->{Host.Console} List Int
let select xs = pick (pick xs [note 4, 2, 0, 3]) [2, 1]",
        );
    let js = release(&source);
    assert!(decl(&js, "select").contains("note(4)"), "{js}");
}
