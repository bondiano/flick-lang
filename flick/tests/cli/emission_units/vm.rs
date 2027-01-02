//! The same for an image of the VM, whose units are definitions.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::common::project;
use super::go::{MAIN, SHAPE, TEXT};
use super::{build_with, clean, differing, release};

const APP: &str = concat!(
    "schema-version = 1

[project]
kind = \"app\"
entry = \"App.Main\"

[build]
target = \"vm\"
",
    crate::std_without_prelude!()
);

/// A pattern of the whole module, a layer of the program's own and an update
/// of a record that another module takes over.
const STORE: &str = "module App.Store exposing (Stock, low, high, sold)

import App.Count exposing (fewer)

type alias Stock = { name : String; count : Int }

let (low, high) = (1, 2 + 3)

sold : Stock -> Stock
let sold stock = fewer { ...stock; name = stock.name ++ \"!\" }
";

const COUNT: &str = "module App.Count exposing (fewer)

fewer : { name : String; count : Int } -> { name : String; count : Int }
let fewer stock = { ...stock; count = stock.count - 1 }
";

fn main_with_store() -> String {
    MAIN.replace(
        "import Host\n",
        "import App.Store exposing (high, low, sold)\nimport Host\n",
    ) + "  Platform.stdout_line (show (low, high, sold { name = \"disc\"; count = 7 }))\n"
}

fn printed(root: &Path) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["run", "--target", "vm", "app/dist/main.fvm"])
        .current_dir(root)
        .output()
        .expect("flick runs");
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).expect("UTF-8")
}

#[test]
fn an_image_lowers_the_definitions_an_edit_reaches() {
    let main = main_with_store();
    let files = [
        ("app/flick.toml", APP),
        ("app/src/App/Shape.fl", SHAPE),
        ("app/src/App/Text.fl", TEXT),
        ("app/src/App/Store.fl", STORE),
        ("app/src/App/Count.fl", COUNT),
        ("app/src/App/Main.fl", &main),
    ];
    let root = project("emission-units-vm", &files);
    let (_, cold) = build_with(&root, "cache", &[]);
    assert_eq!(cold["modules summarized"], 5);
    assert_eq!(cold["units emitted"], cold["units"]);
    let said = printed(&root);
    assert!(
        said.contains("(1, 5, { count = 6, name = \"disc!\" })"),
        "{said}"
    );

    // how many modules and definitions the build after an edit looked into
    let after = |file: &str, text: &str| {
        fs::write(root.join("app/src/App").join(file), text).expect("write");
        let (files, counts) = build_with(&root, "cache", &[]);
        let none = Vec::<PathBuf>::new();
        assert_eq!(differing(&files, &clean(&root, &[])), none, "{file}");
        ["modules summarized", "units emitted"].map(|label| counts[label])
    };
    let [modules, of_shape] = after("Shape.fl", &SHAPE.replace("* 3.0", "* 3.5"));
    assert_eq!(modules, 1);
    assert!((3..cold["units"] / 4).contains(&of_shape), "{of_shape}");
    assert!(printed(&root).starts_with("([14"), "{}", printed(&root));
    let again = SHAPE.replace("* 3.0", "* 3.25");
    assert_eq!(after("Shape.fl", &again), [1, of_shape]);

    // what a module of the library has more to give, and what it gave before
    let joined = main.replace("String.join \" \"", "String.join (String.repeat 2 \" \")");
    let [modules, definitions] = after("Main.fl", &joined);
    assert!(modules == 1 && definitions > 1, "{definitions}");
    let other = main.replace("\" \"", "\", \"");
    assert_eq!(after("Main.fl", &other), [1, 1]);

    // a function that now keeps what it is given: its caller is lowered again
    let keeps = COUNT.replace(
        "let fewer stock = {",
        "let fewer stock =\n  let _ = [stock]\n  {",
    );
    let [modules, _] = after("Count.fl", &keeps);
    assert!((1..=2).contains(&modules), "{modules}");

    // an export that goes, with those who used it
    let fewer = STORE
        .replace("high, sold)", "sold)")
        .replace("high", "most");
    fs::write(root.join("app/src/App/Store.fl"), fewer).expect("write");
    let without = (main.replace("exposing (high, low,", "exposing (low,"))
        .replace("(low, high,", "(low, low,");
    let [modules, _] = after("Main.fl", &without);
    assert_eq!(modules, 2);
    assert!(printed(&root).contains("(1, 1, {"));
}

/// A release build of the program in `root`, and then one after each edit: the
/// modules optimized for it, those whose definitions changed, and the
/// definitions lowered.
fn release_edits(root: &Path) -> impl Fn(&str, &str) -> [u64; 3] {
    let release = ["--profile", "release"];
    let (_, cold) = build_with(root, "cache", &release);
    for label in ["modules optimized", "modules summarized"] {
        assert_eq!(cold[label], cold["modules"], "{label}");
    }
    assert_eq!(cold["units emitted"], cold["units"]);
    move |file, text| {
        fs::write(root.join("app/src/App").join(file), text).expect("write");
        let (files, counts) = build_with(root, "cache", &release);
        let clean = clean(root, &release);
        assert_eq!(differing(&files, &clean), Vec::<PathBuf>::new(), "{file}");
        ["modules optimized", "modules summarized", "units emitted"].map(|label| counts[label])
    }
}

/// The program of the JavaScript tests with these two of its modules.
fn release_app(name: &str, shape: &str, text: &str) -> PathBuf {
    let files = [
        ("app/flick.toml", APP),
        ("app/src/App/Shape.fl", shape),
        ("app/src/App/Text.fl", text),
        ("app/src/App/Note.fl", release::NOTE),
        ("app/src/App/Main.fl", release::MAIN),
    ];
    project(name, &files)
}

#[test]
fn a_release_image_lowers_what_read_the_code_an_edit_changed() {
    let root = release_app("emission-units-vm-release", release::SHAPE, release::TEXT);
    let after = release_edits(&root);
    let mut shape = release::SHAPE.to_owned();
    let mut edit = |from: &str, to: &str| {
        assert!(shape.contains(from), "{from}");
        shape = shape.replace(from, to);
        after("Shape.fl", &shape)
    };
    // Main has what it gives for a constant, and Text only looked at it
    let sum = edit("first + sum rest", "first + 1.0 + sum rest");
    assert_eq!(sum, [3, 2, 4]);
    // only Text has a copy
    assert_eq!(edit("n / 2.0", "n / 4.0"), [2, 2, 4]);
    // nobody but its own module
    assert_eq!(edit("r * r * 3.0", "r * r * 3.14"), [1, 1, 3]);
    // a position alone says nothing to the others
    assert_eq!(edit("sum : List", "// of them all\nsum : List"), [1, 1, 3]);
    // a constant that Main has in a text of its own
    for note in ["over", "done again"] {
        let text = release::NOTE.replace("done", note);
        assert_eq!(after("Note.fl", &text), [2, 2, 1], "{note}");
    }
    assert!(
        printed(&root).ends_with("5 done again\n"),
        "{}",
        printed(&root)
    );
    // a function the library had no part of
    let reaching = (release::MAIN.replace("import Platform", "import Platform\nimport String"))
        .replace("\\{note}", "\\{String.pad_start 9 \"-\" note}");
    assert_eq!(after("Main.fl", &reaching), [1, 1, 3]);
}

#[test]
fn a_copy_in_a_release_image_follows_the_chosen_method_and_its_size() {
    let (mut shape, text) = release::with_methods();
    let root = release_app("emission-units-vm-copies", &shape, &text);
    let after = release_edits(&root);
    let mut edit = |from: &str, to: &str| {
        assert!(shape.contains(from), "{from}");
        shape = shape.replace(from, to);
        after("Shape.fl", &shape)
    };
    // Text has copies of the method its class gives and of the one that calls
    assert_eq!(edit("size a + size a", "2.0 * size a"), [1, 2, 5]);
    assert_eq!(edit("= area shape", "= 1.0 + area shape"), [2, 2, 5]);
    // not of those of an instance it does not use
    assert_eq!(edit("let size n = n", "let size n = n + 1.0"), [1, 1, 4]);
    // another method is chosen, then the one of the class says nothing more
    let own = "= 1.0 + area shape\n  let twice shape = 7.0";
    assert_eq!(edit("= 1.0 + area shape", own), [2, 2, 3]);
    assert!(printed(&root).starts_with("7\n"), "{}", printed(&root));
    assert_eq!(edit("2.0 * size a", "3.0 * size a"), [1, 1, 2]);
    // without its hint, and with a body past the limit, it is a call
    assert_eq!(edit("@inline\nhalf", "half"), [2, 2, 4]);
    // whose body Text looks at and leaves where it is
    assert_eq!(edit("n / 2.0", "n / 4.0"), [2, 1, 3]);
    assert_eq!(edit("half : Float", "@inline\nhalf : Float"), [2, 2, 3]);
    let large = (1..60).map(|i| format!("(n * {i}.5 + n / {i}.5)"));
    let large = large.collect::<Vec<_>>().join(" + ");
    assert_eq!(edit("n / 4.0", &large), [2, 2, 4]);
    assert_eq!(edit(&large, "n / 8.0"), [2, 2, 3]);
}

#[test]
fn a_type_alone_brings_nothing_of_the_library_into_an_image() {
    let main = "module App.Main exposing (main)

import Duration

main : Unit -> Unit
let main () = ()
";
    let files = [("app/flick.toml", APP), ("app/src/App/Main.fl", main)];
    let root = project("emission-units-vm-alias", &files);
    for profile in ["debug", "release"] {
        let profile = ["--profile", profile];
        fs::write(root.join("app/src/App/Main.fl"), main).expect("write");
        let (before, _) = build_with(&root, "cache", &profile);
        // the code is what it was, so is what the program reaches
        let alias = format!("{main}type alias Wait = Duration.Duration\n");
        fs::write(root.join("app/src/App/Main.fl"), alias).expect("write");
        let (after, _) = build_with(&root, "cache", &profile);
        let none = Vec::<PathBuf>::new();
        assert_eq!(differing(&after, &clean(&root, &profile)), none);
        assert_eq!(differing(&after, &before), none);
    }
}

#[test]
fn a_release_image_has_copies_for_types_that_nest_deep() {
    const DEEP: usize = 60;
    let shape = "module App.Shape exposing (shown)

shown : Show a => a -> String
let shown value = \"\\{show value}!\"
";
    let main = format!(
        "module App.Main exposing (main)

import App.Shape exposing (shown)
import Host
import Platform

main : Unit ->{{Host.Console; AppError}} Unit
let main () = Platform.stdout_line (shown ({}2.0{}))
",
        "Some (".repeat(DEEP),
        ")".repeat(DEEP)
    );
    let files = [
        ("app/flick.toml", APP),
        ("app/src/App/Shape.fl", shape),
        ("app/src/App/Main.fl", &main),
    ];
    let root = project("emission-units-vm-deep", &files);
    let after = release_edits(&root);
    after("Shape.fl", &shape.replace('!', "?"));
    assert!(printed(&root).ends_with("))?\n"), "{}", printed(&root));
}
