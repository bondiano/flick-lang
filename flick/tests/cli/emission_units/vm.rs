//! The same for an image of the VM, whose units are definitions.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::common::project;
use super::go::{MAIN, SHAPE, TEXT};
use super::{build_with, clean, differing};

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
