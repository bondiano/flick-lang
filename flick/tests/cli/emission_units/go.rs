//! The same on Go, where the types and the runtime files of a program follow
//! from what all its modules report.

use std::env::consts::EXE_SUFFIX;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use super::common::project;
use super::{Files, build_with, differing};

const APP: &str = concat!(
    "schema-version = 1

[project]
kind = \"app\"
entry = \"App.Main\"

[build]
target = \"go\"

[tools]
\"flick/go\" = [\"go\"]
",
    crate::std_without_prelude!()
);

const SHAPE: &str = "module App.Shape exposing (Shape(..), Name(..), Size, area, unit)

unboxed type Name = Name String
  deriving Eq, Show, Schema

type Shape = Circle Float | Box Size | Tagged { names : List Name; known : Float }
  deriving Eq, Show, Schema

type alias Size = { width : Float; height : Float }

unit : Size
let unit = { width = 1; height = 1 }

/// The area of a shape.
area : Shape -> Float
let area shape =
  match shape with
  | Circle r -> r * r * 3.0
  | Tagged tags -> tags.known
  | Box size -> size.width * size.height
";

const TEXT: &str = "module App.Text exposing (label)

import Codec
import Json
import App.Shape exposing (Shape(..))

label : Shape -> String
let label shape =
  match Codec.encode_result (Codec.json Shape.schema) shape with
  | Ok json -> Json.stringify json
  | Err _ -> \"no wire form\"
";

const MAIN: &str = "module App.Main exposing (main)

import App.Shape exposing (Name(..), Shape(..), area, unit)
import App.Text exposing (label)
import Host
import List
import Platform
import String

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let shapes = [Circle 2, Box unit, Tagged { names = [Name \"disc\"]; known = 3 }]
  Platform.stdout_line (show (List.map area shapes, shapes))
  Platform.stdout_line (String.join \" \" (List.map label shapes))
";

/// The Go sources among `files`.
fn sources(files: Files) -> Files {
    (files.into_iter())
        .filter(|(path, _)| path.components().any(|c| c.as_os_str() == "go"))
        .collect()
}

#[test]
#[ignore = "needs Go"]
fn a_go_build_emits_the_modules_an_edit_reaches() {
    let files = [
        ("app/flick.toml", APP),
        ("app/src/App/Shape.fl", SHAPE),
        ("app/src/App/Text.fl", TEXT),
        ("app/src/App/Main.fl", MAIN),
    ];
    let root = project("emission-units-go", &files);
    let (_, cold) = build_with(&root, "cache", &[]);
    assert_eq!(cold["modules summarized"], cold["modules"]);
    assert_eq!(cold["units emitted"], cold["units"]);
    assert_eq!(cold["conclusions made"], 1);

    let mut clean = 0;
    let mut after = |file: &str, text: &str| {
        fs::write(root.join("app/src/App").join(file), text).expect("write");
        let (files, counts) = build_with(&root, "cache", &[]);
        clean += 1;
        let cache = format!("clean-{clean}");
        let (expected, _) = build_with(&root, &cache, &[]);
        assert_eq!(differing(&files, &expected), Vec::<PathBuf>::new());
        // the generation of the whole program, which has the IR to show
        let (whole, counted) = build_with(&root, &cache, &["--emit-ir"]);
        assert_eq!(counted.get("units"), None);
        let (files, whole) = (sources(files), sources(whole));
        assert!(files.len() > 3, "{file}");
        assert_eq!(differing(&files, &whole), Vec::<PathBuf>::new());
        let labels = [
            "modules summarized",
            "plans made",
            "units emitted",
            "conclusions made",
        ];
        labels.map(|label| counts[label])
    };
    // bodies: no other module, and no type of the program, is of another form
    let body = SHAPE.replace("r * r * 3.0", "r * r * 3.14");
    assert_eq!(after("Shape.fl", &body), [1, 0, 1, 0]);
    let constant = body.replace("width = 1;", "width = 2;");
    assert_eq!(after("Shape.fl", &constant), [1, 0, 1, 0]);
    // lines that move
    let moved = constant.replace("/// The area", "/// About them.\n///\n/// The area");
    assert_eq!(after("Shape.fl", &moved), [1, 0, 1, 0]);
    // a type whose users are compiled for its form
    let wider = moved.replace("Circle Float |", "Circle Float | Dot |");
    let wider = wider.replace("  | Box size", "  | Dot -> 0\n  | Box size");
    let [_, planned, emitted, concluded] = after("Shape.fl", &wider);
    assert_eq!((planned, concluded), (1, 1));
    assert!((3..cold["units"]).contains(&emitted), "{emitted}");
}

const SUM: &str = "module App.Sum exposing (add)

add : Int -> Int -> Int
let add a b = a * 10 + b
";

const CALLER: &str = "module App.Main exposing (main)

import App.Sum exposing (add)
import Host
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show (add 1 2))
";

#[test]
#[ignore = "needs Go"]
fn a_caller_is_kept_until_the_way_it_calls_changes() {
    let files = [
        ("app/flick.toml", APP),
        ("app/src/App/Sum.fl", SUM),
        ("app/src/App/Main.fl", CALLER),
    ];
    let root = project("emission-units-go-calls", &files);
    let caller = root.join("app/dist/go/main/m_App_Main.go");
    let program = root.join(format!("app/dist/flick-main{EXE_SUFFIX}"));
    // what the program prints, the code of the caller, and the units emitted
    let after = |sum: &str| {
        fs::write(root.join("app/src/App/Sum.fl"), sum).expect("write");
        let (files, counts) = build_with(&root, "cache", &[]);
        let ran = (Command::new(&program).output()).expect("it runs");
        let code = files.get(&caller).expect("the caller").clone();
        let (clean, _) = build_with(&root, "clean", &[]);
        assert_eq!(differing(&files, &clean), Vec::<PathBuf>::new());
        let printed = String::from_utf8(ran.stdout).expect("text");
        (printed, code, counts["units emitted"])
    };
    let (printed, code, _) = after(SUM);
    assert_eq!(printed, "12\n");
    // the caller goes by the name, and finds another body
    let body = SUM.replace("a * 10", "a * 20");
    assert_eq!(after(&body), ("22\n".into(), code.clone(), 1));
    // the same type, but now a function that gives a function
    let curried = "let add a =\n  let tens = a * 30\n  fun b -> tens + b * b";
    let curried = SUM.replace("let add a b = a * 10 + b", curried);
    let (printed, other, emitted) = after(&curried);
    assert_eq!((printed.as_str(), emitted), ("34\n", 2));
    assert_ne!(other, code);
}
