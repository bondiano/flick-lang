//! In release a module holds copies of what it takes from others, so an edit
//! reaches the modules that read what it changed, and no more.

use std::fs;
use std::path::{Path, PathBuf};

use super::common::project;
use super::{APP, build_with, clean, differing};

pub(super) const SHAPE: &str = "module App.Shape exposing (Shape(..), Sized, area, half, size, sum)

type Shape = Circle Float | Square Float
  deriving Eq, Show

class Sized a =
  size : a -> Float

instance Sized Shape =
  let size shape = area shape

@inline
half : Float -> Float
let half n = n / 2.0

area : Shape -> Float
let area shape =
  match shape with
  | Circle r -> r * r * 3.0
  | Square a -> a * a

sum : List Float -> Float
let sum items =
  match items with
  | [] -> 0.0
  | [first, ...rest] -> first + sum rest
";

pub(super) const TEXT: &str = "module App.Text exposing (label)

import App.Shape exposing (Shape(..), half, size, sum)

label : Float -> String
let label n = \"\\{show (sum [size (Circle n), half n])}\"
";

pub(super) const NOTE: &str = "module App.Note exposing (note)

note : String
let note = \"done\"
";

pub(super) const MAIN: &str = "module App.Main exposing (main)

import App.Note exposing (note)
import App.Shape exposing (sum)
import App.Text exposing (label)
import Host
import List
import Platform

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let args = Platform.args ()
  Platform.stdout_line (label (sum (List.map (fun _ -> 1.0) args)))
  Platform.stdout_line \"\\{show (sum [1.0, 2.0])} \\{note}\"
";

/// A release build of the program in `root`, and then one after each edit: the
/// modules summarized, the plans made and the units emitted for it.
fn edits(root: &Path) -> impl Fn(&str, &str) -> [u64; 3] {
    let release = ["--profile", "release"];
    let (_, cold) = build_with(root, "cache", &release);
    assert_eq!(cold["modules summarized"], cold["modules"]);
    assert_eq!(cold["units emitted"], cold["units"]);
    assert_eq!(cold["generations"], 0);
    move |file, text| {
        fs::write(root.join("app/src/App").join(file), text).expect("write");
        let (mut files, counts) = build_with(root, "cache", &release);
        let clean = clean(root, &release);
        assert_eq!(differing(&files, &clean), Vec::<PathBuf>::new(), "{file}");
        // the generation of the whole program, which has the IR to show
        let whole = ["--profile", "release", "--emit-ir"];
        let (mut whole, counted) = build_with(root, "cache", &whole);
        assert_eq!((counted.get("units"), counted["generations"]), (None, 1));
        // the record of that build lists the file of the IR too
        for files in [&mut files, &mut whole] {
            let own = ["program.ir.json", ".flick-backend.cbor"];
            files.retain(|path, _| !own.iter().any(|name| path.ends_with(name)));
        }
        assert_eq!(differing(&files, &whole), Vec::<PathBuf>::new(), "{file}");
        ["modules summarized", "plans made", "units emitted"].map(|label| counts[label])
    }
}

#[test]
fn an_edit_in_release_emits_the_modules_that_read_what_it_changed() {
    let files = [
        ("app/flick.toml", APP),
        ("app/src/App/Shape.fl", SHAPE),
        ("app/src/App/Text.fl", TEXT),
        ("app/src/App/Note.fl", NOTE),
        ("app/src/App/Main.fl", MAIN),
    ];
    let root = project("emission-units-release", &files);
    let after = edits(&root);
    // Main has what it gives for a constant; the call in Text stays a call
    let sum = SHAPE.replace("first + sum rest", "first + 1.0 + sum rest");
    assert_eq!(after("Shape.fl", &sum), [1, 0, 2]);
    // only Text has a copy
    let half = sum.replace("n / 2.0", "n / 4.0");
    assert_eq!(after("Shape.fl", &half), [1, 0, 2]);
    // nobody but its own module
    let area = half.replace("r * r * 3.0", "r * r * 3.14");
    assert_eq!(after("Shape.fl", &area), [1, 0, 1]);
    // a position alone says nothing to the others
    let moved = area.replace("sum : List", "// of them all\nsum : List");
    assert_eq!(after("Shape.fl", &moved), [1, 0, 1]);
    // a constant that Main has in a text of its own
    for note in ["over", "done again"] {
        let text = NOTE.replace("done", note);
        assert_eq!(after("Note.fl", &text), [1, 0, 2], "{note}");
    }
    // a function the library had no part of
    let reaching = (MAIN.replace("import Platform", "import Platform\nimport String"))
        .replace("\\{note}", "\\{String.pad_start 9 \"-\" note}");
    assert_eq!(after("Main.fl", &reaching), [2, 1, 2]);
}

/// [`SHAPE`] with a second instance and a method that an instance may leave
/// to its class, and [`TEXT`] that calls it.
pub(super) fn with_methods() -> (String, String) {
    let shape = (SHAPE.replace("size, sum)", "size, sum, twice)"))
        .replace(
            "  size : a -> Float\n",
            "  size : a -> Float\n  twice : a -> Float\n  let twice a = size a + size a\n",
        )
        .replace(
            "@inline\n",
            "instance Sized Float =\n  let size n = n\n\n@inline\n",
        );
    let text = (TEXT.replace("size, sum)", "sum, twice)")).replace("size (", "twice (");
    (shape, text)
}

#[test]
fn a_copy_in_release_follows_the_chosen_method_the_hint_and_the_size() {
    let (shape, text) = with_methods();
    let files = [
        ("app/flick.toml", APP),
        ("app/src/App/Shape.fl", &shape),
        ("app/src/App/Text.fl", &text),
        ("app/src/App/Note.fl", NOTE),
        ("app/src/App/Main.fl", MAIN),
    ];
    let root = project("emission-units-release-copies", &files);
    let after = edits(&root);
    let mut shape = shape;
    let mut edit = |from: &str, to: &str| {
        assert!(shape.contains(from), "{from}");
        shape = shape.replace(from, to);
        after("Shape.fl", &shape)
    };
    // Text asks for the method its class gives and for the one that calls
    assert_eq!(edit("size a + size a", "2.0 * size a"), [1, 0, 2]);
    assert_eq!(edit("= area shape", "= 1.0 + area shape"), [1, 0, 2]);
    // not for those of an instance it does not use
    assert_eq!(edit("let size n = n", "let size n = n + 1.0"), [1, 0, 1]);
    // another method is chosen, then the one of the class says nothing more
    let own = "= 1.0 + area shape\n  let twice shape = 7.0";
    assert_eq!(edit("= 1.0 + area shape", own), [1, 1, 2]);
    assert_eq!(edit("2.0 * size a", "3.0 * size a"), [1, 0, 1]);

    // without its hint a function is a call, whose body nobody asks for
    assert_eq!(edit("@inline\nhalf", "half"), [1, 0, 2]);
    assert_eq!(edit("n / 2.0", "n / 4.0"), [1, 0, 1]);
    assert_eq!(edit("half : Float", "@inline\nhalf : Float"), [1, 0, 2]);
    // one that grows past the limit is a call again, and back
    let large = (1..60).map(|i| format!("(n * {i}.5 + n / {i}.5)"));
    let large = large.collect::<Vec<_>>().join(" + ");
    assert_eq!(edit("n / 4.0", &large), [1, 0, 2]);
    let text = root.join("app/dist/App/Text.js");
    let calls = || fs::read_to_string(&text).expect("built").contains("half(");
    assert!(calls());
    assert_eq!(edit(&large, "n / 8.0"), [1, 0, 2]);
    assert!(!calls());
}
