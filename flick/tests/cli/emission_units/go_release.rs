//! A release build for Go, where a module also has the instances of generic
//! code that its own code needs, wherever that code is from.

use std::fs;
use std::path::PathBuf;

use super::common::project;
use super::go::{APP, sources};
use super::{build_with, clean, differing};

const BAG: &str = "module App.Bag exposing (Bag(..), Sized, heavier, largest, weight)

type Bag a = Bag { items : List a; extra : Int }
  deriving Eq, Show

class Sized a =
  size : a -> Int

instance Sized Int =
  let size n = n

instance Sized a => Sized (Bag a) =
  let size bag = weight bag

weight : Sized a => Bag a -> Int
let weight (Bag bag) = total bag.items + bag.extra

total : Sized a => List a -> Int
let total items =
  match items with
  | [] -> 0
  | [first, ...rest] -> size first + total rest

heavier : Sized a => Bag a -> Bag a -> Bool
let heavier a b = weight a > weight b

largest : List Int -> Int
let largest items =
  match items with
  | [] -> 0
  | [first, ...rest] ->
    let other = largest rest
    if first > other then first else other
";

const TEXT: &str = "module App.Text exposing (label)

import App.Bag exposing (Bag(..), heavier, weight)

label : Int -> String
let label n =
  let bag = Bag { items = [n, n + 1]; extra = 3 }
  let outer = Bag { items = [bag, bag]; extra = 0 }
  \"\\{show (weight outer)} \\{show (heavier bag bag)} \\{show outer}\"
";

const NOTE: &str = "module App.Note exposing (note)

import List

note : List Int -> String
let note items = show (List.sort items)
";

// its loops call functions of the library that it does not name
const LOOPS: &str = "module App.Note exposing (note)

import Bytes
import HashMap
import List

note : List Int -> String
let note items =
  let odd =
    Bytes.to_list (Bytes.encode_utf8 \"abc\")
    |> List.map (* 3)
    |> List.filter (_ % 2 == 1)
    |> List.fold_left (+) 0
  let doubled = List.fold_right (fun x map -> HashMap.insert x (x * 2) map) HashMap.empty items
  \"\\{show odd} \\{show (List.sort (HashMap.to_list doubled))}\"
";

const MAIN: &str = "module App.Main exposing (main)

import App.Bag exposing (largest)
import App.Note exposing (note)
import App.Text exposing (label)
import Host
import List
import Platform

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let n = List.length (Platform.args ())
  Platform.stdout_line (label n)
  Platform.stdout_line (note [largest [n, 2], n, 1])
";

fn edited(text: &str, from: &str, to: &str) -> String {
    assert!(text.contains(from), "{from}");
    text.replace(from, to)
}

#[test]
#[ignore = "needs Go"]
fn a_go_release_makes_again_what_an_edit_gives_others() {
    let files = [
        ("app/flick.toml", APP),
        ("app/src/App/Bag.fl", BAG),
        ("app/src/App/Text.fl", TEXT),
        ("app/src/App/Note.fl", NOTE),
        ("app/src/App/Main.fl", MAIN),
    ];
    let root = project("emission-units-go-release", &files);
    let release = ["--profile", "release"];
    let (_, cold) = build_with(&root, "cache", &release);
    assert_eq!(cold["modules summarized"], cold["modules"]);
    assert_eq!(cold["units emitted"], cold["units"]);
    assert_eq!(cold["generations"], 0);

    let after = |file: &str, text: &str| {
        fs::write(root.join("app/src/App").join(file), text).expect("write");
        let (files, counts) = build_with(&root, "cache", &release);
        let clean = clean(&root, &release);
        assert_eq!(differing(&files, &clean), Vec::<PathBuf>::new(), "{file}");
        // the generation of the whole program, which has the IR to show
        let whole = ["--profile", "release", "--emit-ir"];
        let (whole, counted) = build_with(&root, "cache", &whole);
        assert_eq!((counted.get("units"), counted["generations"]), (None, 1));
        let (files, whole) = (sources(files), sources(whole));
        assert!(files.len() > 3, "{file}");
        assert_eq!(differing(&files, &whole), Vec::<PathBuf>::new(), "{file}");
        ["modules summarized", "plans made", "units emitted"].map(|label| counts[label])
    };
    // what nobody reads, its own code neither
    let ended = format!("{NOTE}\n// the end\n");
    assert_eq!(after("Note.fl", &ended), [1, 0, 1]);
    // a function that is called where it is
    let largest = edited(
        BAG,
        "| [] -> 0\n  | [first, ...rest] ->\n",
        "| [] -> 1\n  | [first, ...rest] ->\n",
    );
    assert_eq!(after("Bag.fl", &largest), [1, 0, 1]);
    // the body of a generic one, which Text has an instance of
    let total = edited(
        &largest,
        "size first + total rest",
        "size first + 2 * total rest",
    );
    assert_eq!(after("Bag.fl", &total), [1, 0, 2]);
    // a position alone moves the lines of the instance too
    let moved = edited(&total, "total : Sized", "// of them all\ntotal : Sized");
    assert_eq!(after("Bag.fl", &moved), [1, 0, 2]);
    // code that names a module the program had no part of
    let note = edited(
        &edited(
            NOTE,
            "import List\n",
            "import List\nimport Ordering\nimport Reducer\n",
        ),
        "show (List.sort items)",
        "show (Reducer.combine_all Ordering.reducer (List.map (compare _ 1) items))",
    );
    let [summarized, planned, emitted] = after("Note.fl", &note);
    assert_eq!((summarized > 0, planned), (true, 1));
    assert!(emitted < cold["units"], "{emitted}");
    // the optimized code reaches more of the library than the module did
    let [_, planned, _] = after("Note.fl", LOOPS);
    assert_eq!(planned, 1);
}

const PICK: &str = "module App.Pick exposing (pick)

pick : Option Int -> Int -> Int
let pick op y =
  match op with
  | Some n -> n
  | None ->
    if y > 4 then y * 9 - 13 * y + y * y
    else y * 5 - y * 17 + y * y * y - 8 + y * y * y * 2 - y * 31
";

const PICKS: &str = "module App.Main exposing (main)

import App.Pick exposing (pick)
import Host
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () = for i <- [1, 2, 7] do Platform.stdout_line (show (pick (Some i) 5))
";

#[test]
#[ignore = "needs Go"]
fn a_call_that_names_a_case_takes_the_code_of_it() {
    let files = [
        ("app/flick.toml", APP),
        ("app/src/App/Pick.fl", PICK),
        ("app/src/App/Main.fl", PICKS),
    ];
    let root = project("emission-units-go-cases", &files);
    let main = root.join("app/dist/go/main/m_App_Main/m_App_Main.go");
    let calls = |args: &[&str]| {
        let (files, _) = build_with(&root, "cache", &[&["--profile", "release"], args].concat());
        let text = String::from_utf8_lossy(&files[&main]).into_owned();
        (sources(files), text.matches("F_App_Pick__pick").count())
    };
    let (files, called) = calls(&[]);
    assert_eq!(called, 0);
    assert_eq!(
        differing(&files, &calls(&["--emit-ir"]).0),
        Vec::<PathBuf>::new()
    );
}
