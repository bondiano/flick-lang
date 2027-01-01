//! The program a backend gets is made from the modules' stored IR, and is
//! the one their sources give.

use std::env::consts::EXE_SUFFIX;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::common::{OBJECTS, module_cache_files, project};
use super::go::APP;
use super::{Files, build_with, differing};

/// Functions that call each other, over a type of itself.
const GROUP: &str = "module App.Group exposing (Tree(..), even, odd, total)

type Tree = Leaf Int | Node (List Tree)

even : Int -> Bool
let even n = if n == 0 then true else odd (n - 1)

odd : Int -> Bool
let odd n = if n == 0 then false else even (n - 1)

total : Tree -> Int
let total tree =
  match tree with
  | Leaf n -> n
  | Node trees -> totals trees

totals : List Tree -> Int
let totals trees =
  match trees with
  | [] -> 0
  | [first, ...rest] -> total first + totals rest
";

/// An instance made from another one.
const SHOWN: &str = "module App.Shown exposing (Named, name)

class Named a =
  name : a -> String

instance Named Int =
  let name n = \"int \\{n}\"

instance Named Bool =
  let name b = if b then \"yes\" else \"no\"

instance Named a => Named (List a) =
  let name items = names items

names : Named a => List a -> String
let names items =
  match items with
  | [] -> \".\"
  | [first, ...rest] -> name first ++ \", \" ++ names rest
";

/// Values computed when the module loads, each from one that comes later.
const TABLE: &str = "module App.Table exposing (seen, doubled)

import App.Group exposing (Tree(..), total)

doubled : Int
let doubled = seen * 2

seen : Int
let seen = total (Node [Leaf 1, Node [Leaf 2, Leaf 3]])
";

const MAIN: &str = "module App.Main exposing (main)

import App.Group
import App.Shown
import App.Table
import Host
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (App.Shown.name [App.Group.even 10, App.Group.odd 10])
  Platform.stdout_line (App.Shown.name [[App.Table.seen], [App.Table.doubled]])
";

const PRINTED: &str = "yes, no, .\nint 6, ., int 12, ., .\n";

/// The same object of another version of its format: `[domain, schema,
/// payload]`, where the domain is a text of less than 24 bytes.
fn of_another_format(path: &Path) {
    let mut bytes = fs::read(path).expect("an object");
    let domain = bytes[1].checked_sub(0x60).filter(|length| *length < 24);
    let schema = 2 + usize::from(domain.expect("a short text"));
    assert_eq!((bytes[0], bytes[schema]), (0x83, 1), "{}", path.display());
    bytes[schema] += 1;
    fs::write(path, bytes).expect("write");
}

/// Builds the program from its sources, from the store, and from a store
/// that lost its objects or has them in another format.
fn from_the_store(target: &str, ran: impl Fn(&Path) -> Command) {
    let root = project(
        &format!("emission-units-stored-{target}"),
        &[
            ("app/flick.toml", APP),
            ("app/src/App/Group.fl", GROUP),
            ("app/src/App/Shown.fl", SHOWN),
            ("app/src/App/Table.fl", TABLE),
            ("app/src/App/Main.fl", MAIN),
        ],
    );
    let build = || -> (Files, u64) {
        // the project's record of its last builds would answer
        for name in [".flick", "dist"] {
            let _ = fs::remove_dir_all(root.join("app").join(name));
        }
        // the whole program, and the program itself among the files
        let (files, counts) = build_with(&root, "cache", &["--target", target, "--emit-ir"]);
        assert_eq!(counts["generations"], 1);
        let out = ran(&root.join("app/dist")).output().expect("it runs");
        assert_eq!(String::from_utf8_lossy(&out.stdout), PRINTED, "{out:?}");
        (files, counts["modules stored"])
    };
    let (sources, stored) = build();
    assert!(sources.keys().any(|path| path.ends_with("program.ir.json")));
    assert_eq!(stored, 0);
    let same = |what: &str, taken: u64| {
        let (files, stored) = build();
        assert_eq!(stored, taken, "{what}");
        let other = differing(&files, &sources);
        assert_eq!(other, Vec::<PathBuf>::new(), "{what}");
    };
    same("the store", 4);
    let objects = || module_cache_files(&root.join("cache"), OBJECTS);
    for object in objects() {
        fs::remove_file(object).expect("remove");
    }
    same("no object", 0);
    same("the objects saved again", 4);
    for object in objects() {
        of_another_format(&object);
    }
    same("another format", 0);
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn js_gets_the_program_of_the_sources_from_the_store() {
    from_the_store("js", |dist| {
        let mut node = Command::new("node");
        node.arg(dist.join("flick-main.js"));
        node
    });
}

#[test]
#[ignore = "needs Go"]
fn go_gets_the_program_of_the_sources_from_the_store() {
    from_the_store("go", |dist| {
        Command::new(dist.join(format!("flick-main{EXE_SUFFIX}")))
    });
}
