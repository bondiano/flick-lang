//! A program built after an edit does what its new text says, and its files
//! are those of a build that knew nothing of the text before.

use crate::common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use common::project;

use crate::module_store::APP;
use crate::package_cache::files;

fn flick(root: &Path, cache: &str, args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(root.join("app"))
        .env("XDG_CACHE_HOME", root.join(cache))
        .env("NO_COLOR", "1")
        .output()
        .expect("flick runs");
    assert!(out.status.success(), "{args:?}: {out:?}");
    String::from_utf8(out.stdout).expect("UTF-8")
}

/// What a release build for js leaves, with the caches of `cache`.
fn built(root: &Path, cache: &str) -> Vec<(PathBuf, Vec<u8>)> {
    let app = root.join("app");
    let _ = fs::remove_dir_all(app.join("dist"));
    flick(
        root,
        cache,
        &["build", "--profile", "release", "--target", "js"],
    );
    files(&app.join("dist"))
}

/// What the program prints now, once its build is found to be a clean one.
fn runs_as_clean(root: &Path) -> String {
    let (kept, clean) = (built(root, "cache"), built(root, "clean"));
    fs::remove_dir_all(root.join("clean")).expect("the clean cache goes");
    assert!(!clean.is_empty());
    let differ: Vec<_> = (clean.iter().filter(|file| !kept.contains(file)))
        .map(|(path, _)| path)
        .collect();
    assert!(differ.is_empty() && kept.len() == clean.len(), "{differ:?}");
    flick(root, "cache", &["run", "--target", "vm"])
}

/// An optimized build puts the body of a method into the code that calls it,
/// although what that code was checked against is the same.
#[test]
fn a_release_build_after_an_edit_of_a_method_has_its_new_body() {
    let class = "module App.Class exposing (Sized(..))\n\nclass Sized a =\n  size : a -> Int\n\ninstance Sized Int =\n  size : Int -> Int\n  let size n = n + 1\n";
    let main = "module App.Main exposing (main)

import App.Class exposing (Sized(..))
import Host
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show (size (3 : Int)))
";
    let root = project(
        "programs-method",
        &[
            ("app/flick.toml", APP),
            ("app/src/App/Class.fl", class),
            ("app/src/App/Main.fl", main),
        ],
    );
    assert_eq!(runs_as_clean(&root), "4\n");
    let edited = class.replace("n + 1", "n + 40");
    fs::write(root.join("app/src/App/Class.fl"), edited).expect("write");
    assert_eq!(runs_as_clean(&root), "43\n");
}

/// Two applications of a module are one text and two states.
#[test]
fn applications_of_a_module_keep_their_states_apart_after_an_edit() {
    let contracts = "module App.Contracts exposing (Start, Counter)

type module Start =
  start : Int

type module Counter =
  service Cell =
    next : Unit ->{State} Int
  next : Unit ->{Cell, State} Int
  layer : Layer {State} none {Cell}
";
    let make = "module App.Make(K : App.Contracts.Start) : App.Contracts.Counter

import Ref

service Cell =
  next : Unit ->{State} Int

next : Unit ->{Cell, State} Int
let next () = Cell.next ()

layer : Layer {State} none {Cell}
let layer =
  Layer.effect
    Cell
    (task {
      let cell = Ref.make K.start
      { next = fun () -> Ref.modify cell (fun n -> (n, n + 1)) }
    })
";
    let main = "module App.Main exposing (main)

import App.Counters.One as One
import App.Counters.Two as Two
import Host
import Platform

main : Unit ->{State, Host.Console; AppError} Unit
let main () =
  let seen =
    provide One.layer, Two.layer {
      let first = One.next ()
      let second = One.next ()
      let other = Two.next ()
      [first, second, other, One.next (), Two.next ()]
    }
  Platform.stdout_line (show seen)
";
    let root = project(
        "programs-applications",
        &[
            ("app/flick.toml", APP),
            (
                "app/src/App/Argument.fl",
                "module App.Argument exposing (start)\n\nstart : Int\nlet start = 10\n",
            ),
            ("app/src/App/Contracts.fl", contracts),
            (
                "app/src/App/Counters.fl",
                "module App.Counters exposing (One, Two)\n\nmodule One = App.Make(App.Argument)\n\nmodule Two = App.Make(App.Argument)\n",
            ),
            ("app/src/App/Main.fl", main),
            ("app/src/App/Make.fl", make),
        ],
    );
    assert_eq!(runs_as_clean(&root), "[10, 11, 10, 12, 11]\n");
    let edited = make.replace("n + 1", "n + 2");
    fs::write(root.join("app/src/App/Make.fl"), edited).expect("write");
    assert_eq!(runs_as_clean(&root), "[10, 12, 10, 14, 12]\n");
}
