//! Calls of another module that name a case, in release builds: what may be
//! copied, what stays a call, and what the copies may not take from others.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::spec_command::{LIB, PACKAGES};
use crate::common::{flick_in, project};

/// `f2` is a partial call in `Main` without its last argument, and its body
/// names a function that `Lib` keeps to itself.
const BOXED: &str = "module Boxed exposing (Bx(..), f2, pick, small)

type Bx = Bx { run : Int -> Int -> Int; size : Int }

small : Int -> Int -> Int
let small a b = a * 2 + b

pick : Option Int -> Int -> Int
let pick op y =
  match op with
  | Some n -> n
  | None ->
    if y > 4 then y * 9 - 13 * y + y * y
    else y * 5 - y * 17 + y * y * y - 8 + y * y * y * 2 - y * 31

f1 : Int -> Int -> Int
let f1 y x = pick (Some (pick (Some (pick (Some x) y)) y)) y + y

f2 : Bx -> Int -> Int
let f2 (Bx b) y = f1 y 5 + f1 (y + 1) 7 + b.run y 2

f3 : Int -> Int -> Int
let f3 y x =
  match (y, x) with
  | (a, 3) -> a * 7
  | (4, b) -> b * 9
  | (a, b) -> a * b + 1
";

/// Each call names a case of the other.
const SIDES: &str = "module Sides exposing (Side(..), left, right)

type Side = | L | R

left : Side -> Int -> Int
let left side n =
  match side with
  | L -> if n <= 0 then 1 else right R (n - 1) + 1
  | R -> if n <= 0 then 2 else right L (n - 2) + 2

right : Side -> Int -> Int
let right side n =
  match side with
  | L -> if n <= 0 then 3 else left R (n - 1) * 2
  | R -> if n <= 0 then 4 else left L (n - 3) * 3
";

const HINTED: &str = "module Hinted exposing (Msg(..), hinted, update)

type Msg = | M0 Int | M1 Int | M2 Int | M3 Int

update : Int -> Msg -> Int
let update n msg =
  match msg with
  | M0 k -> if k > 0 then n * 2 + k * 2 - n * n else k * 3 + n - 2 * n * k + 1
  | M1 k -> if k > 1 then n * 3 + k * 3 - n * n else k * 4 + n - 3 * n * k + 1
  | M2 k -> if k > 2 then n * 4 + k * 4 - n * n else k * 5 + n - 4 * n * k + 1
  | M3 k -> if k > 3 then n * 5 + k * 5 - n * n else k * 6 + n - 5 * n * k + 1

@inline always
hinted : Int -> Int -> Int
let hinted a b = if a > b then a * 2 + b - 1 else b * 3 - a + 7
";

const MAIN: &str = "module Main exposing (main)

import Boxed exposing (Bx(..))
import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  for i <- [1, 2, 3, 7] do {
    Platform.stdout_line (show (Boxed.f2 (Bx { run = Boxed.small; size = 2 }) i))
  }
";

const START: &str = "module Start exposing (a, b)

import Sides exposing (Side(..))

a : Int -> Int
let a n = Sides.left L (n + 1)

b : Int -> Int
let b n = Sides.right R (n + 1)
";

fn release(dir: &Path, target: &str) {
    let out = flick_in(dir, &["build", "--target", target, "--profile", "release"]);
    assert!(out.status.success(), "{target}: {out:?}");
}

fn printed(command: &mut Command) -> String {
    let out = command.output().expect("the program runs");
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).expect("text")
}

/// A project with `Boxed`, whose private function is small after the optimizer
/// has seen it, and one where it is large. With what each of them prints.
fn boxed(test: &str) -> [(PathBuf, &'static str); 2] {
    let large = BOXED.replace("f1 y 5 + f1 (y + 1) 7", "f3 y 5");
    let app = LIB.replace("kind = \"lib\"", "kind = \"app\"\nentry = \"Main\"");
    let of = |name: &str, boxed: &str| {
        let manifest = format!("{app}{PACKAGES}[tools]\n\"flick/go\" = [\"go\"]\n");
        project(
            &format!("known-case-{test}-{name}"),
            &[
                ("flick.toml", &manifest),
                ("src/Boxed.fl", boxed),
                ("src/Main.fl", MAIN),
            ],
        )
    };
    [
        (of("small", BOXED), "19\n23\n27\n43\n"),
        (of("large", &large), "10\n17\n24\n52\n"),
    ]
}

#[test]
fn a_copy_names_only_what_its_module_exports() {
    for (dir, _) in boxed("names") {
        release(&dir, "js");
        let main = fs::read_to_string(dir.join("dist/Main.js")).expect("the module");
        for private in ["$m_Boxed.f1", "$m_Boxed.f3"] {
            assert!(!main.contains(private), "{main}");
        }
    }
}

#[test]
#[ignore = "needs Node and Go"]
fn a_program_with_a_copy_runs() {
    for (dir, lines) in boxed("runs") {
        release(&dir, "js");
        let node = printed(Command::new("node").arg(dir.join("dist/flick-main.js")));
        assert_eq!(node, lines);
        release(&dir, "go");
        assert_eq!(
            printed(&mut Command::new(dir.join("dist/flick-main"))),
            lines
        );
    }
}

#[test]
fn a_call_that_comes_back_to_itself_and_a_hint_are_kept() {
    let many: Vec<String> = (0..50)
        .map(|n| {
            format!(
                "\nu{n} : Int -> Int -> Int\nlet u{n} a b = Hinted.update (a + {n}) (M{} b) * 2\n",
                n % 4
            )
        })
        .collect();
    let many = format!(
        "module Many exposing (..)\n\nimport Hinted exposing (Msg(..))\n{}
last : Int -> Int -> Int\nlet last a b = Hinted.hinted (a * 3) b + Hinted.hinted b (a * 5)\n",
        many.concat()
    );
    let dir = project(
        "known-case-limits",
        &[
            ("flick.toml", &format!("{LIB}{PACKAGES}")),
            ("src/Hinted.fl", HINTED),
            ("src/Many.fl", &many),
            ("src/Sides.fl", SIDES),
            ("src/Start.fl", START),
        ],
    );
    release(&dir, "js");
    let text = |name: &str| fs::read_to_string(dir.join("dist").join(name)).expect("the module");
    let start = text("Start.js");
    assert!(start.contains("$m_Sides.left$2("), "{start}");
    assert!(start.contains("$m_Sides.right$2("), "{start}");
    let many = text("Many.js");
    assert!(!many.contains("Hinted.hinted"), "{many}");
    // some of the calls are expanded too
    assert!(many.matches("Hinted.update$2(").count() < 40, "{many}");
}
