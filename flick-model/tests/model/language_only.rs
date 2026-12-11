//! A program of the language alone, with every implicit package empty, as a
//! project without dependencies sees it: its ranges, `for` loops and lazy
//! and strict comprehensions translate through the language package's hooks
//! and give in the model what they give on the VM.

use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::types::{self, ImplicitPackage};
use flick_model::eval::Outcome;
use flick_model::run;
use flick_model::syntax::{Lit, Term};
use flick_vm::reference::{Heap, ProgramOutcome};

const PROGRAM: &str = r"module Main exposing (main)

evens : List Int -> List Int
let evens xs = [for x <- xs if x % 2 == 0 yield x * 10]

pairs : Seq (Int, Int)
let pairs = for {
  a <- 1..3
  b <- a..<3
} yield (a, b)

present : List (Option Int) -> Seq Int
let present options = for { Some x <- options } yield x

total : Seq Int -> Int
let total xs =
  let mut sum = 0
  for x <- xs do sum = sum + x
  sum

main : Unit -> String
let main () =
  show (evens [1..6], [for p <- pairs yield p], [for x <- present [Some 1, None, Some 3] yield x], total (2..<5))
";

const SHOWN: &str = "([20, 40, 60], [(1, 1), (1, 2), (2, 2)], [1, 3], 9)";

/// This thread's world: the language package and implicit packages without
/// modules.
fn without_packages() {
    let empty = (IMPLICIT_PACKAGES.iter())
        .map(|name| ImplicitPackage {
            name: (*name).to_owned(),
            ..ImplicitPackage::default()
        })
        .collect();
    types::enter_packages(empty).expect("a world without packages");
    assert_eq!(types::implicit_package_of("Seq"), None, "no `std` here");
}

#[test]
fn ranges_and_comprehensions_run_without_std() {
    without_packages();
    let modules = run::compile_source(PROGRAM).expect("the language alone compiles it");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(errors.is_empty(), "the model rejects it: {errors:?}");
    let main = run::main_of(&modules).expect("main");
    let ran = run::run_main(&program, &main, 1_000_000);
    let Outcome::Value(Term::Lit(Lit::String(model))) = &ran.outcome else {
        panic!("the model gives {:?}", ran.outcome);
    };
    assert_eq!(&**model, SHOWN);

    let counted = run::counted_main(&modules, &main, false).expect("the VM program");
    let mut heap = Heap::new();
    let report = counted.execute(&mut heap, 1_000_000);
    let ProgramOutcome::Returned(value) = report.outcome else {
        panic!("the VM gives {:?}", report.outcome);
    };
    assert_eq!(heap.string(&value), Ok(SHOWN));
    heap.drop_value(value).expect("drop the result");
    heap.finish().expect("no live objects");
}
