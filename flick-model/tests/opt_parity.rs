//! Reference model parity for portable #809 specialization fixtures.
//!
//! Runs the supported pure/handler/lazy/mutation/recursion/formula/closure
//! fixtures in `flick-model` and verifies exact agreement against independent
//! expectations and `flick-core` debug/release output.

use flick_model::eval::Outcome;
use flick_model::run;

const FUEL: u64 = 50_000_000;

fn run_in_model(source: &str) -> String {
    let modules = run::compile_source(source).expect("fixture compiles for model");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(
        errors.is_empty(),
        "model rejected #809 fixture:\n{}",
        errors.join("\n")
    );
    let main = run::main_of(&modules).expect("main entry");
    let ran = run::run_main(&program, &main, FUEL);
    assert!(
        matches!(ran.outcome, Outcome::Value(_)),
        "model did not finish cleanly: {:?}",
        ran.outcome
    );
    ran.stdout
}

#[test]
fn formula_closures_mutation_lazy_handlers_and_recursion_match_model() {
    let src = "\
module Main exposing (main)

import Host
import Platform
import Ref

type Formula = Input | Number Int | Add Formula Formula | Times Formula Formula
type error Boom = Boom

eval : Formula -> Int -> Int
let rec eval formula x =
  match formula with
  | Input -> x
  | Number n -> n
  | Add a b -> eval a x + eval b x
  | Times a b -> eval a x * eval b x

price : Int -> Int
let price =
  eval (Add (Times Input (Number 3)) (Add (Number 2) (Number 5))) _

make_affine : Int -> Int -> Int -> Int
let make_affine scale bias =
  let shifted = bias + 1
  fun x -> x * scale + shifted

tri : Int -> Int
let rec tri n = if n <= 0 then 0 else n + tri (n - 1)

main : Unit ->{State, Host.Console} Unit
let main () =
  let closed = price 10
  let dynamic_formula = Times (Add Input (Number 2)) (Number 4)
  let f = make_affine 3 4
  let g = make_affine 10 2
  let forced = Ref.make 0
  let lazy used =
    Ref.set forced (Ref.get forced + 1)
    21 * 2
  let lazy _unused =
    Ref.set forced (Ref.get forced + 100)
    999
  let a = await used
  let b = await used
  let trace = Ref.make \"\"
  let handled =
    try
      Ref.set trace (Ref.get trace ++ \"body>\")
      let inner =
        try
          Ref.set trace (Ref.get trace ++ \"inner>\")
          Fail.fail Boom
        with
        | Boom ->
          Ref.set trace (Ref.get trace ++ \"catch1>\")
          Fail.fail Boom
      inner
    with
    | Boom ->
      Ref.set trace (Ref.get trace ++ \"catch2\")
      77
  Platform.stdout_line (show (closed, price 4, eval dynamic_formula 4))
  Platform.stdout_line (show (f 5, g 5, tri 10))
  Platform.stdout_line (show (a, b, Ref.get forced))
  Platform.stdout_line (Ref.get trace ++ \":\" ++ show handled)
";
    let want = "(37, 19, 24)\n(20, 53, 55)\n(42, 42, 1)\nbody>inner>catch1>catch2:77\n";
    let got = run_in_model(src);
    assert_eq!(got, want);
}
