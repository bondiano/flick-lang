use super::{FUEL, run};

#[test]
fn a_local_block_threads_an_older_mutable_scalar() {
    let modules = run::compile_source(
        r"module App.Main exposing (main)

import Host
import Platform
type alias Counter = { mut n : Int }
make : Int ->{mut s} Local s Counter
let make n = { n = n }
answer : Unit -> Int
let answer () =
  let mut result = 0
  mut {
    let c = make 42
    result = c.n
  }
  result
main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show (answer ()))
",
    )
    .expect("scalar assignment can cross the block boundary");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(errors.is_empty(), "{errors:?}");
    let main = run::main_of(&modules).expect("main");
    let result = run::run_main(&program, &main, FUEL);
    assert_eq!(result.stdout, "42\n", "{:?}", result.outcome);
}
