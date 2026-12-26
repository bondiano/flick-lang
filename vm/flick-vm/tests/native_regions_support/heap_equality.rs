//! Regions over the heap compare values of any type.

use flick_core::ir::memory::Name;
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::reference::Heap;

use super::heap_objects::{Case, is_in_place, run_program};
use super::native_regions_support::lower_source;

const SRC: &str = r#"
module Regions.Equality exposing (values, long_chains)

import Float
import Host
import Int
import List

type Shape = Dot | Line Int | Box { w : Int; label : String } | Many (List Shape)

type Chain = End | Link Int Chain

shape : Int -> Shape
let rec shape n =
  match n % 6 with
  | 0 -> Dot
  | 1 -> Line (n / 6)
  | 2 -> Box { w = n / 6; label = "b" ++ Int.to_string (n % 4) }
  | 3 -> Many []
  | 4 -> Many [shape (n / 2), Dot]
  | _ -> Many (List.drop 1 [Dot, shape (n / 2), Dot])

float : Int -> Float
let float n = match n % 4 with
  | 0 -> 0.0
  | 1 -> -0.0
  | 2 -> Float.nan
  | _ -> 1.5

answers : Int -> Int -> List Bool -> List Bool
let rec answers a b acc =
  if a <= 0 then acc
  else if b <= 0 then answers (a - 1) 13 acc
  else
    let same = shape a == shape b
    let wrapped = (Some (shape a), [a % 3], "x") != (Some (shape b), [b % 3], "x")
    let floats = [float a, 1.0] == [float b, 1.0]
    let records = { x = a % 2; y = [shape b] } == { x = b % 2; y = [shape a] }
    answers a (b - 1) (acc ++ [same, wrapped, floats, records])

chain : Int -> Chain -> Chain
let rec chain n rest = if n <= 0 then rest else chain (n - 1) (Link n rest)

values : Int ->{IO} (List Bool, Bool)
let values n =
  let given = [Line n, Dot, Box { w = n; label = "b" }]
  Host.raw_stdout_line "run"
  (answers (n * 4) 13 [], given == [Line n, Dot, Box { w = n; label = "b" }])

// longer than any stack of calls
compare : Int -> List Bool -> List Bool
let rec compare n acc =
  if n <= 0 then acc
  else
    let one = chain 50000 (Link n End)
    let other = chain 50000 (Link (n % 2) End)
    compare (n - 1) (acc ++ [one == other])

long_chains : Int ->{IO} List Bool
let long_chains n =
  Host.raw_stdout_line "run"
  compare n []
"#;

#[test]
fn values_are_compared_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let module = "Regions.Equality";
    let functions = ["values", "long_chains"];
    let program = lower_source(SRC, &functions.map(|function| Name::new(module, function)));
    for n in 1..=3 {
        let counters = run_program(&program, module, &mut Heap::new(), "values", n);
        assert!(is_in_place(&counters), "{n}: {counters:?}");
        // the interpreter has no stack for these
        let chains = Case::new(&program, module, "long_chains", n);
        let counters = chains.run(&mut Heap::new(), RegionBailoutHook::None);
        assert!(is_in_place(&counters), "{n}: {counters:?}");
    }
}
