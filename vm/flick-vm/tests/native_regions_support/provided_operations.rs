//! Operations that a layer answers in one place and an arm in another.

use flick_core::ir::memory::Name;
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::Value;

use super::native_regions_support::{
    lower_source, run_native_prepared_rendered, run_reference_rendered,
};

const SRC: &str = r#"
module Regions.Provided exposing (units, numbers, left)

import Host
import Layer

effect Ask =
  ask : Unit -> Int

effect Scale =
  scale : Int -> Int

type error Missing = Missing

provided : Int -> Int
let provided n = Layer.run (Layer.succeed Ask { ask = fun () -> n }) (fun () -> Ask.ask () + Ask.ask ())

scaled : Int -> Int
let scaled n = Layer.run (Layer.succeed Scale { scale = (* n) }) (fun () -> Scale.scale 3)

units : Int ->{IO} (Int, Int)
let units n =
  Host.raw_stdout_line "run"
  let handled = try Ask.ask () with
    | Ask.ask () -> 20
  (provided n + provided 1, handled)

numbers : Int ->{IO} (Int, Int)
let numbers n =
  Host.raw_stdout_line "run"
  let handled = try Scale.scale n with
    | Scale.scale x -> x * 2 + 1
  (scaled n + scaled 2, handled)

// a loop left through the handler of the operation, inside of another `try`
left : Int ->{IO} (Int, Int, Int)
let left n =
  Host.raw_stdout_line "run"
  let mut value = 0
  let mut turns = 0
  let found =
    try
      'outer: loop {
        turns += 1
        for x <- [1, 2, 3] do {
          try
            value = provided x + Ask.ask ()
            if turns < n then continue 'outer
            if x == 2 then break 'outer value
          with
          | Ask.ask () -> 20
        }
        if turns > 100 then Fail.fail Missing
      }
    with
    | Missing -> 0
  (found, value, turns)
"#;

#[test]
fn an_operation_of_a_layer_leaves_nothing_where_an_arm_also_answers_it() {
    const FUEL: u64 = 1_000_000;
    let names = ["units", "numbers", "left"].map(|name| Name::new("Regions.Provided", name));
    let program = lower_source(SRC, &names);
    for entry in &names {
        let args = || vec![Value::Int(4)];
        let expected = run_reference_rendered(&program, entry, args(), FUEL);
        let prepared = native::prepare(&program, entry).expect("prepare");
        for hook in [
            RegionBailoutHook::None,
            RegionBailoutHook::ForceBeforeCall(RegionBailoutKind::Guard),
        ] {
            let (value, out, _) = run_native_prepared_rendered(&prepared, args(), FUEL, hook);
            assert_eq!((value, out), expected, "{} {hook:?}", entry.name);
        }
    }
}
