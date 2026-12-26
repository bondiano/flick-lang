//! Regions over the heap make class dictionaries, take methods out of them, and
//! out of the dictionaries of superclasses, which getters make.

use flick_core::ir::memory::Name;
use flick_vm::engine::native;
use flick_vm::reference::Heap;

use super::heap_objects::{is_in_place, run_program};
use super::native_regions_support::lower_source;

const SRC: &str = r#"
module Regions.Dictionaries exposing (nested, above, passed, held, known)

import Host

class Size a =
  size : a -> Int
  grown : a -> a

class Size a => Weigh a =
  weigh : a -> Int -> Int

instance Size Int =
  let size n = n % 1000
  let grown n = n + 1

instance Weigh Int =
  let weigh n unit = n * unit

instance (Size a, Size b) => Size (a, b) =
  let size (a, b) = size a * 3 + size b
  let grown (a, b) = (grown a, grown b)

instance (Weigh a, Weigh b) => Weigh (a, b) =
  let weigh (a, b) unit = weigh a unit - weigh b (unit + 1)

type Box a = Box a Int

instance Size a => Size (Box a) =
  let size (Box a n) = size a * 2 + n
  let grown (Box a n) = Box (grown a) (n + 1)

instance Weigh a => Weigh (Box a) =
  let weigh (Box a n) unit = weigh a (unit + n) - n

// each level needs the dictionary of a larger type, so none is known before
type Nest a = Flat a | Deep (Nest (Box a))

nest : forall a. Int -> a -> Nest a
let rec nest depth value =
  if depth <= 0 then Flat value else Deep (nest (depth - 1) (Box value depth))

size_of : forall a. Size a => Nest a -> Int
let rec size_of items =
  match items with
  | Flat value -> size (grown value)
  | Deep inner -> size_of inner + 1

weight_of : forall a. Weigh a => Nest a -> Int -> Int
let rec weight_of items unit =
  match items with
  | Flat value -> weigh value unit + size value
  | Deep inner -> weight_of inner (unit + 1) + unit

grown_in : Weigh a => Int -> a -> a
let rec grown_in turns value =
  if turns <= 0 then value else grown_in (turns - 1) (grown value)

sizer : Weigh a => Int -> a -> a -> Int
let rec sizer turns value =
  if turns > 0 then sizer (turns - 1) value
  else fun other -> size other * 10 + weigh value 2

nested : Int ->{IO} (Int, Int)
let nested n =
  let items = nest (n % 5) n
  Host.raw_stdout_line "run"
  (size_of items, size_of (nest 3 n))

above : Int ->{IO} (Int, Int)
let above n =
  let items = nest (n % 5) n
  Host.raw_stdout_line "run"
  (weight_of items 2, weight_of (nest 2 (n, n + 1)) n)

passed : Int ->{IO} ((Int, Int), ((Int, Int), Int))
let passed n =
  Host.raw_stdout_line "run"
  (grown_in n (n, 2), grown_in 3 ((n, n), n))

held : Int ->{IO} (Int, Int)
let held n =
  Host.raw_stdout_line "run"
  let one = sizer 2 (n, 5)
  (one (3, n), one (n, n))

// the pool has the dictionary of this type
level : Int -> Int
let level n = weight_of (nest 1 ((n, 1), (2, n))) 3

known : Int ->{IO} Int
let known n =
  Host.raw_stdout_line "run"
  let one = level n
  one + level (n + 1)
"#;

#[test]
fn dictionaries_are_made_and_read_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let module = "Regions.Dictionaries";
    let functions = ["nested", "above", "passed", "held", "known"];
    let program = lower_source(SRC, &functions.map(|function| Name::new(module, function)));
    for function in functions {
        for n in 1..=4 {
            let counters = run_program(&program, module, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}
