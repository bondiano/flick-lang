//! Regions that make objects in the VM heap give what the Reference gives, copy
//! nothing, and leave no object behind.
//!
//! The entries print a line, which keeps them interpreted. In a debug build the
//! heap checks the count of every new object when a region returns.

use std::sync::LazyLock;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{
    self, ExecutionCounters, Prepared, RegionBailoutHook, RegionBailoutKind,
};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::render_value;

use super::native_regions_support::{lower_source, run_reference_rendered};

const SRC: &str = r#"
module Regions.Objects exposing (
  chains, long_chain, trees, records, updates, shared, closures, options, whole_list, globals, wide, big, mixed, any_value, often, replaced, too_deep, after_too_deep, unknown
)

import Host
import Int64
import List
import Option

type Chain a = End | Link a (Chain a)
type Tree = Leaf | Node Tree Int Tree

type alias Point = { x : Int; y : Int }

chain : Int -> Chain Int -> Chain Int
let rec chain n acc = if n <= 0 then acc else chain (n - 1) (Link n acc)

sum : Chain Int -> Int -> Int
let rec sum items acc =
  match items with
  | End -> acc
  | Link item rest -> sum rest (acc % 100003 + item)

reverse : Chain a -> Chain a -> Chain a
let rec reverse items acc =
  match items with
  | End -> acc
  | Link item rest -> reverse rest (Link item acc)

increment : Chain Int -> Chain Int
let rec increment items =
  match items with
  | End -> End
  | Link item rest -> Link (item + 1) (increment rest)

round_trip : Int -> Int
let round_trip n = sum (reverse (chain n End) End) 0

first_of : Int -> Int
let first_of n =
  match reverse (chain n End) End with
  | Link item _ -> item
  | End -> 0

grow : Int -> Tree
let rec grow depth =
  if depth <= 0 then Leaf else Node (grow (depth - 1)) depth (grow (depth - 2))

mirror : Tree -> Tree
let rec mirror tree =
  match tree with
  | Leaf -> Leaf
  | Node left n right -> Node (mirror right) (n * 2) (mirror left)

weight : Tree -> Int
let rec weight tree =
  match tree with
  | Leaf -> 1
  | Node left n right -> weight left * 2 + weight right + n

swapped : Int -> Point -> Point
let rec swapped turns p =
  if turns <= 0 then p else swapped (turns - 1) { x = p.y + 1; y = p.x }

moved : Int -> Point -> Point
let rec moved turns p =
  if turns <= 0 then p else moved (turns - 1) { ...p; x = p.x + turns }

both : Int -> Point -> (Point, Point, Point)
let both n p =
  let q = moved n p
  let r = { ...q; y = 100 }
  (p, q, r)

composed : Int -> (Int -> Int) -> Int -> Int
let rec composed turns f =
  if turns <= 0 then f else composed (turns - 1) (fun m -> f (m + turns) % 1009)

adder : Int -> Point -> Int -> Int
let adder n p = fun m -> m * p.x + n

nth : Int -> List a -> Option a
let rec nth at items =
  if at > 100 then nth (at - 1) items else List.get at items

picked : Int -> List Point -> Int -> Int
let rec picked at items acc =
  if at < 0 then
    acc
  else
    match List.get at items with
    | Some p -> picked (at - 1) items (acc * 3 + p.x)
    | None -> picked (at - 1) items (acc + 1)

table : { a : Point; b : Chain Int }
let table = { a = { x = 3; y = 4 }; b = chain 5 End }

from_table : Int -> Int -> Int
let rec from_table turns n =
  if turns <= 0 then
    n + table.a.x + sum table.b 0
  else
    from_table (turns - 1) (n + table.a.y)

wide_record : Int -> { a1 : Int; a2 : Int; a3 : Int; a4 : Int; a5 : Int; a6 : Int; a7 : Int; a8 : Int; a9 : Int; b1 : Int; b2 : Int; b3 : Int; b4 : Int; b5 : Int; b6 : Int; b7 : Int; b8 : Point }
let wide_record n =
  { a1 = 1; a2 = 2; a3 = 3; a4 = 4; a5 = 5; a6 = 6; a7 = 7; a8 = 8; a9 = 9; b1 = 1; b2 = 2; b3 = 3; b4 = 4; b5 = 5; b6 = 6; b7 = n; b8 = { x = n; y = 1 } }

wide_sum : Int -> Int -> Int
let rec wide_sum turns acc =
  if turns <= 0 then
    acc
  else
    let r = wide_record turns
    let s = { ...r; a1 = acc }
    wide_sum (turns - 1) (s.a1 % 1000 + r.b7 + s.b8.x)

kept_wide : Int -> Chain Point -> Chain Point
let rec kept_wide turns acc =
  if turns <= 0 then
    acc
  else
    kept_wide (turns - 1) (Link (wide_record turns).b8 acc)

pair : Int -> a -> (a, Int, a)
let rec pair turns value =
  if turns <= 0 then (value, turns, value) else pair (turns - 1) value

// allocates before each call that is not in tail position
deep : Int -> Chain Int -> Int
let rec deep n acc =
  if n <= 0 then
    sum acc 0
  else
    let p = { x = n; y = 1 }
    let below = deep (n - 1) (Link n End)
    below % 1000 + p.x + sum acc 0

chains : Int ->{IO} (Chain Int, Int, Chain Int)
let chains n =
  Host.raw_stdout_line "run"
  let items = chain n End
  (reverse items End, round_trip n, increment items)

long_chain : Int ->{IO} (Int, Int, Int)
let long_chain n =
  Host.raw_stdout_line "run"
  let items = chain (n * 5000) End
  let total = sum items 0
  (total, round_trip (n * 4000), first_of (n * 6000))

trees : Int ->{IO} (Tree, Int, Int)
let trees n =
  Host.raw_stdout_line "run"
  let tree = grow (n + 3)
  (mirror tree, weight tree, weight (mirror (mirror tree)))

records : Int ->{IO} (Point, Point)
let records n =
  let p = { x = n; y = 2 }
  Host.raw_stdout_line "run"
  (swapped 7 p, p)

updates : Int ->{IO} (Point, Point)
let updates n =
  let p = { x = n; y = 2 }
  Host.raw_stdout_line "run"
  (moved 9 p, p)

shared : Int ->{IO} (Point, Point, Point)
let shared n =
  let p = { x = n; y = 2 }
  Host.raw_stdout_line "run"
  let (a, b, _) = both 4 p
  let (_, _, c) = both 5 p
  (a, b, c)

closures : Int ->{IO} (Int, Int, Int)
let closures n =
  Host.raw_stdout_line "run"
  let f = composed 6 (fun m -> m * 3 + n)
  let g = adder n { x = n; y = 1 }
  (f 1, f 2, g 5 + g 6)

options : Int ->{IO} (Option Point, Option Point, Option Int, Int)
let options n =
  let items = [{ x = n; y = 1 }, { x = 2; y = 2 }, { x = 3; y = 3 }]
  Host.raw_stdout_line "run"
  (nth 101 items, nth 1 items, nth (0 - 1) [1, 2], picked 4 items 0)

whole_list : Int ->{IO} (Option (List Int), Int)
let whole_list n =
  let items = [[n], [1, 2], []]
  Host.raw_stdout_line "run"
  (nth 1 items, Option.with_default 0 (nth 0 (Option.with_default [] (nth 0 items))))

globals : Int ->{IO} (Int, Int, Int)
let globals n =
  Host.raw_stdout_line "run"
  let first = from_table 3 n
  (first, from_table 4 n, table.a.y)

wide : Int ->{IO} (Int, Chain Point)
let wide n =
  Host.raw_stdout_line "run"
  (wide_sum (n * 20) 0, kept_wide 3 End)

big : Int ->{IO} (Int, Int)
let big n =
  Host.raw_stdout_line "run"
  let items = chain (n * 30000) End
  (sum items 0, sum (increment (chain 300 End)) 0)

mixed : Int ->{IO} (Tree, Chain Int, Int)
let mixed n =
  Host.raw_stdout_line "run"
  let rounds = go_round 40 n (grow 6) (chain 20 End)
  (mirror (grow 3), reverse (chain 4 End) End, rounds)

go_round : Int -> Int -> Tree -> Chain Int ->{IO} Int
let rec go_round turns acc tree items =
  if turns <= 0 then
    acc
  else
    go_round (turns - 1) ((acc + weight tree + sum items 0) % 100003) (mirror tree) (reverse items (Link turns End))

any_value : Int ->{IO} ((Int64, Int, Int64), (String, Int, String))
let any_value n =
  let wide = Int64.from_int n
  let text = show n
  Host.raw_stdout_line "run"
  (pair 3 wide, pair 3 text)

often : Int ->{IO} Int
let often n =
  Host.raw_stdout_line "run"
  repeat 3000 n { x = n; y = 1 }

repeat : Int -> Int -> Point ->{IO} Int
let rec repeat turns acc p =
  Host.raw_stdout_line "run"
  if turns <= 0 then
    acc
  else
    repeat (turns - 1) ((acc + p.x) % 100003) (swapped 9 p)

replaced : Int ->{IO} Int
let replaced n =
  Host.raw_stdout_line "run"
  replace 30 n End

replace : Int -> Int -> Chain Int ->{IO} Int
let rec replace turns n items =
  Host.raw_stdout_line "run"
  if turns <= 0 then
    sum items 0
  else
    replace (turns - 1) n (chain (n + sum items 0 % 2) End)

too_deep : Int ->{IO} Int
let too_deep n =
  Host.raw_stdout_line "run"
  deep (n * 3000) End

after_too_deep : Int ->{IO} (Chain Int, Int, Chain Int)
let after_too_deep n =
  Host.raw_stdout_line "run"
  let freed = sum (increment (chain 50 End)) 0
  let below = deep (n * 3000) End
  (chain 5 End, freed + below, reverse (chain 5 End) End)

planted : Tree
let planted = grow 9

many : Int -> (Int -> Int) -> Int -> Int
let rec many turns f n =
  if turns <= 0 then n else many (turns - 1) f (f n)

// no region can tell from its own code that it reads `planted`
unknown : Int ->{IO} (Int, Int, Int)
let unknown n =
  let f = if n % 2 == 0 then (+ 1) else fun m -> (weight planted + m) % 1009
  Host.raw_stdout_line "run"
  (many 2 f n, many 3 f n, many 4 f n)
"#;

const IN_PLACE: [&str; 13] = [
    "chains",
    "long_chain",
    "trees",
    "records",
    "updates",
    "shared",
    "closures",
    "options",
    "whole_list",
    "globals",
    "wide",
    "big",
    "mixed",
];

const FUEL: u64 = 50_000_000;

static PROGRAM: LazyLock<Program> = LazyLock::new(|| {
    let others = [
        "any_value",
        "often",
        "replaced",
        "too_deep",
        "after_too_deep",
        "unknown",
    ];
    let entries: Vec<_> = (IN_PLACE.iter().chain(&others))
        .map(|entry| Name::new("Regions.Objects", entry))
        .collect();
    lower_source(SRC, &entries)
});

/// Runs `function` on `n` in `heap` with native regions, checks it against the
/// Reference, and that it left nothing.
fn run_in(heap: &mut Heap, function: &str, n: i32) -> ExecutionCounters {
    run_program(&PROGRAM, "Regions.Objects", heap, function, n)
}

/// Like that for any program. First it runs with too little fuel for the calls,
/// which leaves them at many places for the interpreter to go on.
pub fn run_program(
    program: &Program,
    module: &str,
    heap: &mut Heap,
    function: &str,
    n: i32,
) -> ExecutionCounters {
    let case = Case::new(program, module, function, n);
    for fuel in [1, 2, 3, 5, 9, 20] {
        case.run(&mut Heap::new(), RegionBailoutHook::LimitFuel(fuel));
    }
    case.run(heap, RegionBailoutHook::None)
}

/// A function with its argument and what the Reference gives for it.
pub struct Case<'a> {
    function: &'a str,
    n: i32,
    prepared: Prepared,
    expected: (String, String),
}

impl<'a> Case<'a> {
    pub fn new(program: &Program, module: &str, function: &'a str, n: i32) -> Self {
        let entry = Name::new(module, function);
        Self {
            function,
            n,
            prepared: native::prepare(program, &entry).expect("prepare"),
            expected: run_reference_rendered(program, &entry, vec![Value::Int(n)], FUEL),
        }
    }

    pub fn run(&self, heap: &mut Heap, hook: RegionBailoutHook) -> ExecutionCounters {
        let run = native::execute_prepared_with_region_hook(
            heap,
            &self.prepared,
            vec![Value::Int(self.n)],
            FUEL,
            HostMode::Deterministic,
            hook,
        );
        let name = format!("{} {} {hook:?}", self.function, self.n);
        let ProgramOutcome::Returned(value) = run.report.outcome else {
            panic!("{name}: {:?}", run.report.outcome);
        };
        let rendered = render_value(heap, &value).expect("render");
        heap.drop_value(value).expect("drop");
        heap.finish().expect("no leaks");
        assert_eq!((rendered, run.report.stdout), self.expected, "{name}");
        assert_eq!(run.counters.left_objects, 0, "{name}");
        run.counters
    }
}

fn run(function: &str, n: i32) -> ExecutionCounters {
    run_in(&mut Heap::new(), function, n)
}

pub fn is_in_place(counters: &ExecutionCounters) -> bool {
    is_in_place_and_leaves(counters, 0)
}

/// Whether native code did everything but what comes after the `times` places where
/// it left for the interpreter to go on.
pub fn is_in_place_and_leaves(counters: &ExecutionCounters, times: u64) -> bool {
    let left = counters
        .region_bailouts_by_kind
        .get(&RegionBailoutKind::Left);
    counters.region_completed > 0
        && counters.region_completed + times == counters.region_calls
        && counters.region_bailouts == times
        && left.copied().unwrap_or(0) == times
}

#[test]
fn regions_make_objects_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in IN_PLACE {
        for n in [3, 1, 0, -2] {
            let counters = run(function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}

#[test]
fn any_value_can_be_put_into_an_object() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let counters = run("any_value", 3);
    assert!(is_in_place(&counters), "{counters:?}");
}

#[test]
fn the_vm_keeps_a_global_a_region_made() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let mut heap = Heap::new();
    let counters = run_in(&mut heap, "unknown", 3);
    assert_eq!(counters.region_completed, 3, "{counters:?}");
    // the tree has 88 nodes
    let made = heap.stats().allocations;
    assert!((88..176).contains(&made), "{made} objects");
}

// each call makes nine records, and only the last outlives it
#[test]
fn many_calls_do_not_make_the_heap_larger() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for limit in [None, Some(64 << 10)] {
        let mut heap = Heap::new();
        heap.set_byte_limit(limit);
        let counters = run_in(&mut heap, "often", 3);
        assert!(counters.region_completed >= 3000, "{counters:?}");
        assert!(counters.heap_words < 5000, "{limit:?}: {counters:?}");
    }
}

// each call makes a chain of 4-word links, and frees the one before
#[test]
fn a_call_uses_all_the_blocks_that_are_free() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let counters = run("replaced", 5000);
    assert!(counters.region_completed >= 28, "{counters:?}");
    assert!(counters.heap_words < 50_000, "{counters:?}");
}

/// `inside` makes and frees a record of `fields` fields in each turn of one
/// call, and each call of `between` one that the next call frees.
fn wide_records(fields: usize) -> Program {
    let list = |item: fn(usize) -> String| (0..fields).map(item).collect::<Vec<_>>().join("; ");
    let (types, values) = (
        list(|field| format!("f{field} : Int")),
        list(|field| format!("f{field} = n + {field}")),
    );
    let source = format!(
        r#"
module Regions.Wide exposing (inside, between)

import Host

type alias Wide = {{ {types} }}

fresh : Int -> Wide
let fresh n = {{ {values} }}

summed : Int -> Int -> Int
let rec summed turns acc =
  if turns <= 0 then
    acc
  else
    let r = fresh turns
    summed (turns - 1) ((acc + r.f1 + r.f9) % 1009)

renewed : Int -> Wide -> Wide
let rec renewed turns r =
  if turns <= 0 then r else renewed (turns - 1) {{ ...r; f0 = r.f1; f1 = r.f0 + 1 }}

inside : Int ->{{IO}} Int
let inside n =
  Host.raw_stdout_line "run"
  summed n 0

between : Int ->{{IO}} Int
let between n =
  Host.raw_stdout_line "run"
  repeat n (fresh n)

repeat : Int -> Wide ->{{IO}} Int
let rec repeat turns r =
  Host.raw_stdout_line "run"
  if turns <= 0 then
    r.f0
  else
    repeat (turns - 1) (renewed 9 r)
"#
    );
    let entry = |name| Name::new("Regions.Wide", name);
    lower_source(&source, &[entry("inside"), entry("between")])
}

// a record of n fields takes n + 2 words, which these sizes fill
#[test]
fn records_of_every_size_are_made_where_others_were() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for words in [16, 24, 32, 48, 64, 96, 128] {
        let program = wide_records(words - 2);
        for limit in [None, Some(64 << 10)] {
            let run = |function: &str| {
                let mut heap = Heap::new();
                heap.set_byte_limit(limit);
                run_program(&program, "Regions.Wide", &mut heap, function, 2000)
            };
            let counters = run("inside");
            assert!(is_in_place(&counters), "{words} {limit:?}: {counters:?}");
            let counters = run("between");
            assert!(counters.region_completed >= 2000, "{words}: {counters:?}");
            assert!(
                counters.heap_words < 8000,
                "{words} {limit:?}: {counters:?}"
            );
        }
    }
}

#[test]
fn a_region_that_gives_up_leaves_the_heap_as_it_was() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let mut heap = Heap::new();
    for function in ["too_deep", "after_too_deep", "after_too_deep"] {
        let counters = run_in(&mut heap, function, 3);
        assert!(
            counters.region_calls > counters.region_completed,
            "{function}: {counters:?}"
        );
    }
    assert!(is_in_place(&run_in(&mut heap, "mixed", 3)));
}

#[test]
fn a_limit_on_bytes_holds_for_regions() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let mut heap = Heap::new();
    heap.set_byte_limit(Some(64 << 10));
    for function in ["records", "mixed", "often"] {
        run_in(&mut heap, function, 3);
        assert!(!heap.is_byte_limit_exceeded(), "{function}");
        assert!(heap.peak_live_bytes() <= 64 << 10, "{function}");
    }
}

#[test]
fn a_region_that_needs_more_than_the_limit_reaches_it() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let entry = Name::new("Regions.Objects", "long_chain");
    let prepared = native::prepare(&PROGRAM, &entry).expect("prepare");
    let mut heap = Heap::new();
    heap.set_byte_limit(Some(64 << 10));
    let run = native::execute_prepared_with_region_hook(
        &mut heap,
        &prepared,
        vec![Value::Int(3)],
        FUEL,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let outcome = format!("{:?}", run.report.outcome);
    assert!(outcome.contains("HeapMemory"), "{outcome}");
    let _ = run.report.outcome.release(&mut heap);
    heap.finish().expect("no leaks");
}
