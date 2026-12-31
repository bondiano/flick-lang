//! The engine works in memory it already has: once its stacks have grown, a
//! loop of calls, constructors that die in the round, and reads and writes of
//! bytes and buffers asks the system for nothing, however long it runs.

// The counting allocator forwards every call to `System` unchanged.
#![allow(unsafe_code)]

mod support;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use flick_core::ir::memory::Name;
use flick_vm_core::sandbox::SandboxConfig;
use flick_vm_engine::native::compile_prepared;
use flick_vm_engine::{execute_prepared_outcome, execute_prepared_sandboxed_native, prepare};
use flick_vm_reference::{Heap, HostMode, ProgramOutcome, Value};

const FUEL: u64 = 200_000_000;

struct Counting;

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

// SAFETY: every call is forwarded to `System` with the same arguments.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
        // SAFETY: the caller's contract for `alloc` is passed on unchanged.
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` came from `System.alloc` with this layout.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

const ROUNDS: &str = r"module Rounds exposing (..)

import Buffer exposing (Size)
import Buffer.Local as LocalBuffer
import Bytes
import List

sum_down : Int -> Int -> Int
let sum_down i acc = if i == 0 then acc else sum_down (i - 1) (acc + i % 7)

tail_calls : Int -> Int
let tail_calls n = sum_down n 0

step : Int -> Int -> Int
let step x y = if x > y then x - y else y - x + 1

with_call : Int -> Int -> Int
let with_call i acc = if i == 0 then acc else with_call (i - 1) (step (acc % 1000) i + step i 5)

calls : Int -> Int
let calls n = with_call n 0

pair_of : Int -> Int -> (Int, Int)
let pair_of a b = (a + 1, b - 1)

with_pair : Int -> Int -> Int
let with_pair i acc =
  if i == 0 then
    acc
  else
    let (a, b) = pair_of acc i
    with_pair (i - 1) ((a + b) % 1000)

short_lived_pairs : Int -> Int
let short_lived_pairs n = with_pair n 0

high : Bytes.Bytes -> Int -> Int -> Int -> Int
let high bytes n i total =
  if n == 0 then
    total
  else if i >= 0 && i < Bytes.length bytes then
    high bytes (n - 1) (i + 1) (if Bytes.get i bytes >= 128 then total + 1 else total)
  else
    high bytes n 0 total

bytes_read : Int -> Int
let bytes_read n =
  match Bytes.from_list (List.initialize 64 (fun i -> (73 * i + 19) % 256)) with
  | Err _ -> -1
  | Ok bytes -> high bytes n 0 0

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

rounds : LocalBuffer.Mutable s Buffer.Managed 4 Int -> Int ->{mut s} Int
let rounds b n =
  if n == 0 then
    0
  else if LocalBuffer.set b (n % 4) n && not (LocalBuffer.set b 9 n) then
    rounds b (n - 1)
  else
    n

buffer_writes : Int -> Int
let buffer_writes n = mut {
  match LocalBuffer.make four 4 0 with
  | None -> -1
  | Some buffer -> rounds buffer n
}
";

/// Loops that only `@no_alloc` functions run. Later rounds reach branches and
/// calls the first one does not.
const CONFIRMED: &str = r#"module Confirmed exposing (..)

import Buffer exposing (Size)
import Buffer.Local as LocalBuffer
import Bytes
import Fail
import Float
import Float32
import Int
import Int16
import Int64
import Int8
import List
import UInt32
import UInt8

type Mode = Idle | Busy Int | Paused Mode Int

type Colour = Red | Green | Blue

type alias Reading = { level : Float; count : Int; name : String }

limit : Int
let limit = 1000

@no_alloc
next : Mode -> Int -> Int
let next mode tick =
  match (mode, tick % 3) with
  | (Idle, 0) -> 1
  | (Idle, _) -> 2
  | (Busy n, 1) when n > tick -> n
  | (Busy n, _) -> n + tick
  | (Paused (Busy n) by, _) -> n * by
  | (Paused _ by, _) -> by

@no_alloc
drive : Mode -> Mode -> Int -> Int -> Int
let drive a b n total =
  if n == 0 then total else drive b a (n - 1) ((total + next a n) % limit)

modes : Int -> Int
let modes n = drive (Paused (Busy 3) 4) (Busy 20) n 0 + drive Idle (Paused Idle 2) n 0

@no_alloc
shade : Colour -> Int -> Int
let shade colour n =
  match n with
  | 0 | 1 -> 7
  | _ -> if colour == Green then n else if colour != Red then 1 else 0

@no_alloc
paint : Colour -> Int -> Int -> Int
let paint colour n total =
  if n == 0 then
    total
  else
    let twice x = x + x
    paint (if n % 2 == 0 then Red else Green) (n - 1) ((total + twice (shade colour n)) % limit)

colours : Int -> Int
let colours n = paint Blue n 0

@no_alloc
smooth : Reading -> Int -> Float -> Float
let smooth reading n level =
  if n == 0 || level == reading.level && reading.name == "none" then
    level
  else
    let { count = shift } = reading
    let part = Float.floor (level * 0.5) + Int.to_float (n % shift)
    smooth reading (n - 1) (Float.min part (Float.sqrt (0.0 - level)) + reading.level / 4.0)

levels : Int -> Int
let levels n =
  let level = smooth { level = 2.5; count = 3; name = "probe" } n 1.0
  if level != level then -1 else 1

@no_alloc
checksum : Bytes.Bytes -> Int -> Int -> UInt8 -> UInt8
let checksum bytes i n total =
  if n == 0 then
    total
  else if i >= 0 && i < Bytes.length bytes then
    checksum bytes (i + 1) (n - 1) (total + UInt8.wrapping_from_int (Bytes.get i bytes))
  else
    checksum bytes 0 n (total - 1u8)

sums : Int -> Int
let sums n =
  match Bytes.from_list (List.initialize 64 (fun i -> (73 * i + 19) % 256)) with
  | Err _ -> -1
  | Ok bytes -> UInt8.to_int (checksum bytes 0 n 0u8)

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

@no_alloc
fill : LocalBuffer.Mutable s Buffer.Managed 4 Int -> Int ->{mut s} Int
let fill b n =
  if n == 0 then
    0
  else if LocalBuffer.set b (n % 4) n && not (LocalBuffer.set b 9 n) then
    fill b (n - 1)
  else
    n

writes : Int -> Int
let writes n = mut {
  match LocalBuffer.make four 4 0 with
  | None -> -1
  | Some buffer -> fill buffer n
}

@no_alloc
order : String -> String -> BigInt -> Int64 -> Int
let order a b big wide =
  let words = if a < b then 1 else if a == b then 2 else 3
  words + (if big > big then 1 else 0) + (if wide <= wide then 1 else 0)

@no_alloc
sorted : (String, String) -> BigInt -> Int64 -> Int -> Int -> Int
let sorted (a, b) big wide n total =
  if n == 0 then
    total
  else
    sorted_next a b big wide n total

@no_alloc
sorted_next : String -> String -> BigInt -> Int64 -> Int -> Int -> Int
let sorted_next a b big wide n total =
  if n == 0 then total else sorted_next b a big wide (n - 1) ((total + order a b big wide) % limit)

@no_alloc
whole : Int64 -> UInt32 -> Int -> Int
let whole wide word n =
  let bits = Int.bit_xor (Int.shift_left n 3) (Int.bit_not (Int.shift_right_unsigned n 1))
  let small = Int8.to_int (Int8.wrapping_from_int bits * 3i8) + Int16.to_int (Int16.wrapping_from_int64 wide)
  let words = UInt32.wrapping_from_int n + word * 7u32
  let divided = Int.unsafe_div bits 7 + Int.unsafe_rem bits 5 + bits / 3 - bits ** 2
  Int.bit_and (small + divided + Int.truncate (UInt32.to_float words)) 65535

@no_alloc
real : Int64 -> Float -> Float32 -> Float
let real wide x y =
  let rounded = Float.round x + Float.trunc x + Float.ceil x - Float.floor x
  let curved = Float.log (Float.abs x + 1.0) * Float.sqrt x ** 2.0 % 9.0
  let single = Float32.to_float (y * y - y / 3.0f32)
  if Float.is_nan curved || Float.is_integer single && x >= curved then
    Int64.to_float wide
  else
    Float.max rounded (Float.min curved single) + Int64.to_float wide

@no_alloc
measure : Int64 -> Int -> Int -> Int
let measure wide n total =
  if n == 0 then
    total
  else
    let level = real wide (Int.to_float n / 7.0) 1.5f32
    measure wide (n - 1) ((total + whole wide 9u32 n + Int.truncate level) % limit)

numbers : Int -> Int
let numbers n = measure 5i64 n 0

type Side = Left | Right

@no_alloc
nth : List Int -> Int -> Int
let nth xs i = if i >= 0 && i < List.length xs then List.get i xs else 0

@no_alloc
weigh : (Int, Int) -> Side -> Int
let weigh pair side =
  match pair with
  | (0, high) -> high
  | (low, high) -> if side == Left then low else high

@no_alloc
visit : List Int -> List (Int, Int) -> Int -> Int -> Int
let visit xs pairs n total =
  if n == 0 then
    total
  else
    match List.at (n % 4) pairs with
    | None -> visit xs pairs (n - 1) total
    | Some pair ->
      let side = if n % 3 == 0 then Left else Right
      visit xs pairs (n - 1) ((total + nth xs (n % 9) + weigh pair side) % limit)

places : Int -> Int
let places n = visit [n, 2, 3, 5, 8, 13, 21] [(0, n), (n, 2), (3, n)] n 0

wide : Size 256
let wide = Buffer.double (Buffer.double (Buffer.double (Buffer.double (Buffer.double (Buffer.double four)))))

@no_alloc
move : List (Int, Int) -> LocalBuffer.Mutable s Buffer.Managed 256 (Int, Int) -> Int ->{mut s} Int
let rec move pairs b n =
  if n == 0 then
    0
  else
    match List.at (n % 256) pairs with
    | None -> n
    | Some pair -> if LocalBuffer.set b (n % 256) pair then move pairs b (n - 1) else n

// the buffer keeps every pair it gets from the list
moves : Int -> Int
let moves n = mut {
  match LocalBuffer.make wide 256 (0, 0) with
  | None -> -1
  | Some buffer -> move (List.initialize 256 (_, n)) buffer n
}

type error Low = Low Int

risky : Int ->{; Low} Int
let risky n = if n > 0 then Fail.fail (Low n) else 0

guards : Int -> Int
let guards n =
  try risky n with
  | Low by when paint Red by 0 > 0 -> by
  | Low by -> -by

texts : Int -> Int
let texts n = sorted ("ключ", "key") 0xAB54_A98C_EB1F_0AD2n 5i64 n 0
"#;

/// Runs each entry with each number of rounds and its fuel, and gives how it
/// ended, how often it asked the system for memory and how many objects it made:
/// in the interpreter, or optimized, under limits and with native code next to it.
fn allocations<const N: usize>(
    (module, text): (&str, &str),
    entries: &[&str],
    native: bool,
    runs: [(i32, u64); N],
) -> Vec<[(ProgramOutcome, usize, usize); N]> {
    let entries: Vec<_> = (entries.iter())
        .map(|entry| Name::new(module, entry))
        .collect();
    let compilation = support::compiled(module, text);
    let program = support::lowered(&compilation, &entries, native).expect("lowered");
    let limits = SandboxConfig::unrestricted()
        .with_heap_bytes(1 << 24)
        .with_wall_time_ms(60_000)
        .with_max_stack_depth(1000);
    let measure = |entry: &Name| {
        let bytecode = prepare(&program, entry).expect("prepared");
        let compiled = compile_prepared(bytecode).expect("compiled");
        runs.map(|(rounds, fuel)| {
            let limits = limits.clone().with_fuel(fuel);
            let mut heap = Heap::new();
            let (arguments, mode) = (vec![Value::Int(rounds)], HostMode::Deterministic);
            let before = ALLOCATIONS.with(Cell::get);
            let run = if native {
                execute_prepared_sandboxed_native(
                    &mut heap,
                    &compiled.bytecode,
                    &compiled.loops,
                    &compiled.regions,
                    arguments,
                    mode,
                    Vec::new(),
                    false,
                    None,
                    &limits,
                    None,
                )
            } else {
                execute_prepared_outcome(&mut heap, &compiled.bytecode, arguments, fuel, mode)
            };
            let allocations = ALLOCATIONS.with(Cell::get) - before;
            let objects = heap.stats().allocations;
            heap.finish().expect("everything is given back");
            (run.outcome, allocations, objects)
        })
    };
    entries.iter().map(measure).collect()
}

#[test]
fn a_longer_loop_asks_the_system_for_no_more_memory() {
    let entries = [
        "tail_calls",
        "calls",
        "short_lived_pairs",
        "bytes_read",
        "buffer_writes",
    ];
    let runs = [300, 3000].map(|rounds| (rounds, FUEL));
    let runs = allocations(("Rounds", ROUNDS), &entries, false, runs);
    for (entry, [short, long]) in entries.iter().zip(runs) {
        assert!(
            returned(&short.0) && returned(&long.0),
            "{entry}: {:?}",
            long.0
        );
        assert_eq!(short.1, long.1, "{entry}");
    }
}

fn returned(outcome: &ProgramOutcome) -> bool {
    matches!(outcome, ProgramOutcome::Returned(_))
}

fn confirmed_loops_take_only_their_stack(native: bool) {
    let entries = [
        "modes", "colours", "levels", "sums", "writes", "texts", "guards", "numbers", "places",
        "moves",
    ];
    let runs = [1, 2, 3000].map(|rounds| (rounds, FUEL));
    let runs = allocations(("Confirmed", CONFIRMED), &entries, native, runs);
    for (entry, [one, two, many]) in entries.iter().zip(runs) {
        for outcome in [&one.0, &two.0, &many.0] {
            assert!(returned(outcome), "{entry}: {outcome:?}");
        }
        assert_eq!((one.1, one.1), (two.1, many.1), "{entry}: {:?}", many.0);
        assert_eq!((one.2, one.2), (two.2, many.2), "{entry}: objects");
    }
}

#[test]
fn a_confirmed_loop_takes_its_stack_on_entry_and_nothing_after() {
    confirmed_loops_take_only_their_stack(false);
}

#[test]
fn a_confirmed_loop_takes_nothing_under_limits_and_beside_native_code() {
    confirmed_loops_take_only_their_stack(true);
}

/// The host stops the loop, early or late: the cleanup asks for as much, and
/// nothing stays.
#[test]
fn a_confirmed_loop_that_is_stopped_takes_no_more_the_longer_it_ran() {
    let entries = ["sums", "writes", "moves"];
    for native in [false, true] {
        let runs = [20_000, 200_000].map(|fuel| (1_000_000, fuel));
        let runs = allocations(("Confirmed", CONFIRMED), &entries, native, runs);
        for (entry, [early, late]) in entries.iter().zip(runs) {
            for outcome in [&early.0, &late.0] {
                let stopped = matches!(outcome, ProgramOutcome::Fault(_));
                assert!(stopped, "{entry}, native {native}: {outcome:?}");
            }
            assert_eq!(
                (early.1, early.2),
                (late.1, late.2),
                "{entry}, native {native}"
            );
        }
    }
}
