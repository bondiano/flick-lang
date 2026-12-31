//! What a slice of `Bytes` and a part of a lent buffer take on both tiers: the
//! memory each asks the system for, whatever the size of the whole.

// The counting allocator forwards every call to `System` unchanged.
#![allow(unsafe_code)]

mod support;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use flick_core::ir::memory::{Name, Program};
use flick_vm_engine::{execute_prepared_outcome, prepare};
use flick_vm_reference::{
    Error, Heap, HostMode, LimitKind, ProgramOutcome, Value, execute_program_outcome,
};

const FUEL: u64 = 2_000_000_000;

struct Counting;

thread_local! {
    static REQUESTED: Cell<usize> = const { Cell::new(0) };
    static LIVE: Cell<isize> = const { Cell::new(0) };
    static PEAK: Cell<isize> = const { Cell::new(0) };
}

fn live(change: isize) {
    let _ = LIVE.try_with(|live| {
        live.set(live.get() + change);
        let _ = PEAK.try_with(|peak| peak.set(peak.get().max(live.get())));
    });
}

// SAFETY: every call is forwarded to `System` with the same arguments.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = REQUESTED.try_with(|bytes| bytes.set(bytes.get() + layout.size()));
        live(layout.size().cast_signed());
        // SAFETY: the caller's contract for `alloc` is passed on unchanged.
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        live(-layout.size().cast_signed());
        // SAFETY: `ptr` came from `System.alloc` with this layout.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

const VIEWS: &str = r#"module Views exposing (..)

import Buffer exposing (Size)
import Buffer.Local as LocalBuffer
import Buffer.Range as Range exposing (Range)
import Bytes exposing (Bytes)
import Option
import Result
import String

filled : Int -> Bytes
let filled size = Bytes.encode_utf8 (String.repeat (size / 16) "0123456789abcdef")

// the bytes of a part and the first of them
read : Option Bytes -> Int
let read part =
  match part with
  | None -> -1
  | Some bytes -> Option.with_default 0 (Bytes.at 0 bytes)

turns : Int -> (Int -> Int) -> Int -> Int
let turns n turn total = if n == 0 then total else turns (n - 1) turn (total + turn n)

idle : Int -> Int -> Int
let idle size n =
  let whole = filled size
  turns n (fun _ -> read (Some whole) + 1) 0

one : Int -> Int -> Int
let one size n =
  let whole = filled size
  turns n (fun _ -> read (Bytes.slice 17 18 whole)) 0

most : Int -> Int -> Int
let most size n =
  let whole = filled size
  turns n (fun _ -> read (Bytes.slice 17 (size - 1) whole)) 0

all : Int -> Int -> Int
let all size n =
  let whole = filled size
  turns n (fun _ -> read (Bytes.slice 0 size whole) + 1) 0

none : Int -> Int -> Int
let none size n =
  let whole = filled size
  turns n (fun _ -> read (Bytes.slice size size whole) + 49) 0

nested : Int -> Int -> Int
let nested size n =
  let whole = filled size
  let inner bytes = Bytes.slice 8 (Bytes.length bytes - 8) bytes
  let part _ = inner whole |> Option.bind inner |> Option.bind (Bytes.slice 1 (size / 2 + 4))
  turns n (fun i -> read (part i)) 0

rest : Bytes -> Int -> Int
let rest bytes total =
  match Bytes.slice 1 (Bytes.length bytes) bytes with
  | None -> total
  | Some next -> rest next (total + 1)

// takes the first byte off until nothing is left
drained : Int -> Int -> Int
let drained size n = turns n (fun _ -> rest (filled size) 0) 0

// parts of many large values, after the values are gone
kept : Int -> Int -> Int -> Int
let kept start size n =
  let parts = List.map (fun _ -> Bytes.slice start size (filled size)) (List.range 0 n)
  List.sum (List.map read parts)

short_of_many : Int -> Int -> Int
let short_of_many size n = kept (size - 1) size n

most_of_many : Int -> Int -> Int
let most_of_many size n = kept 1 size n

k4 : Size 4096
let k4 =
  let eight = Buffer.double (Buffer.double (Buffer.double Buffer.one))
  let half = Buffer.double (Buffer.double (Buffer.double eight))
  Buffer.double (Buffer.double (Buffer.double (Buffer.double (Buffer.double (Buffer.double half)))))

type Loan = One | Most | Copy

first : Result e (Range u Int) ->{mut u} Int
let first part =
  match part with
  | Ok range -> Option.with_default 0 (Range.get range 0)
  | Err _ -> -1

read_part : Loan -> Int -> Range u Int ->{mut u} Int
let read_part loan size range =
  match loan with
  | One -> first (Range.slice 17 1 range)
  | Most -> first (Range.slice 17 (size - 20) range)
  | Copy -> List.length (Range.to_list range) - size + 49

lends : LocalBuffer.Mutable s Buffer.Managed 4096 Int -> Loan -> Int -> Int -> Int ->{mut s} Int
let lends buffer loan size n total =
  if n == 0 then
    total
  else
    match LocalBuffer.lend buffer 0 size (read_part loan size _) with
    | Ok value -> lends buffer loan size (n - 1) (total + value)
    | Err _ -> -1

borrowed : Loan -> Int -> Int -> Int
let borrowed loan size n = mut {
  match LocalBuffer.make k4 4096 49 with
  | None -> -1
  | Some buffer -> lends buffer loan size n 0
}

lent_one : Int -> Int -> Int
let lent_one size n = borrowed One size n

lent_most : Int -> Int -> Int
let lent_most size n = borrowed Most size n

copied : Int -> Int -> Int
let copied size n = borrowed Copy size n
"#;

type Run<'p> = Box<dyn Fn(&mut Heap, Vec<Value>, u64) -> ProgramOutcome + 'p>;

/// Reference and the Engine.
fn tiers<'p>(program: &'p Program, entry: &'p Name) -> [Run<'p>; 2] {
    let bytecode = prepare(program, entry).expect("prepared");
    [
        Box::new(move |heap, arguments, fuel| {
            execute_program_outcome(heap, program, entry, arguments, fuel).outcome
        }),
        Box::new(move |heap, arguments, fuel| {
            let mode = HostMode::Deterministic;
            execute_prepared_outcome(heap, &bytecode, arguments, fuel, mode).outcome
        }),
    ]
}

/// The bytes a run asks for and the most it holds at once.
fn run(run: &Run<'_>, size: i32, turns: i32, expected: i32) -> (usize, usize) {
    let mut heap = Heap::new();
    let arguments = vec![Value::Int(size), Value::Int(turns)];
    let (requested, live) = (REQUESTED.with(Cell::get), LIVE.with(Cell::get));
    PEAK.with(|peak| peak.set(live));
    let outcome = run(&mut heap, arguments, FUEL);
    let peak = PEAK.with(Cell::get) - live;
    let requested = REQUESTED.with(Cell::get) - requested;
    let ProgramOutcome::Returned(found) = outcome else {
        panic!("{outcome:?}");
    };
    assert_eq!(found, Value::Int(expected));
    heap.finish().expect("nothing is left");
    (requested, peak.cast_unsigned())
}

/// What one more turn asks for, once the first turns are over.
fn turn(tier: &Run<'_>, size: i32) -> usize {
    let [ten, more] = [10, 110].map(|turns| run(tier, size, turns, 49 * turns).0);
    (more - ten) / 100
}

/// What one turn asks for on the Engine, in bytes. A slice of at least half is
/// a view, which asks for nothing once the heap has grown; a shorter one is the
/// bytes and the count of who holds them. A part of a loan is a view even when
/// it is short: one item asks for what nearly the whole does.
const ENGINE: [(&str, usize); 8] = [
    ("idle", 0),
    ("one", 41),
    ("most", 0),
    ("all", 0),
    ("none", 40),
    ("nested", 0),
    ("lent_one", 1264),
    ("lent_most", 1264),
];

#[test]
fn a_slice_asks_for_the_same_memory_whatever_the_size_of_the_whole() {
    let compilation = support::compiled("Views", VIEWS);
    let names = ENGINE.map(|(entry, _)| Name::new("Views", entry));
    for release in [false, true] {
        let program = support::lowered(&compilation, &names, release).expect("lowered");
        for (name, (entry, on_engine)) in names.iter().zip(ENGINE) {
            let [reference, engine] = tiers(&program, name);
            let costs = |tier: &Run<'_>| [128, 1024, 4096].map(|size| turn(tier, size));
            assert_eq!(costs(&engine), [on_engine; 3], "{entry}, release {release}");
            let [small, medium, large] = costs(&reference);
            assert_eq!(
                (small, small),
                (medium, large),
                "{entry}, release {release}"
            );
        }
    }
}

#[test]
fn a_copy_of_a_lent_part_grows_with_it() {
    let compilation = support::compiled("Views", VIEWS);
    let names = [Name::new("Views", "copied")];
    let program = support::lowered(&compilation, &names, true).expect("lowered");
    for tier in tiers(&program, &names[0]) {
        let [small, large] = [64, 128].map(|size| turn(&tier, size));
        assert!(large > small + 64 * size_of::<i32>(), "{small} and {large}");
    }
}

#[test]
fn a_loop_over_the_rest_of_the_bytes_copies_them_once() {
    let compilation = support::compiled("Views", VIEWS);
    let names = [Name::new("Views", "drained")];
    let program = support::lowered(&compilation, &names, true).expect("lowered");
    for tier in tiers(&program, &names[0]) {
        let [small, large] = [1024, 4096].map(|size| run(&tier, size, 1, size).0);
        assert!(large < small * 5, "{small} and {large}");
    }
}

#[test]
fn a_short_slice_does_not_keep_the_whole() {
    let compilation = support::compiled("Views", VIEWS);
    let names = [Name::new("Views", "short_of_many")];
    let program = support::lowered(&compilation, &names, true).expect("lowered");
    for tier in tiers(&program, &names[0]) {
        let size = 1 << 16;
        let (_, most) = run(&tier, size, 64, 102 * 64);
        assert!(
            most < 4 * size.unsigned_abs() as usize,
            "{most} bytes at once"
        );
    }
}

/// A view counts its own bytes against the limit, and they are at least half
/// of what it holds.
#[test]
fn views_reach_the_limit_of_the_heap() {
    let compilation = support::compiled("Views", VIEWS);
    let names = [Name::new("Views", "most_of_many")];
    let program = support::lowered(&compilation, &names, true).expect("lowered");
    for tier in tiers(&program, &names[0]) {
        let mut heap = Heap::new();
        heap.set_byte_limit(Some(1 << 20));
        let outcome = tier(&mut heap, vec![Value::Int(1 << 16), Value::Int(64)], FUEL);
        let limit = Error::LimitExceeded(LimitKind::HeapMemory);
        assert!(
            matches!(&outcome, ProgramOutcome::Fault(fault) if *fault == limit),
            "{outcome:?}"
        );
        heap.finish().expect("nothing is left");
    }
}

/// The least fuel that lets a run finish.
fn fuel(tier: &Run<'_>, size: i32, turns: i32) -> u64 {
    let (mut short, mut enough) = (0, 1 << 24);
    while enough - short > 1 {
        let middle = u64::midpoint(short, enough);
        let mut heap = Heap::new();
        let arguments = vec![Value::Int(size), Value::Int(turns)];
        match tier(&mut heap, arguments, middle) {
            ProgramOutcome::Returned(_) => enough = middle,
            ProgramOutcome::Fault(Error::OutOfFuel) => short = middle,
            other => panic!("{other:?}"),
        }
    }
    enough
}

/// A slice costs a unit for each of its bytes whether it copies them or not, so
/// a limit on fuel stops a program where it would if every slice were a copy.
#[test]
fn a_slice_costs_its_length_in_fuel() {
    let compilation = support::compiled("Views", VIEWS);
    let entries = [("one", 0), ("most", 3072), ("all", 3072), ("nested", 7680)];
    let names = entries.map(|(entry, _)| Name::new("Views", entry));
    let program = support::lowered(&compilation, &names, true).expect("lowered");
    for (name, (entry, grows)) in names.iter().zip(entries) {
        for tier in tiers(&program, name) {
            let turn = |size| (fuel(&tier, size, 12) - fuel(&tier, size, 2)) / 10;
            assert_eq!(turn(4096) - turn(1024), grows, "{entry}");
        }
    }
}
