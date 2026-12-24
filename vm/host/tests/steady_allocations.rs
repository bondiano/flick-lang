//! The engine works in memory it already has: once its stacks have grown, a
//! loop of calls, constructors that die in the round, and reads and writes of
//! bytes and buffers asks the system for nothing, however long it runs.

// The counting allocator forwards every call to `System` unchanged.
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::path::{Path, PathBuf};
use std::{fs, io};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::Name;
use flick_core::opt::perceus::lower_roots_with_declarations;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm_engine::{PrepareOpts, execute_prepared_outcome, prepare_with_opts};
use flick_vm_reference::{Heap, HostMode, ProgramOutcome, Value};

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
let rec sum_down i acc = if i == 0 then acc else sum_down (i - 1) (acc + i % 7)

tail_calls : Int -> Int
let tail_calls n = sum_down n 0

step : Int -> Int -> Int
let step x y = if x > y then x - y else y - x + 1

with_call : Int -> Int -> Int
let rec with_call i acc = if i == 0 then acc else with_call (i - 1) (step (acc % 1000) i + step i 5)

calls : Int -> Int
let calls n = with_call n 0

pair_of : Int -> Int -> (Int, Int)
let pair_of a b = (a + 1, b - 1)

with_pair : Int -> Int -> Int
let rec with_pair i acc =
  if i == 0 then
    acc
  else
    let (a, b) = pair_of acc i
    with_pair (i - 1) ((a + b) % 1000)

short_lived_pairs : Int -> Int
let short_lived_pairs n = with_pair n 0

high : Bytes.Bytes -> Int -> Int -> Int -> Int
let rec high bytes n i total =
  if n == 0 then
    total
  else if i >= 0 && i < Bytes.length bytes then
    high bytes (n - 1) (i + 1) (if Bytes.get_proven i bytes >= 128 then total + 1 else total)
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
let rec rounds b n =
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

struct Source;

impl project::Host for Source {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == Path::new("/virtual/Rounds.fl") {
            return Ok(ROUNDS.as_bytes().to_vec());
        }
        fs::read(path)
    }
    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std"])
    }
}

#[test]
fn a_longer_loop_asks_the_system_for_no_more_memory() {
    let entries = [
        "tail_calls",
        "calls",
        "short_lived_pairs",
        "bytes_read",
        "buffer_writes",
    ]
    .map(|name| Name::new("Rounds", name));
    let mut sources = SourceMap::default();
    let path = PathBuf::from("/virtual/Rounds.fl");
    let (diagnostics, compiled) = project::compile(&Source, &mut sources, None, &[path]);
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{diagnostics:#?}"
    );
    let modules: Vec<_> = (compiled.modules.iter())
        .map(|module| (*module.ir).clone())
        .chain(build::builtin_modules().iter().cloned())
        .collect();
    let declarations: Vec<_> = (compiled.modules.iter())
        .map(|module| module.declarations.as_ref())
        .chain(build::builtin_declarations().iter().map(AsRef::as_ref))
        .collect();
    let roots: Vec<_> = entries.iter().collect();
    let program =
        lower_roots_with_declarations(modules.iter(), declarations, &roots).expect("lowered");

    for entry in &entries {
        let prepared =
            prepare_with_opts(&program, entry, None, PrepareOpts::default()).expect("prepared");
        let [short, long] = [300, 3000].map(|rounds| {
            let mut heap = Heap::new();
            let before = ALLOCATIONS.with(Cell::get);
            let run = execute_prepared_outcome(
                &mut heap,
                &prepared,
                vec![Value::Int(rounds)],
                200_000_000,
                HostMode::Deterministic,
            );
            let allocations = ALLOCATIONS.with(Cell::get) - before;
            assert!(
                matches!(run.outcome, ProgramOutcome::Returned(_)),
                "{entry:?}"
            );
            allocations
        });
        assert_eq!(short, long, "{entry:?}");
    }
}
