//! Release builds copy a generic function for the instances it is called with.
//! The copies do what the function does with the instances as arguments.

#![cfg(not(target_arch = "wasm32"))]

#[path = "specialized_instances/captures.rs"]
mod captures;

use std::borrow::Cow;
use std::io;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_ir::Module;
use flick_vm::engine::native::{self, ExecutionCounters, RegionBailoutHook};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::render_value;

const MODULE: &str = "Specialized.Instances";

const SRC: &str = r#"
module Specialized.Instances exposing (sorted, compared, hashed, shown, equal, reversed, deep, ranked, defaults, nothing, hidden, many)

import Host
import Int
import List

type alias Point = { x : Int; y : Int }

type Suit = Clubs | Hearts | Spades deriving Eq, Ord, Hash, Show

type Down = Down Int deriving Eq, Show

instance Ord Down =
  let compare (Down a) (Down b) = compare b a

largest : forall a. Ord a => a -> List a -> a
let rec largest first items =
  match items with
  | [] -> first
  | [x, ...rest] -> largest (if compare x first == GT then x else first) rest

order : forall a. Ord a => a -> a -> Int
let order a b =
  match compare a b with
  | LT -> -1
  | EQ -> 0
  | GT -> 1

pairs : Int -> List (Int, (String, Bool))
let pairs n = List.map (fun i -> (i * 7 % 5, ("n" ++ Int.to_string (i * 31 % 17), i % 2 == 0))) (List.range 0 n)

points : Int -> List Point
let points n = List.map (fun i -> { y = i * 13 % 7; x = i * 5 % 3 }) (List.range 0 n)

sorted : Int ->{IO} (List (Int, (String, Bool)), List Point, (Int, (String, Bool)))
let sorted n =
  Host.raw_stdout_line "run"
  (List.sort (pairs n), List.sort (points n), largest (0, ("", false)) (pairs n))

compared : Int -> List Int
let compared n =
  let a = (n, (Hearts, [n, 2]), { x = 1.5; y = "b" })
  let b = (n, (Hearts, [n, 3]), { x = 1.5; y = "a" })
  let c = (n, (Spades, []), { x = 0.0; y = "" })
  let nan = 0.0 / 0.0
  [order a a, order a b, order b a, order a c, order (Some a) None, order (nan, 1) (nan, 2), order (-0.0, 1) (0.0, 1)]

hash_of : forall a. Hash a => a -> Int
let hash_of value = hash value + 1

hashed : Int -> List Int
let hashed n =
  [ hash_of (n, "a")
  , hash_of ((n, "a"), { x = Clubs; y = [n] })
  , hash_of { x = (1.5, true); y = Some (n, n) }
  , hash (n, "a")
  ]

text_of : forall a. Show a => a -> String
let text_of value = "<" ++ show value ++ ">"

shown : Int -> List String
let shown n =
  [ text_of (n, ("a\"", -n), { y = Hearts; x = [Some (n, 1.0)] })
  , text_of { only = n }
  , text_of [(1, Down n)]
  , show (n, true)
  ]

same : forall a. Eq a => a -> a -> Bool
let same a b = not (a != b)

equal : Int -> List Bool
let equal n =
  let p = { x = n; y = (n, "z") }
  [same p p, same p { ...p; y = (n, "") }, same (0.0 / 0.0, 1) (0.0 / 0.0, 1), same (Hearts, [p]) (Hearts, [p])]

// an instance of the program's own inside a tuple
reversed : Int -> List (Down, Int)
let reversed n = List.sort (List.map (fun i -> (Down (i % 4), i)) (List.range 0 n))

type Nested a = Flat a | Nest (Nested (List a))

// no copies would be enough for this one
depth : forall a. Show a => Nested a -> String
let rec depth value =
  match value with
  | Flat a -> show a
  | Nest inner -> depth inner

deep : Int -> String
let deep n = depth (Nest (Nest (Flat [[(n, 1)], []])))

// the instances come with a function that takes any type
ranked : Int -> String
let ranked n = both text_of (n, "x") { x = n }

both : (forall a. Show a => a -> String) -> (Int, String) -> { x : Int } -> String
let both f a b = f a ++ f b

class Named a =
  title : a -> String
  let title _ = "none"
  twice : a -> String
  let twice value = title value ++ title value

instance Named Int =
  let title n = "i" ++ Int.to_string n

instance Named Bool =
  let twice _ = "b"

instance Named a => Named (List a) =
  let title items = List.fold_left (fun text item -> text ++ title item) "" items

defaults : Int -> List String
let defaults n = [twice n, title true, twice true, twice [n, 1], twice [[true], []]]

nothing : Int -> (List (), Int, String, Bool)
let nothing _ = (List.sort [(), ()], order () (), text_of (), same () ())

// this module knows what they stand for, their types only name them
opaque type alias Place = (Int, String)

opaque type alias Room = { place : Place; seats : Int }

hidden : Int -> (List Place, List Room, List String, List Int, List Bool)
let hidden n =
  let places : List Place = List.map (fun i -> (i * 7 % 5, "p")) (List.range 0 n)
  let rooms : List Room = List.map (fun place -> { place; seats = n }) places
  let near : Place = (n, "p")
  let room : Room = { place = near; seats = n }
  ( List.sort places
  , List.sort rooms
  , [show near, show room, text_of room]
  , [order near near, order room room, hash near, hash_of room]
  , [near == (n, "q"), same room room]
  )

many : Int ->{IO} Int
let many n =
  Host.raw_stdout_line "run"
  let items = List.sort (pairs (n * 100))
  List.fold_left (fun a (i, (_, even)) -> (a * 31 + i + (if even then 1 else 0)) % 1000003) 0 items
"#;

const FUNCTIONS: [&str; 11] = [
    "sorted", "compared", "hashed", "shown", "equal", "reversed", "deep", "ranked", "defaults",
    "nothing", "hidden",
];

const FUEL: u64 = 50_000_000;

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Main.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

/// The program without copies and the one with them.
fn programs() -> (Program, Program) {
    let entries: Vec<_> = (FUNCTIONS.into_iter().chain(["many"]))
        .map(|function| Name::new(MODULE, function))
        .collect();
    let (a, b, _) = compile_pair(SRC, &entries, |_| {});
    (a, b)
}

fn compile_pair(
    source: &str,
    entries: &[Name],
    inspect: impl FnOnce(&[&Module]),
) -> (Program, Program, [Duration; 2]) {
    let start = Instant::now();
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(source),
        &mut sources,
        None,
        &[PathBuf::from("/Main.fl")],
    );
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let modules: Vec<&Module> = comp
        .modules
        .iter()
        .map(|m| m.ir.as_ref())
        .chain(build::builtin_modules())
        .collect();
    let roots: Vec<_> = entries.iter().collect();
    let lower = |modules: &[&Module]| {
        let declarations = (comp.modules.iter())
            .map(|m| m.declarations.as_ref())
            .chain(build::builtin_declarations().iter().map(AsRef::as_ref));
        perceus::lower_roots_with_declarations(modules.iter().copied(), declarations, &roots)
            .expect("lower")
    };
    // Both builds start from the same typed modules. Charge the shared
    // frontend to each and keep the IR assertions outside the measurement.
    let frontend = start.elapsed();
    let start = Instant::now();
    let passed = lower(&modules);
    let pass_time = frontend + start.elapsed();
    let start = Instant::now();
    let copies = perceus::specialize_for_vm(&modules, &roots).expect("specialize");
    let module_refs: Vec<&Module> = copies.iter().map(AsRef::as_ref).collect();
    let specialized = lower(&module_refs);
    let copy_time = frontend + start.elapsed();
    assert!(copies.iter().any(|m| matches!(m, Cow::Borrowed(_))));
    inspect(&module_refs);
    (passed, specialized, [pass_time, copy_time])
}

fn run_reference(program: &Program, entry: &Name, n: i32) -> (String, String) {
    let mut heap = Heap::new();
    let args = vec![Value::Int(n)];
    let report = reference::execute_program_outcome(&mut heap, program, entry, args, FUEL);
    assert!(report.stderr.is_empty(), "{}", report.stderr);
    (finish(heap, report.outcome, entry), report.stdout)
}

fn run_native(program: &Program, entry: &Name, n: i32) -> (String, String, ExecutionCounters) {
    let mut heap = Heap::new();
    let run = native::execute_prepared_with_region_hook(
        &mut heap,
        &native::prepare(program, entry).expect("prepare"),
        vec![Value::Int(n)],
        FUEL,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    assert!(run.report.stderr.is_empty(), "{}", run.report.stderr);
    let text = finish(heap, run.report.outcome, entry);
    (text, run.report.stdout, run.counters)
}

fn finish(mut heap: Heap, outcome: ProgramOutcome, entry: &Name) -> String {
    let ProgramOutcome::Returned(value) = outcome else {
        panic!("{}: {outcome:?}", entry.name);
    };
    let text = render_value(&heap, &value).expect("render");
    heap.drop_value(value).expect("drop");
    heap.finish().expect("no leaks");
    text
}

#[test]
fn copies_do_what_functions_with_instances_do() {
    let (passed, copied) = programs();
    for function in FUNCTIONS {
        let entry = Name::new(MODULE, function);
        for n in [0, 1, 40] {
            let expected = run_reference(&passed, &entry, n);
            assert_eq!(
                run_reference(&copied, &entry, n),
                expected,
                "{function} {n}"
            );
            let (text, stdout, _) = run_native(&copied, &entry, n);
            assert_eq!((text, stdout), expected, "{function} {n}");
        }
    }
}

#[test]
fn a_sort_of_tuples_is_native_in_copies() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let (passed, copied) = programs();
    let entry = Name::new(MODULE, "many");
    let (before, _, _) = run_native(&passed, &entry, 20);
    let (after, _, counters) = run_native(&copied, &entry, 20);
    assert_eq!(after, before);
    assert_eq!(counters.region_bailouts, 0, "{counters:?}");
    assert!(counters.instructions_dispatched < 200, "{counters:?}");
}
