//! Shared compilation and execution helpers for HAMT collection regression tests.

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::{EngineMetrics, Prepared, execute_prepared_outcome_measured};
use flick_vm::reference::{self, Error, Heap, HostMode, ProgramOutcome, Stats, Value};
use flick_vm::session::render_value;

struct VirtualHost {
    path: PathBuf,
    source: Vec<u8>,
}

impl project::Host for VirtualHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == self.path {
            return Ok(self.source.clone());
        }
        Err(io::Error::new(io::ErrorKind::NotFound, "missing"))
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std"])
    }
}

pub fn lower_src(src: &str, roots: &[&Name]) -> Program {
    let path = PathBuf::from("/virtual/HamtTest.fl");
    let host = VirtualHost {
        path: path.clone(),
        source: src.as_bytes().to_vec(),
    };
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(&host, &mut sources, None, &[path]);
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let modules: Vec<_> = comp
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .chain(build::builtin_modules().iter().cloned())
        .collect();
    let decls: Vec<_> = comp
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .chain(build::builtin_declarations().iter().map(AsRef::as_ref))
        .collect();
    perceus::lower_roots_with_declarations(modules.iter(), decls, roots).expect("perceus lower")
}

pub fn run_reference(
    program: &Program,
    entry: &Name,
    args: Vec<Value>,
    fuel: u64,
    reuse: bool,
) -> (String, Stats) {
    let mut heap = if reuse {
        Heap::new()
    } else {
        Heap::without_reuse()
    };
    let report = reference::execute_program_outcome(&mut heap, program, entry, args, fuel);
    let rendered = match report.outcome {
        ProgramOutcome::Returned(val) => {
            let s = render_value(&heap, &val).expect("render reference value");
            heap.drop_value(val).expect("drop return");
            s
        }
        other => panic!("reference unexpected outcome: {other:?}"),
    };
    let stats = heap.stats();
    heap.finish().expect("reference zero leaks");
    (rendered, stats)
}

/// Finds the exact fuel consumed by Reference on `entry(args)` within `max_fuel` via binary search.
pub fn measure_reference_fuel(program: &Program, entry: &Name, arg: i32, max_fuel: u64) -> u64 {
    let mut lo = 1_u64;
    let mut hi = max_fuel;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let mut heap = Heap::new();
        let report = reference::execute_program_outcome(
            &mut heap,
            program,
            entry,
            vec![Value::Int(arg)],
            mid,
        );
        let ok = match report.outcome {
            ProgramOutcome::Returned(val) => {
                heap.drop_value(val).expect("drop return");
                true
            }
            ProgramOutcome::Fault(Error::OutOfFuel) => false,
            other => panic!("unexpected reference outcome during fuel search: {other:?}"),
        };
        heap.finish().expect("reference zero leaks on fuel search");
        if ok {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

pub fn run_engine(
    prepared: &Prepared,
    args: Vec<Value>,
    fuel: u64,
    reuse: bool,
) -> (String, Stats, EngineMetrics) {
    let mut heap = if reuse {
        Heap::new()
    } else {
        Heap::without_reuse()
    };
    let (report, metrics) =
        execute_prepared_outcome_measured(&mut heap, prepared, args, fuel, HostMode::Deterministic);
    let rendered = match report.outcome {
        ProgramOutcome::Returned(val) => {
            let s = render_value(&heap, &val).expect("render engine value");
            heap.drop_value(val).expect("drop return");
            s
        }
        other => panic!("engine unexpected outcome: {other:?}"),
    };
    let stats = heap.stats();
    heap.finish().expect("engine zero leaks");
    (rendered, stats, metrics)
}

pub const SCALING_SRC: &str = r"
module App.Scale exposing (set_loop, set_fold, map_ops, custom_collide)

import EqHash
import Hash
import HashMap
import HashSet
import List

set_loop : Int -> Int
let set_loop n =
  let mut s = HashSet.empty
  let mut i = 0
  while i < n do
    s = HashSet.insert i s
    i = i + 1
  HashSet.size s

set_fold : Int -> Int
let set_fold n =
  let s = List.fold_left (HashSet.insert _2 _1) HashSet.empty (List.range 0 n)
  HashSet.size s

map_ops : Int -> (Int, Int, Int)
let map_ops n =
  let mut m = HashMap.empty
  let mut i = 0
  while i < n do
    m = HashMap.insert i (i * 2) m
    i = i + 1
  let built = HashMap.size m
  let mut found = 0
  let mut j = 0
  while j < n do
    match HashMap.lookup j m with
    | Some v -> if v == j * 2 then found = found + 1
    | None -> ()
    j = j + 1
  let mut k = 0
  while k < n do
    m = HashMap.remove k m
    k = k + 1
  (built, found, HashMap.size m)

custom_collide : Int -> (Int, Int)
let custom_collide n =
  EqHash.with (==) (fun x -> Hash.optimize (x / 2)) (fun w ->
    let mut m = HashMap.with w
    let mut i = 0
    while i < n do
      m = HashMap.insert i (i + 1) m
      i = i + 1
    let mut found = 0
    let mut j = 0
    while j < n do
      match HashMap.lookup j m with
      | Some v -> if v == j + 1 then found = found + 1
      | None -> ()
      j = j + 1
    (HashMap.size m, found)
  )
";

pub const WALK_ORDER_SRC: &str = r#"
module App.Walk exposing (walk_order)

import EqHash
import HashMap
import HashSet
import List

walk_order : Unit -> String
let walk_order () =
  let numbers = HashSet.from_list EqHash.canonical (List.range 0 40)
  let l1 = show (HashSet.to_list numbers)
  let words =
    HashMap.from_list EqHash.canonical [
      ("pear", 1),
      ("apple", 2),
      ("fig", 3),
      ("kiwi", 4),
      ("plum", 5),
      ("lime", 6),
    ]
  let l2 = show (HashMap.to_list words)
  let moved = HashMap.insert "apple" 20 (HashMap.remove "fig" words)
  let l3 = show (HashMap.keys moved) ++ " " ++ show (HashMap.values moved)
  let thirds =
    EqHash.with (==) (% 3) (fun w ->
      HashSet.to_list (HashSet.from_list w [7, 4, 1, 9, 6, 2, 5, 8, 3])
    )
  let l4 = show thirds
  l1 ++ "\n" ++ l2 ++ "\n" ++ l3 ++ "\n" ++ l4
"#;

pub const WALK_ORDER_EXPECTED: &str = concat!(
    "\"",
    "[0, 32, 1, 33, 2, 34, 3, 35, 4, 36, 5, 37, 6, 38, 7, 39, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]\\n",
    "[(\\\"plum\\\", 5), (\\\"pear\\\", 1), (\\\"lime\\\", 6), (\\\"apple\\\", 2), (\\\"fig\\\", 3), (\\\"kiwi\\\", 4)]\\n",
    "[\\\"plum\\\", \\\"pear\\\", \\\"lime\\\", \\\"apple\\\", \\\"kiwi\\\"] [5, 1, 6, 20, 4]\\n",
    "[9, 6, 3, 7, 4, 1, 2, 5, 8]",
    "\""
);

pub const SEMANTICS_SRC: &str = r#"
module App.Sem exposing (check_all)

import EqHash
import HashMap
import HashSet
import String

unboxed type Tag = Tag String

instance Eq Tag =
  let eq (Tag a) (Tag b) = String.to_lower a == String.to_lower b

instance Hash Tag =
  let hash (Tag a) = hash (String.to_lower a)

check_all : Unit -> String
let check_all () =
  let m0 = HashMap.insert 1 "a" (HashMap.insert 2 "b" HashMap.empty)
  let m1 = HashMap.insert 1 "A" (HashMap.insert 3 "c" m0)
  let m2 = HashMap.remove 2 m1
  let s0 = HashSet.insert 10 (HashSet.insert 20 HashSet.empty)
  let s1 = HashSet.insert 30 (HashSet.remove 10 s0)

  let ci_eq a b = String.to_lower a == String.to_lower b
  let ci_hash a = hash (String.to_lower a)
  let (set_keep, map_replace) = EqHash.with ci_eq ci_hash (fun w ->
    let cs = HashSet.insert "a" (HashSet.insert "A" (HashSet.with w))
    let cm0 = HashMap.insert "a" 1 (HashMap.insert "b" 2 (HashMap.with w))
    let cm1 = HashMap.insert "B" 20 cm0
    (HashSet.to_list cs, HashMap.to_list cm1)
  )

  let um0 = HashMap.insert (Tag "Foo") 1 HashMap.empty
  let um1 = HashMap.insert (Tag "FOO") 2 um0
  let us = HashSet.insert (Tag "bar") (HashSet.insert (Tag "BAR") HashSet.empty)
  let unit_m = HashMap.insert () 42 HashMap.empty

  let a = HashSet.from_list EqHash.canonical [1, 2, 3, 4]
  let b = HashSet.from_list EqHash.canonical [3, 4, 5]
  let u = HashSet.size (HashSet.union a b)
  let inter = HashSet.size (HashSet.intersection a b)
  let diff = HashSet.size (HashSet.difference b a)
  let sub = HashSet.is_subset a (HashSet.intersection a b)
  let mapped = HashMap.lookup 2 (HashMap.map (fun v _ -> v ++ "!") m0)
  let filtered = HashMap.size (HashMap.filter (fun _ k -> k > 1) m1)
  let compacted = HashMap.size (HashMap.compact (HashMap.insert 1 None (HashMap.insert 2 (Some 9) HashMap.empty)))

  show (
    HashMap.lookup 1 m0,
    HashMap.lookup 1 m1,
    HashMap.lookup 2 m0,
    HashMap.lookup 2 m2,
    HashSet.member 10 s0,
    HashSet.member 10 s1,
    set_keep,
    map_replace,
    HashMap.size um1,
    HashMap.lookup (Tag "foo") um1,
    HashSet.size us,
    HashMap.lookup () unit_m,
    (u, inter, diff, sub, mapped, filtered, compacted)
  )
"#;
