//! Values that leave the frame they were built in: none of them may stay in the
//! frame's scratch arena.

use std::fs;
use std::io;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::{self, EngineMetrics, Prepared, execute_prepared_outcome_measured};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::verify_bytecode;
use flick_vm::session::render_value;

struct VirtualHost {
    src: String,
}

impl project::Host for VirtualHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/virtual/AutoArenas.fl") {
            return Ok(self.src.as_bytes().to_vec());
        }
        fs::read(p)
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std"])
    }
}

fn lower(src: &str, roots: &[&Name]) -> Program {
    let path = PathBuf::from("/virtual/AutoArenas.fl");
    let host = VirtualHost {
        src: src.to_owned(),
    };
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(&host, &mut sources, None, &[path]);
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {:#?}",
        diags.iter().map(|d| &d.message).collect::<Vec<_>>()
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

fn run_ref(program: &Program, entry: &Name, args: Vec<Value>) -> String {
    let mut heap = Heap::new();
    let report = reference::execute_program_outcome(&mut heap, program, entry, args, 80_000_000);
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("reference did not return: {:?}", report.outcome);
    };
    let rendered = render_value(&heap, &val).expect("render reference");
    heap.drop_value(val).expect("drop reference");
    heap.finish().expect("reference zero leaks");
    rendered
}

fn run_engine(prepared: &Prepared, args: Vec<Value>) -> (String, EngineMetrics) {
    let mut heap = Heap::new();
    let (report, metrics) = execute_prepared_outcome_measured(
        &mut heap,
        prepared,
        args,
        80_000_000,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("engine did not return: {:?}", report.outcome);
    };
    let rendered = render_value(&heap, &val).expect("render engine");
    heap.drop_value(val).expect("drop engine");
    heap.finish().expect("engine zero leaks");
    (rendered, metrics)
}

const SRC: &str = r#"
module AutoArenas exposing (..)

import List
import Option
import String

type Tree =
  | Leaf Int String
  | Pair String Tree Tree

type Shown =
  | Show a => Shown a : Shown

effect Stop =
  abort stop : forall a. Int -> a

effect Ask =
  control ask : Int ->{} Int

score : Tree -> Int
let rec score tree =
  match tree with
  | Leaf n text -> n + String.length text
  | Pair text left right -> String.length text + score left + score right

type Nest =
  | End Int
  | Both Nest Nest

total : Nest -> Int
let rec total nest =
  match nest with
  | End n -> n
  | Both left right -> total left + total right

first_use : Int -> Int
let first_use n =
  let one = End n
  let before = total one
  let two = End 2
  let both = Both one two
  before + total both + total (Both both one)

render : Shown -> String
let render shown =
  match shown with
  | Shown value -> show value

prepend_loop : Int -> List Int
let prepend_loop n =
  let mut i = 0
  let mut out = []
  while i < n do
    out = [i * 2] ++ out
    i = i + 1
  out

append_loop : Int -> List String
let append_loop n =
  let mut i = 0
  let mut out = []
  while i < n do
    out = out ++ [show i]
    i = i + 1
  out

list_item : Int -> Tree
let list_item n =
  let items = [Leaf n ("a" ++ show n), Leaf 2 "b", Leaf 3 "c"]
  let first = Option.with_default (Leaf 0 "") (List.get (n % 3) items)
  let other = Option.with_default (Leaf 0 "") (List.get 1 items)
  Pair "items" first other

whole_match : Int -> Tree
let whole_match n =
  let left = Leaf n ("l" ++ show n)
  let right = Leaf 2 "r"
  match Pair "top" left right with
  | Pair _ (Leaf 1000 _) _ -> Leaf 0 ""
  | Pair _ _ _ as whole -> whole

packed : Int -> List Shown
let packed n =
  let one = (n, "x" ++ show n)
  let two = (n + 1, "y")
  [Shown one, Shown two]

packed_text : Int -> List String
let packed_text n = List.map render (packed n)

joined_field : Int -> Int
let joined_field n =
  let mut i = 0
  let mut sum = 0
  while i < n do
    let left = if i % 2 == 0 then Leaf i "even" else Leaf i ("odd" ++ show i)
    let rest = if i % 3 == 0 then None else Some ("third" ++ show i)
    let row = (rest, i)
    let size =
      match row with
      | (Some text, k) -> String.length text + k
      | (None, k) -> k
    sum = sum + score (Pair "row" left left) + size
    i = i + 1
  sum

compared : Int -> Int
let compared n =
  let mut i = 0
  let mut found = 0
  while i < n do
    let a = (i, "k" ++ show i)
    let b = (i % 4, "k" ++ show (i % 4))
    if a == b then found = found + 1
    if a > b then found = found + 10
    i = i + 1
  found

stopping : Int -> Int ->{Stop} Int
let rec stopping depth n =
  if depth <= 0 then Stop.stop n else 1 + stopping (depth - 1) n

live_across_stop : Int ->{Stop} Int
let live_across_stop n =
  let left = Leaf n ("left" ++ show n)
  let right = Leaf 2 "right"
  let tree = Pair "tree" left right
  let got = stopping 3 n
  got + score tree + score left

stopped : Int -> Int
let stopped n =
  let mut sum = 0
  let mut i = 0
  while i < n do
    let one =
      try live_across_stop i with
      | Stop.stop k -> k
    sum = sum + one
    i = i + 1
  sum

asking : Int -> Int ->{Ask} Int
let rec asking depth n =
  if depth <= 0 then Ask.ask n else 1 + asking (depth - 1) n

live_across_ask : Int ->{Ask} Int
let live_across_ask n =
  let left = Leaf n ("left" ++ show n)
  let right = Leaf 2 "right"
  let tree = Pair "tree" left right
  let got = asking 3 n
  got + score tree + score left

asked : Int -> Int
let asked n =
  let mut sum = 0
  let mut i = 0
  while i < n do
    let one =
      try live_across_ask i with
      | Ask.ask k -> if k % 2 == 0 then k else resume (k + 1)
    sum = sum + one
    i = i + 1
  sum
"#;

#[test]
fn values_that_leave_their_frame_do_not_stay_in_its_arena() {
    let mut failed = Vec::new();
    for name in [
        "prepend_loop",
        "append_loop",
        "list_item",
        "whole_match",
        "packed_text",
        "joined_field",
        "first_use",
        "compared",
        "stopped",
        "asked",
    ] {
        let entry = Name::new("AutoArenas", name);
        let program = lower(SRC, &[&entry]);
        let prepared = engine::prepare(&program, &entry).expect("prepare");
        verify_bytecode(&prepared).expect("verify");
        let expected = run_ref(&program, &entry, vec![Value::Int(20)]);
        let ran = catch_unwind(AssertUnwindSafe(|| {
            run_engine(&prepared, vec![Value::Int(20)])
        }));
        match ran {
            Ok((rendered, _)) if rendered == expected => {}
            Ok((rendered, _)) => failed.push(format!("{name}: {rendered} for {expected}")),
            Err(_) => failed.push(format!("{name}: failed")),
        }
    }
    assert!(failed.is_empty(), "{failed:#?}");
}
