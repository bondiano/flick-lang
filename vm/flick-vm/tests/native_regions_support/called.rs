//! Native code is made for functions that something can still call.

use std::collections::BTreeSet;
use std::slice::from_ref;

use flick_core::ir::memory::Name;
use flick_vm::engine::opcode::Instr;
use flick_vm::engine::{self, Prepared, native, session::prepare_session};

use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Called";

const SRC: &str = "
module Regions.Called exposing (branches, chosen, stored)

import List

step : Int -> Int -> Int
let step a x = (a * 31 + x) % 10007

// each branch is a function until it becomes a part of the loop
branches : Int -> Int
let branches n =
  let mut sum = 0
  for x <- List.range 0 n do
    if x % 3 == 0 then sum = step sum x
    else if x % 3 == 1 then sum = sum + 1
    if sum > 5000 then sum = sum - 5000
  sum

// the last call can be of any closure with one parameter
chosen : Int -> Int
let chosen n =
  let next = if n % 2 == 0 then step n else (+ n)
  List.fold_left (fun sum x -> next (sum + x)) (branches n) [1, 2, 3]

// nothing calls it but a closure that an earlier evaluation left
stored : Int -> Int
let stored n =
  let mut sum = 1
  for x <- List.range 0 n do sum = step sum x
  sum
";

/// The functions that code of `bytecode` names.
fn named(bytecode: &Prepared) -> BTreeSet<usize> {
    let mut named: BTreeSet<_> = bytecode.globals.iter().copied().collect();
    let functions = bytecode.functions.iter();
    for instr in functions.flat_map(|function| &function.instructions) {
        instr.for_each_code_ref(|code| {
            named.insert(code);
        });
    }
    named
}

#[test]
fn a_function_that_became_a_part_of_its_callers_is_not_compiled() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let entry = Name::new(MODULE, "branches");
    let program = lower_source(SRC, from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare");
    let called = named(&prepared.bytecode);
    let functions = 0..prepared.bytecode.functions.len();
    let (called, left): (Vec<_>, Vec<_>) = functions.partition(|code| called.contains(code));
    assert!(!left.is_empty(), "no branch became a part of the loop");
    assert!(left.iter().all(|&code| !prepared.regions.has_entry(code)));
    assert!(called.iter().any(|&code| prepared.regions.has_entry(code)));
}

#[test]
fn a_call_of_any_closure_does_not_bring_back_what_nothing_calls() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let entry = Name::new(MODULE, "chosen");
    let program = lower_source(SRC, from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare");
    let called = named(&prepared.bytecode);
    let mut without = Prepared::clone(&prepared.bytecode);
    let functions = without.functions.iter_mut().enumerate();
    for (_, function) in functions.filter(|(code, _)| !called.contains(code)) {
        function.instructions.truncate(1);
        function.instructions[0] = Instr::MatchFail;
        function.spans.truncate(1);
        function.block_len = Box::from([1]);
    }
    let without = native::compile_prepared(without).expect("compile");
    let size = |prepared: &native::Prepared| prepared.region_wasm_bytes().len();
    assert_eq!(size(&prepared), size(&without));
}

#[test]
fn functions_of_stored_closures_are_compiled() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let name = |entry: &str| Name::new(MODULE, entry);
    let program = lower_source(SRC, &["branches", "stored"].map(name));
    let entry = name("branches");
    let plain = engine::prepare(&program, &entry).expect("prepare");
    // what makes the closure ran before
    let makers: BTreeSet<_> = (program.globals.iter())
        .map(|global| global.initializer)
        .collect();
    let stored: BTreeSet<_> = (program.functions.keys().copied())
        .filter(|code| !plain.code_indices.contains_key(code) && !makers.contains(code))
        .collect();
    let bytecode = prepare_session(&program, &entry, None, &stored).expect("prepare");
    let prepared = native::compile_prepared(bytecode).expect("compile");
    let named = named(&prepared.bytecode);
    let mut places = (stored.iter()).map(|code| prepared.bytecode.code_indices[code]);
    assert!(
        places.any(|at| !named.contains(&at) && prepared.regions.has_entry(at)),
        "{stored:?}"
    );
}
