//! Regions whose linear memory is the VM heap itself: they read objects in
//! place and make new ones there, so nothing is copied in or out.
//!
//! Counts of the objects that were there before a call stay as they are: the
//! caller holds the arguments, so everything reachable from them stays alive.
//! New objects are counted exactly, which [`linear`] makes sure of.
//! `flick_vm_core::flat::native_objects` says how the heap takes them over.

mod builds;
mod callbacks;
mod cells;
mod counts;
mod dictionaries;
mod direct;
pub(super) mod emit;
mod equality;
mod linear;
mod lists;
pub(super) mod loops;
mod make;
mod module;
pub(super) mod numbers;
mod objects;
pub(super) mod patterns;
mod reads;
pub(crate) mod run;
pub(super) mod select;
mod slices;
pub(super) mod strings;
mod texts;
pub(super) mod wide;

use std::collections::BTreeSet;

use self::numbers::NumberOp;
use super::arena::{GL_ARENA_END, GL_HOOK_FLAGS};
use crate::opcode::CompiledFunction;

/// Imports of a module over the heap, in the order of their indices.
const IMP_FIELD_SLOT: u32 = 0;
const IMP_CLOSURE_CODE: u32 = 1;
const IMP_GROW: u32 = 2;
const IMP_LOG_FULL: u32 = 3;
const IMP_METHOD: u32 = 4;
const IMP_TEXT: u32 = 5;
const IMP_NUMBER: u32 = 6;

/// What a closure without code here runs.
const FN_NO_CODE: u32 = IMP_NUMBER + 1;
/// The order of two strings.
const FN_ORDER: u32 = FN_NO_CODE + 1;
/// Whether two values are equal.
const FN_EQUAL: u32 = FN_ORDER + 1;
/// The functions of `objects`, `strings` and `lists` that only a module that makes
/// objects has.
const FN_ALLOC: u32 = FN_EQUAL + 1;
const FN_RELEASE: u32 = FN_ALLOC + 1;
const FN_EMPTY: u32 = FN_RELEASE + 1;
const FN_REUSE: u32 = FN_EMPTY + 1;
const FN_UNIQUE: u32 = FN_REUSE + 1;
const FN_STRING: u32 = FN_UNIQUE + 1;
const FN_JOIN: u32 = FN_STRING + 1;
const FN_APPEND: u32 = FN_JOIN + 1;
const FN_ADD: u32 = FN_APPEND + 1;
const FN_WIDE: u32 = FN_ADD + 1;

/// The locals `function` needs over the heap besides those it has.
pub(super) fn locals(function: &CompiledFunction) -> usize {
    patterns::locals(function) + cells::locals(function)
}

/// The most fields of an object made here; the size of its block fits a class.
const MOST_FIELDS: usize = 8000;

/// The address of the block native code keeps its state in.
const GL_STATE: u32 = GL_ARENA_END;
/// Whether the code evaluated a VM global itself. No hook runs here.
const GL_EVALUATED: u32 = GL_HOOK_FLAGS;

/// What the emitters of a module over the heap share.
pub(crate) struct HeapContext<'a> {
    /// The next global a place can use as a cache.
    next_cache: u32,
    /// The functions that can meet new objects.
    counting: &'a BTreeSet<usize>,
    /// The fields of dictionaries that can have a getter.
    getters: &'a BTreeSet<usize>,
    /// The functions that can leave a loop they do not run.
    leaving: &'a BTreeSet<usize>,
    /// The stores into the heap emitted so far.
    stores: usize,
    tables: Tables,
}

/// What the code names by its place when it calls an import.
#[derive(Default)]
struct Tables {
    /// The strings that `text` makes or tests for.
    literals: Vec<String>,
    /// What `number` computes.
    ops: Vec<NumberOp>,
}
