//! Regions whose linear memory is the VM heap itself: they read objects in
//! place and make new ones there, so nothing is copied in or out.
//!
//! Counts of the objects that were there before a call stay as they are: the
//! caller holds the arguments, so everything reachable from them stays alive.
//! New objects are counted exactly, which [`linear`] makes sure of. Among the
//! older ones only cells change, in a way that a bailout can undo.
//! `flick_vm_core::flat::native_objects` says how the heap takes them over.

mod bigs;
mod builds;
mod callbacks;
mod cells;
mod comparers;
mod counts;
pub(super) mod cut;
mod dictionaries;
mod direct;
pub(super) mod emit;
mod equality;
pub(crate) mod exits;
pub(super) mod generators;
mod handlers;
pub(crate) mod host;
pub(crate) mod left;
pub(super) mod linear;
mod lists;
pub(crate) mod loop_entries;
pub(super) mod loops;
mod make;
pub(crate) mod module;
pub(super) mod numbers;
mod objects;
pub(super) mod operations;
pub(super) mod patterns;
pub(super) mod raise;
mod reads;
pub(super) mod rests;
mod resume;
pub(crate) mod run;
mod sections;
pub(super) mod select;
mod slices;
pub(super) mod sorts;
pub(super) mod strings;
pub(super) mod suspend;
mod texts;
pub(super) mod wide;

use std::collections::BTreeSet;
use std::ops::Range;

use self::comparers::Comparer;
use self::cut::Cut;
use self::direct::Origins;
use self::exits::Place;
use self::handlers::Handlers;
use self::host::RegionHost;
use self::rests::Rests;
use super::emit::EmitContext;
use crate::opcode::CompiledFunction;

/// Imports of a region module, in the order of their indices.
const IMP_FIELD_SLOT: u32 = 0;
const IMP_CLOSURE_CODE: u32 = 1;
const IMP_GROW: u32 = 2;
const IMP_LOG_FULL: u32 = 3;
const IMP_METHOD: u32 = 4;
const IMP_TEXT: u32 = 5;
const IMP_NUMBER: u32 = 6;
pub(super) const IMP_KEEP: u32 = 7;

/// What a closure without code here runs.
const FN_NO_CODE: u32 = IMP_KEEP + 1;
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
const FN_LOG_CELL: u32 = FN_WIDE + 1;
/// Those of `resume`, which a module has if it installs handlers.
const FN_FIND: u32 = FN_LOG_CELL + 1;
const FN_ANSWER: u32 = FN_FIND + 1;
const FN_SETTLE: u32 = FN_ANSWER + 1;
const FN_RESUME: u32 = FN_SETTLE + 1;

/// Whether calling `function` changes nothing a region could notice.
pub(super) const fn reads_only(function: u32) -> bool {
    matches!(function, IMP_FIELD_SLOT | IMP_CLOSURE_CODE | IMP_METHOD)
}

/// The locals `function` needs over the heap besides those it has.
pub(super) fn locals(function: &CompiledFunction) -> usize {
    patterns::locals(function) + cells::locals(function)
}

/// How many parameters the native code of the function `code` has.
pub(super) fn params(ctx: &EmitContext<'_>, code: usize) -> usize {
    if ctx.heap.rests.contains(code) {
        return 2;
    }
    ctx.bytecode.functions[code].params.len()
}

/// Where the function `code` can be suspended.
pub(super) fn stops(ctx: &EmitContext<'_>, code: usize) -> BTreeSet<usize> {
    ctx.heap.rests.stops(ctx.bytecode, ctx.heap.origins, code)
}

/// The most fields of an object made here; the size of its block fits a class.
const MOST_FIELDS: usize = 8000;

/// What a region module needs besides the code of its functions.
pub(crate) struct HeapContext<'a> {
    /// The next global a place can use as a cache.
    next_cache: u32,
    /// The functions that can meet new objects.
    counting: &'a BTreeSet<usize>,
    /// The fields of dictionaries that can have a getter.
    getters: &'a BTreeSet<usize>,
    /// The functions that can leave a loop they do not run.
    leaving: &'a BTreeSet<usize>,
    /// The functions that only run a loop.
    loops: Range<usize>,
    handlers: &'a Handlers,
    pub(super) rests: &'a Rests,
    /// The functions that add items to a list they do not make.
    yielding: &'a BTreeSet<usize>,
    /// The functions that an error can leave.
    raising: &'a BTreeSet<usize>,
    pub(super) cut: &'a Cut,
    /// The functions that a sort can call, the one that calls them, and the one
    /// that sorts.
    comparers: &'a [Comparer],
    compare: u32,
    sort: u32,
    /// The stores into the heap emitted so far.
    stores: usize,
    /// Where the instructions of a function were before its calls were taken, if
    /// it has any.
    origins: &'a Origins,
    /// Where the functions emitted so far can be left.
    places: Vec<Place>,
    host: RegionHost,
}
