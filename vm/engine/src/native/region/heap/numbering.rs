//! The numbers in the code of a module, which the next module of a program keeps.
//!
//! A function that did not change is the same code then, and Cranelift knows that
//! it has compiled it.

use std::collections::BTreeMap;

use super::super::layout::GL_CACHE_BASE;
use super::numbers::NumberOp;

/// The code of no function.
const NO_FUNCTION: usize = usize::MAX;

#[derive(Default)]
pub(crate) struct Numbering {
    /// The Wasm globals after those that every module has.
    slots: Numbers,
    exits: Numbers,
    /// The strings that `text` makes or tests for.
    pub(super) literals: Vec<String>,
    /// What `number` computes.
    pub(super) ops: Vec<NumberOp>,
}

#[derive(Default)]
struct Numbers(BTreeMap<(usize, usize), usize>);

impl Numbers {
    fn of(&mut self, key: (usize, usize)) -> usize {
        let next = self.0.len();
        *self.0.entry(key).or_insert(next)
    }
}

impl Numbering {
    /// The Wasm global that has the value of the global `id` of the program.
    pub(super) fn global(&mut self, id: usize) -> u32 {
        self.slot((NO_FUNCTION, id))
    }

    /// The Wasm global for the budget of hot intrinsics.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(super) fn budget(&mut self) -> u32 {
        self.slot((NO_FUNCTION, NO_FUNCTION))
    }

    /// The Wasm global of the cache number `nth` in the function `code`.
    pub(super) fn cache(&mut self, code: usize, nth: usize) -> u32 {
        self.slot((code, nth))
    }

    /// The number of a way out of the function `code`.
    pub(super) fn exit(&mut self, code: usize, exit: usize) -> usize {
        self.exits.of((code, exit))
    }

    /// Whether each Wasm global is a cache, in the order of the module.
    pub(super) fn are_caches(&self) -> Vec<bool> {
        let mut are_caches = vec![false; self.slots.0.len()];
        for (&(code, _), &at) in &self.slots.0 {
            are_caches[at] = code != NO_FUNCTION;
        }
        are_caches
    }

    fn slot(&mut self, key: (usize, usize)) -> u32 {
        GL_CACHE_BASE + u32::try_from(self.slots.of(key)).expect("indices fit u32")
    }
}
