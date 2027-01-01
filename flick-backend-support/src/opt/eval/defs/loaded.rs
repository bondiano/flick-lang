//! What was asked for once, by key, where it stays.

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::HashMap;

use super::Hasher;

/// Answers by key. One that is there never moves, so that what an evaluation
/// borrows of it lasts while others are added.
pub(super) struct Loaded<T> {
    at: RefCell<HashMap<String, Option<usize>, Hasher>>,
    slots: Box<[OnceCell<Box<T>>]>,
    used: Cell<usize>,
}

impl<T> Loaded<T> {
    /// A table that takes no more than `capacity` answers.
    pub(super) fn new(capacity: usize) -> Self {
        Self {
            at: RefCell::default(),
            slots: (0..capacity).map(|_| OnceCell::new()).collect(),
            used: Cell::new(0),
        }
    }

    /// The answer for `key`, which `load` gives the first time, and whether
    /// this was that time.
    pub(super) fn get(&self, key: &str, load: impl FnOnce() -> Option<T>) -> (Option<&T>, bool) {
        let known = self.at.borrow().get(key).copied();
        let (at, is_new) = match known {
            Some(at) => (at, false),
            None => (self.add(key, load), true),
        };
        let found = at.and_then(|at| self.slots[at].get());
        (found.map(|answer| &**answer), is_new)
    }

    fn add(&self, key: &str, load: impl FnOnce() -> Option<T>) -> Option<usize> {
        let at = self.used.get();
        let slot = self.slots.get(at)?;
        let loaded = load().map(|answer| {
            // nothing else fills the slot: `load` asks no table
            let _ = slot.set(Box::new(answer));
            self.used.set(at + 1);
            at
        });
        self.at.borrow_mut().insert(key.to_owned(), loaded);
        loaded
    }
}
