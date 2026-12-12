//! Worlds: a process holds one for each set of implicit packages its projects
//! build in, so that an editor serves projects that declare different `std`
//! releases. What the compiler derives from the built-in modules is kept for
//! each world ([`PerWorld`]). A thread works in one world at a time, the first
//! one until it enters another; a thread another one starts enters its
//! parent's.

use std::cell::Cell;
use std::sync::OnceLock;

/// How many worlds a process holds.
// shortcut: each world stays for the process; let an editor drop the
// worlds of projects it closed when more than this many releases meet
pub const MAX: usize = 16;

/// A world of this process.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct World(pub(crate) usize);

impl World {
    /// The world every thread starts in: a command's only one.
    pub const FIRST: World = World(0);
}

thread_local! {
    static CURRENT: Cell<usize> = const { Cell::new(0) };
}

/// The world this thread works in.
pub fn current_world() -> World {
    World(CURRENT.get())
}

/// Makes `world` the one this thread works in.
pub fn enter_world(world: World) {
    CURRENT.set(world.0);
}

/// A value for each world, made the first time a thread of that world asks.
pub struct PerWorld<T>([OnceLock<T>; MAX]);

impl<T> PerWorld<T> {
    pub const fn new() -> Self {
        PerWorld([const { OnceLock::new() }; MAX])
    }

    /// The value of the current world, made by `make` the first time.
    pub fn get_or_init(&self, make: impl FnOnce() -> T) -> &T {
        self.0[CURRENT.get()].get_or_init(make)
    }

    /// The value of the current world, if it was made.
    pub fn get(&self) -> Option<&T> {
        self.0[CURRENT.get()].get()
    }

    /// Sets the value of the current world; gives `value` back once it is set.
    pub fn set(&self, value: T) -> Result<(), T> {
        self.set_in(current_world(), value)
    }

    /// Sets the value of `world`; gives `value` back once it is set.
    pub fn set_in(&self, world: World, value: T) -> Result<(), T> {
        self.0[world.0].set(value)
    }
}

impl<T> Default for PerWorld<T> {
    fn default() -> Self {
        Self::new()
    }
}
