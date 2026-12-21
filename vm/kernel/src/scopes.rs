//! Shared C0–C6 scope ownership types, finalizers, and synchronous teardown.

use std::collections::{BTreeSet, VecDeque};
use std::mem;

use flick_vm_core::{CauseToken, Error, ObjectId, Value};

use crate::kernel_heap::KernelHeap;
use crate::value::KernelValue;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum OwnerPhase {
    Open,
    Closing,
    Finalizing,
    Closed,
}

pub enum OwnerHook {
    StopFiberGroup(usize),
}

pub enum Finalizer<V = Value, Id = ObjectId> {
    Task {
        task: V,
        services: Vec<V>,
    },
    WithCause {
        func: V,
        services: Vec<V>,
    },
    WithExit {
        func: V,
        services: Vec<V>,
    },
    Release {
        value: V,
        release_fn: V,
        services: Vec<V>,
    },
    CloseChildOwner(usize),
    ReleaseMemo {
        memo_id: usize,
        layer_id: Id,
        entry_owner: usize,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ClosePhase {
    Hooks,
    Children,
    PostHooks,
    Finalizers,
}

pub struct OwnerState<V = Value, C = CauseToken, Id = ObjectId> {
    pub phase: OwnerPhase,
    pub exit_cause: Option<C>,
    pub hooks: VecDeque<OwnerHook>,
    pub children: BTreeSet<usize>,
    pub watchers: usize,
    pub close_waiter: Option<usize>,
    pub finalizers: Vec<Finalizer<V, Id>>,
    pub arenas: Vec<V>,
    /// Each pool the owner has leased from: its arena, its first slot, and
    /// the first slot's handle, so the owner's close can return its slots.
    pub pools: Vec<(Id, usize, V)>,
}

impl<V, C, Id> Default for OwnerState<V, C, Id> {
    fn default() -> Self {
        Self {
            phase: OwnerPhase::Open,
            exit_cause: None,
            hooks: VecDeque::new(),
            children: BTreeSet::new(),
            watchers: 0,
            close_waiter: None,
            finalizers: Vec::new(),
            arenas: Vec::new(),
            pools: Vec::new(),
        }
    }
}

impl<V, C, Id> OwnerState<V, C, Id> {
    pub fn is_open(&self) -> bool {
        self.phase == OwnerPhase::Open
    }

    pub fn is_closing_or_closed(&self) -> bool {
        self.phase != OwnerPhase::Open
    }

    pub fn is_finalizing(&self) -> bool {
        self.phase == OwnerPhase::Finalizing
    }

    pub fn is_finalizing_or_closed(&self) -> bool {
        matches!(self.phase, OwnerPhase::Finalizing | OwnerPhase::Closed)
    }

    pub fn is_closed(&self) -> bool {
        self.phase == OwnerPhase::Closed
    }
}

pub enum BracketOutcome<V = Value, C = CauseToken> {
    Success(V),
    Failure(C),
}

pub enum ScopeOutcome<V = Value, B = (), Discard = (), C = CauseToken, Id = ObjectId> {
    Normal {
        binding: Option<B>,
        value: V,
    },
    Failure(C),
    Discard(Box<Discard>),
    ChildClose {
        parent: Box<ClosingScopeState<V, B, Discard, C, Id>>,
        inherited_exit: Option<C>,
    },
}

pub struct ClosingScopeState<V = Value, B = (), Discard = (), C = CauseToken, Id = ObjectId> {
    pub owner: usize,
    pub previous: usize,
    pub phase: ClosePhase,
    pub remaining: Vec<Finalizer<V, Id>>,
    pub outcome: ScopeOutcome<V, B, Discard, C, Id>,
    pub exit_override: Option<C>,
    pub finalizer_failure: Option<C>,
    pub elect_on_fail: bool,
    pub saved_mask: usize,
    pub masked: bool,
}

/// Pushes every owned heap root held by `finalizer` into `roots`.
pub fn finalizer_roots<V: KernelValue, Id>(finalizer: Finalizer<V, Id>, roots: &mut Vec<V>) {
    match finalizer {
        Finalizer::Task { task: r, services }
        | Finalizer::WithCause { func: r, services }
        | Finalizer::WithExit { func: r, services } => {
            r.push_roots(roots);
            roots.extend(services);
        }
        Finalizer::Release {
            value,
            release_fn,
            services,
        } => {
            value.push_roots(roots);
            release_fn.push_roots(roots);
            roots.extend(services);
        }
        Finalizer::CloseChildOwner(_) | Finalizer::ReleaseMemo { .. } => {}
    }
}

/// Returns whether closing `owner` requires asynchronous hook, child, watcher,
/// finalizer, or extra mirror work.
pub fn owner_needs_async_close<V, C, Id>(
    owners: &[OwnerState<V, C, Id>],
    owner: usize,
    has_extra_work: bool,
) -> bool {
    let o = &owners[owner];
    !o.is_closed()
        && (!o.hooks.is_empty()
            || !o.children.is_empty()
            || o.watchers > 0
            || !o.finalizers.is_empty()
            || has_extra_work)
}

/// Retires `owner`, detaching all bound arenas and releasing all retained
/// finalizers, exit cause, and arena objects cleanly.
pub fn close_owner_sync<H: KernelHeap>(
    heap: &mut H,
    owners: &mut [OwnerState<H::Val, H::Cause, H::Id>],
    owner: usize,
) -> Result<(), Error> {
    let state = &mut owners[owner];
    if state.is_closed() {
        return Ok(());
    }
    state.phase = OwnerPhase::Closed;
    state.hooks.clear();
    state.children.clear();
    state.close_waiter = None;
    let mut roots = mem::take(&mut state.arenas);
    let pools = mem::take(&mut state.pools);
    let exit_cause = state.exit_cause.take();
    let finalizers = mem::take(&mut state.finalizers);
    let mut detached = Vec::new();
    let mut failure = None;
    // the slots go back before an arena of this owner closes
    let mut slots = Vec::with_capacity(pools.len());
    for (_, _, slot) in pools {
        if let Err(err) = heap.k_pool_reclaim(&slot, owner) {
            failure.get_or_insert(err);
        }
        slots.push(slot);
    }
    for root in &roots {
        if let Err(err) = heap.k_arena_close(root, &mut detached) {
            failure.get_or_insert(err);
        }
    }
    roots.extend(slots);
    if let Some(c) = exit_cause {
        roots.push(heap.k_cause_to_val(c));
    }
    for fin in finalizers {
        finalizer_roots(fin, &mut roots);
    }
    roots.extend(detached);
    let released = heap.k_drop_values(roots);
    failure.map_or(released, Err)
}
