//! Shared C0–C6 scope ownership types, finalizers, and synchronous teardown.

use std::collections::{BTreeSet, VecDeque};
use std::mem;

use flick_vm_core::{CauseToken, Data, Error, Heap, ObjectId, Value};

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

pub enum Finalizer<V> {
    Task {
        task: V,
        services: Vec<Value>,
    },
    WithCause {
        func: V,
        services: Vec<Value>,
    },
    WithExit {
        func: V,
        services: Vec<Value>,
    },
    Release {
        value: Value,
        release_fn: V,
        services: Vec<Value>,
    },
    CloseChildOwner(usize),
    ReleaseMemo {
        memo_id: usize,
        layer_id: ObjectId,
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

pub struct OwnerState<V> {
    pub phase: OwnerPhase,
    pub exit_cause: Option<CauseToken>,
    pub hooks: VecDeque<OwnerHook>,
    pub children: BTreeSet<usize>,
    pub watchers: usize,
    pub close_waiter: Option<usize>,
    pub finalizers: Vec<Finalizer<V>>,
    pub arenas: Vec<Value>,
}

impl<V> Default for OwnerState<V> {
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
        }
    }
}

impl<V> OwnerState<V> {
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

pub enum BracketOutcome<V> {
    Success(V),
    Failure(CauseToken),
}

pub enum ScopeOutcome<V, B, Discard> {
    Normal {
        binding: Option<B>,
        value: V,
    },
    Failure(CauseToken),
    Discard(Box<Discard>),
    ChildClose {
        parent: Box<ClosingScopeState<V, B, Discard>>,
        inherited_exit: Option<CauseToken>,
    },
}

pub struct ClosingScopeState<V, B, Discard> {
    pub owner: usize,
    pub previous: usize,
    pub phase: ClosePhase,
    pub remaining: Vec<Finalizer<V>>,
    pub outcome: ScopeOutcome<V, B, Discard>,
    pub exit_override: Option<CauseToken>,
    pub finalizer_failure: Option<CauseToken>,
    pub elect_on_fail: bool,
    pub saved_mask: usize,
    pub masked: bool,
}

/// Pushes every owned heap root held by `finalizer` into `roots`.
pub fn finalizer_roots<V: KernelValue>(finalizer: Finalizer<V>, roots: &mut Vec<Value>) {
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
            roots.push(value);
            release_fn.push_roots(roots);
            roots.extend(services);
        }
        Finalizer::CloseChildOwner(_) | Finalizer::ReleaseMemo { .. } => {}
    }
}

/// Returns whether closing `owner` requires asynchronous hook, child, watcher,
/// finalizer, or extra mirror work.
pub fn owner_needs_async_close<V>(
    owners: &[OwnerState<V>],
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
pub fn close_owner_sync<V: KernelValue>(
    heap: &mut Heap,
    owners: &mut [OwnerState<V>],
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
    let exit_cause = state.exit_cause.take();
    let finalizers = mem::take(&mut state.finalizers);
    let mut detached = Vec::new();
    let mut failure = None;
    for root in &roots {
        let Value::Object(token) = root else {
            failure.get_or_insert(Error::ExpectedArena);
            continue;
        };
        match heap.object_mut(token.id()).map(|obj| &mut obj.data) {
            Ok(Data::Arena { contents, .. }) => detached.append(contents),
            Ok(_) => {
                failure.get_or_insert(Error::ExpectedArena);
            }
            Err(error) => {
                failure.get_or_insert(error);
            }
        }
    }
    if let Some(c) = exit_cause {
        roots.push(c.into_value());
    }
    for fin in finalizers {
        finalizer_roots(fin, &mut roots);
    }
    roots.extend(detached);
    let released = heap.drop_values(roots);
    failure.map_or(released, Err)
}
