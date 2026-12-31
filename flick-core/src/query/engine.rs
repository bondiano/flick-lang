//! Answering queries of one revision, from any number of threads.

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, PoisonError};

use super::graph::{Answer, Graph, Kept, Read, State, Value};
use super::{Fingerprint, Kind, Query, Stopped, Values};
use crate::parallel::parallel;

/// The providers of a program, by the names of their queries.
pub(crate) struct Providers<C: ?Sized>(Vec<Provider<C>>);

struct Provider<C: ?Sized> {
    name: &'static str,
    version: u32,
    kind: Kind,
    inline: bool,
    run: fn(&Reads<'_, C>, &str, bool) -> Result<Made, Stopped>,
    decode: fn(&C, &str, &[u8]) -> Option<Value>,
}

/// What a provider gave: the value, its fingerprint and, for a run that
/// saves, its bytes.
struct Made {
    value: Value,
    fingerprint: Option<Fingerprint>,
    bytes: Option<Vec<u8>>,
}

impl<C: ?Sized> Providers<C> {
    pub(crate) const fn new() -> Self {
        Self(Vec::new())
    }

    pub(crate) fn with<Q: Query<C>>(mut self) -> Self {
        debug_assert!(
            self.0.iter().all(|p| p.name != Q::NAME),
            "{} twice",
            Q::NAME
        );
        self.0.push(Provider {
            name: Q::NAME,
            version: Q::VERSION,
            kind: Q::KIND,
            inline: Q::INLINE,
            run: |reads, key, encode| {
                let value = Q::run(reads, key)?;
                Ok(Made {
                    fingerprint: Q::fingerprint(&value),
                    bytes: encode.then(|| Q::encode(&value)).flatten(),
                    value: Arc::new(value),
                })
            },
            decode: |context, key, bytes| {
                Q::decode(context, key, bytes).map(|value| Arc::new(value) as Value)
            },
        });
        self
    }

    /// The provider of each kind of `state`, which learns those it has not.
    pub(super) fn adopt(&self, state: &mut State) -> Vec<Option<usize>> {
        let known: Vec<u16> = self
            .0
            .iter()
            .map(|p| state.kind(p.name, p.version))
            .collect();
        (0..state.kinds.len())
            .map(|kind| known.iter().position(|&k| usize::from(k) == kind))
            .collect()
    }
}

/// One revision of a [`Graph`]: every query sees the same inputs, and one
/// that several threads ask for runs once.
pub(crate) struct Engine<'g, C: ?Sized> {
    graph: &'g Graph,
    providers: Providers<C>,
    /// The provider of each kind of the graph; none for a query of another
    /// compiler.
    kinds: Vec<Option<usize>>,
    values: Option<&'g dyn Values>,
}

/// What a provider, or a request from outside, asks the graph through. The
/// graph records what a provider asks, in order.
pub(crate) struct Reads<'e, C: ?Sized> {
    pub(crate) context: &'e C,
    engine: &'e Engine<'e, C>,
    stop: Option<&'e AtomicBool>,
    /// The node whose provider reads; none for a request from outside.
    of: Option<u32>,
    seen: RefCell<Vec<Read>>,
    volatile: Cell<bool>,
}

/// Clears what a node says while its provider runs, also when that panics.
struct Running<'e> {
    graph: &'e Graph,
    id: u32,
}

impl Drop for Running<'_> {
    fn drop(&mut self) {
        let mut state = self.graph.lock();
        state.nodes[self.id as usize].running = false;
        state.waiting.remove(&self.id);
        drop(state);
        self.graph.settled.notify_all();
    }
}

/// The current answer of a node, as far as someone wanted it.
struct Current {
    fingerprint: Fingerprint,
    value: Option<Value>,
    volatile: bool,
}

impl<'g, C: ?Sized> Engine<'g, C> {
    pub(super) const fn new(
        graph: &'g Graph,
        providers: Providers<C>,
        kinds: Vec<Option<usize>>,
    ) -> Self {
        Self {
            graph,
            providers,
            kinds,
            values: None,
        }
    }

    /// Takes the values of earlier processes from `values` and gives it those
    /// of this one.
    pub(crate) const fn keep_in(mut self, values: &'g dyn Values) -> Self {
        self.values = Some(values);
        self
    }

    /// A request from outside, which ends with [`Stopped::Cancelled`] at the
    /// next query once `stop` is set.
    pub(crate) fn ask<'e>(&'e self, context: &'e C, stop: Option<&'e AtomicBool>) -> Reads<'e, C> {
        Reads {
            context,
            engine: self,
            stop,
            of: None,
            seen: RefCell::default(),
            volatile: Cell::new(false),
        }
    }

    fn provider(&self, kind: u16) -> Option<&Provider<C>> {
        let at = self.kinds.get(usize::from(kind)).copied().flatten()?;
        self.providers.0.get(at)
    }

    /// Brings the node `id` up to date for `reads`, with its value if `want`.
    fn current(&self, reads: &Reads<'_, C>, id: u32, want: bool) -> Result<Current, Stopped> {
        let mut state = self.graph.lock();
        loop {
            if reads.stop.is_some_and(|stop| stop.load(Ordering::Relaxed)) {
                return Err(Stopped::Cancelled);
            }
            let node = &state.nodes[id as usize];
            if !node.running {
                if let Some(answer) = &node.answer
                    && answer.verified == self.graph.revision
                    && (!want || node.value.is_some())
                {
                    return Ok(Current {
                        fingerprint: answer.fingerprint,
                        value: node.value.clone(),
                        volatile: answer.volatile,
                    });
                }
                break;
            }
            if let Some(of) = reads.of {
                if let Some(circle) = state.circle(of, id) {
                    return Err(Stopped::Cycle(circle));
                }
                state.waiting.insert(of, id);
            }
            state = (self.graph.settled.wait(state)).unwrap_or_else(PoisonError::into_inner);
        }
        if let Some(of) = reads.of {
            state.waiting.insert(of, id);
        }
        let node = &mut state.nodes[id as usize];
        node.running = true;
        let (kind, key) = (node.kind, Arc::clone(&node.key));
        let (before, value) = (node.answer.clone(), node.value.clone());
        drop(state);
        // settles the node on every way out, after the answer is in place
        let _running = Running {
            graph: self.graph,
            id,
        };
        let within = Reads {
            context: reads.context,
            engine: self,
            stop: reads.stop,
            of: Some(id),
            seen: RefCell::default(),
            volatile: Cell::new(false),
        };
        self.refreshed(&within, id, kind, &key, before, value, want)
    }

    /// The answer of a node this thread holds: the one of `before` if its
    /// reads are as they were, else a new one.
    #[allow(clippy::too_many_arguments)]
    fn refreshed(
        &self,
        within: &Reads<'_, C>,
        id: u32,
        kind: u16,
        key: &str,
        before: Option<Answer>,
        value: Option<Value>,
        want: bool,
    ) -> Result<Current, Stopped> {
        let revision = self.graph.revision;
        let provider = self.provider(kind).expect("a query with a provider");
        let mut because = None;
        let mut same = false;
        if let Some(answer) = before.as_ref().filter(|answer| !answer.outdated) {
            same = answer.verified == revision
                || (provider.kind == Kind::Derived && {
                    because = within.first_changed(&answer.reads)?;
                    because.is_none()
                });
            let value = value.filter(|_| same).or_else(|| {
                let kept = answer.kept.as_ref().filter(|_| same && want)?;
                (provider.decode)(within.context, key, &self.load(kept)?)
            });
            if same && (!want || value.is_some()) {
                let mut state = self.graph.lock();
                let node = &mut state.nodes[id as usize];
                node.value.clone_from(&value);
                let answer = node.answer.as_mut().expect("the answer of before");
                answer.verified = revision;
                answer.idle = 0;
                return Ok(Current {
                    fingerprint: answer.fingerprint,
                    value,
                    volatile: answer.volatile,
                });
            }
        }
        // what validating read says nothing of what the provider reads now
        let own = Reads {
            seen: RefCell::default(),
            volatile: Cell::new(provider.kind == Kind::Volatile),
            ..*within
        };
        let made = (provider.run)(&own, key, self.values.is_some())?;
        let volatile = own.volatile.get();
        let seen = own.seen.into_inner();
        let fingerprint = (made.fingerprint).unwrap_or_else(|| self.of_reads(provider, key, &seen));
        let kept = made.bytes.filter(|_| !volatile).and_then(|bytes| {
            if provider.inline {
                return Some(Kept::Inline(bytes.into()));
            }
            self.values?.save(&bytes).map(Kept::Stored)
        });
        let changed = match &before {
            Some(answer) if answer.fingerprint == fingerprint => answer.changed,
            _ => {
                debug_assert!(
                    !same,
                    "`{}` of `{key}` answers the same reads otherwise",
                    provider.name
                );
                revision
            }
        };
        let mut state = self.graph.lock();
        state.ran.push((id, because));
        let node = &mut state.nodes[id as usize];
        node.value = Some(Arc::clone(&made.value));
        node.answer = Some(Answer {
            fingerprint,
            reads: seen.into(),
            kept,
            verified: revision,
            changed,
            outdated: false,
            volatile,
            idle: 0,
        });
        Ok(Current {
            fingerprint,
            value: Some(made.value),
            volatile,
        })
    }

    /// The fingerprint of an answer that stands for all its reads.
    fn of_reads(&self, provider: &Provider<C>, key: &str, seen: &[Read]) -> Fingerprint {
        let version = provider.version.to_le_bytes();
        let state = self.graph.lock();
        let own = [provider.name.as_bytes(), &version, key.as_bytes()];
        Fingerprint::of_parts(own.into_iter().chain(seen.iter().flat_map(|read| {
            let node = &state.nodes[read.node as usize];
            let kind = &state.kinds[usize::from(node.kind)].0;
            [kind.as_bytes(), node.key.as_bytes(), &read.fingerprint.0]
        })))
    }

    fn load(&self, kept: &Kept) -> Option<Vec<u8>> {
        match kept {
            Kept::Inline(bytes) => Some(bytes.to_vec()),
            Kept::Stored(id) => self.values?.load(id),
        }
    }
}

impl<C: ?Sized + Sync> Engine<'_, C> {
    /// The answers of `keys` in their order, worked out on the available
    /// cores. Keys whose queries read each other's go last to first read.
    pub(crate) fn all<Q: Query<C>>(
        &self,
        context: &C,
        stop: Option<&AtomicBool>,
        keys: &[&str],
    ) -> Vec<Result<Arc<Q::Value>, Stopped>> {
        let items: Vec<usize> = (0..keys.len()).collect();
        parallel(&items, |i| self.ask(context, stop).get::<Q>(keys[i]))
    }
}

impl<C: ?Sized> Reads<'_, C> {
    pub(crate) fn get<Q: Query<C>>(&self, key: &str) -> Result<Arc<Q::Value>, Stopped> {
        let value = (self.read::<Q>(key, true)?.value).expect("a wanted value");
        let value: Arc<dyn Any + Send + Sync> = value;
        Ok(value.downcast().expect("the value of the query's own type"))
    }

    /// Reads whether the answer is another without its value, which stays
    /// where an earlier process left it.
    pub(crate) fn fingerprint<Q: Query<C>>(&self, key: &str) -> Result<Fingerprint, Stopped> {
        Ok(self.read::<Q>(key, false)?.fingerprint)
    }

    fn read<Q: Query<C>>(&self, key: &str, want: bool) -> Result<Current, Stopped> {
        let id = {
            let mut state = self.engine.graph.lock();
            let kind = state.kind(Q::NAME, Q::VERSION);
            state.node(kind, key)
        };
        let current = self.engine.current(self, id, want)?;
        if current.volatile {
            self.volatile.set(true);
        }
        let mut seen = self.seen.borrow_mut();
        // one revision answers a repeated question alike
        if self.of.is_some() && seen.iter().all(|read| read.node != id) {
            seen.push(Read {
                node: id,
                fingerprint: current.fingerprint,
            });
        }
        Ok(current)
    }

    /// The first of `reads` that no longer has its fingerprint. Those after
    /// it are not looked at: a new run may not read them.
    fn first_changed(&self, reads: &[Read]) -> Result<Option<u32>, Stopped> {
        for read in reads {
            let kind = self.engine.graph.lock().nodes[read.node as usize].kind;
            if self.engine.provider(kind).is_none()
                || self.engine.current(self, read.node, false)?.fingerprint != read.fingerprint
            {
                return Ok(Some(read.node));
            }
        }
        Ok(None)
    }
}
