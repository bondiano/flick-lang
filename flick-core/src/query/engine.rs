//! Answering queries of one revision, from any number of threads.

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, PoisonError};

#[cfg(feature = "native-project")]
use super::graph::Past;
use super::graph::{Answer, Gave, Graph, Kept, Read, State, Value};
use super::{Fingerprint, Kind, Query, Stopped, Values};

/// The providers of a program, by the names of their queries.
pub(crate) struct Providers<C: ?Sized>(Vec<Provider<C>>);

pub(super) struct Provider<C: ?Sized> {
    name: &'static str,
    version: u32,
    pub(super) kind: Kind,
    inline: bool,
    pub(super) same: fn(&Value, &Value) -> bool,
    pub(super) run: fn(&Reads<'_, C>, &str, bool) -> Result<Made, Stopped>,
    decode: fn(&C, &str, Vec<u8>) -> Option<Value>,
}

/// What a provider gave: the value, what tells it from another and, for a
/// run that saves, its bytes.
pub(super) struct Made {
    pub(super) value: Value,
    pub(super) told: Told,
    bytes: Option<Vec<u8>>,
}

pub(super) enum Told {
    By(Fingerprint),
    ByReads,
    ByComparing,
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
            same: |before, now| {
                let (before, now) = (before.downcast_ref(), now.downcast_ref());
                before
                    .zip(now)
                    .is_some_and(|(before, now)| Q::same(before, now))
            },
            run: |reads, key, saves| {
                let value = Q::run(reads, key)?;
                let told = if Q::COMPARED && !saves {
                    Told::ByComparing
                } else {
                    Q::fingerprint(&value).map_or(Told::ByReads, Told::By)
                };
                Ok(Made {
                    told,
                    bytes: saves.then(|| Q::encode(&value)).flatten(),
                    value: Arc::new(value),
                })
            },
            decode: |context, key, bytes| {
                Q::decode(context, key, bytes).map(|value| Arc::new(value) as Value)
            },
        });
        self
    }

    /// Whether `query` reads the world outside, so every run asks it.
    #[cfg(feature = "native-project")]
    pub(crate) fn is_input(&self, query: &str) -> bool {
        (self.0.iter()).any(|p| p.name == query && p.kind == Kind::Input)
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
    pub(super) graph: &'g Graph,
    providers: Providers<C>,
    /// The provider of each kind of the graph; none for a query of another
    /// compiler.
    kinds: Vec<Option<usize>>,
    pub(super) values: Option<&'g dyn Values>,
}

/// What a provider, or a request from outside, asks the graph through. The
/// graph records what a provider asks, in order.
pub(crate) struct Reads<'e, C: ?Sized> {
    pub(crate) context: &'e C,
    pub(super) engine: &'e Engine<'e, C>,
    pub(super) stop: Option<&'e AtomicBool>,
    /// Set once the provider is past where a stop may cancel what it asks.
    pub(super) begun: Cell<bool>,
    /// Runs no provider but those of inputs.
    pub(super) standing: bool,
    /// The node whose provider reads; none for a request from outside.
    pub(super) of: Option<u32>,
    pub(super) seen: RefCell<Vec<Read>>,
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
        let settled = state.settles.remove(&self.id);
        drop(state);
        if let Some(settled) = settled {
            settled.notify_all();
        }
    }
}

/// The current answer of a node, as far as someone wanted it.
struct Current {
    fingerprint: Fingerprint,
    value: Option<Value>,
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
    #[cfg(any(test, feature = "native-project"))]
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
            begun: Cell::new(false),
            standing: false,
            of: None,
            seen: RefCell::default(),
        }
    }

    pub(super) fn provider(&self, kind: u16) -> Option<&Provider<C>> {
        let at = self.kinds.get(usize::from(kind)).copied().flatten()?;
        self.providers.0.get(at)
    }

    /// Brings the node `id` up to date for `reads`, with its value if `want`.
    fn current(&self, reads: &Reads<'_, C>, id: u32, want: bool) -> Result<Current, Stopped> {
        let mut state = self.graph.lock();
        loop {
            if (reads.stop()).is_some_and(|stop| stop.load(Ordering::Relaxed)) {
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
            let settled = Arc::clone(state.settles.entry(id).or_default());
            state = settled.wait(state).unwrap_or_else(PoisonError::into_inner);
            #[cfg(test)]
            {
                state.woken += 1;
            }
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
            stop: reads.stop(),
            begun: Cell::new(false),
            standing: reads.standing,
            of: Some(id),
            seen: RefCell::default(),
        };
        self.refreshed(&within, id, kind, &key, before.as_ref(), value, want)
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
        before: Option<&Answer>,
        value: Option<Value>,
        want: bool,
    ) -> Result<Current, Stopped> {
        let revision = self.graph.revision;
        let provider = self.provider(kind).expect("a query with a provider");
        let old = value.clone();
        let mut because = None;
        let mut same = false;
        if let Some(answer) = before.filter(|answer| !answer.outdated) {
            same = answer.verified == revision
                || (provider.kind == Kind::Derived && {
                    because = within.first_changed(&answer.reads)?;
                    because.is_none()
                });
            let value = value.filter(|_| same).or_else(|| {
                let kept = answer.kept.as_ref().filter(|_| same && want)?;
                self.decoded(within.context, id, key, kept)
            });
            if same && (!want || value.is_some()) {
                let mut state = self.graph.lock();
                #[cfg(feature = "native-project")]
                if answer.verified != revision {
                    state.stands(kind, |stood| &mut stood.confirmed);
                }
                let node = &mut state.nodes[id as usize];
                node.value.clone_from(&value);
                let answer = node.answer.as_mut().expect("the answer of before");
                answer.verified = revision;
                answer.idle = 0;
                return Ok(Current {
                    fingerprint: answer.fingerprint,
                    value,
                });
            }
        }
        if because.is_some()
            && let Some(current) = self.earlier(within, id, key, because, want)?
        {
            return Ok(current);
        }
        if within.standing && provider.kind == Kind::Derived {
            return Err(Stopped::Unsettled);
        }
        // what validating read says nothing of what the provider reads now
        let own = Reads {
            begun: Cell::new(false),
            seen: RefCell::default(),
            ..*within
        };
        let made = (provider.run)(&own, key, self.values.is_some())?;
        let seen = own.seen.into_inner();
        let fingerprint = match made.told {
            Told::By(fingerprint) => fingerprint,
            Told::ByReads => self.of_reads(provider, key, &seen),
            Told::ByComparing => (before.zip(old.as_ref()))
                .filter(|(_, old)| (provider.same)(old, &made.value))
                .map_or_else(
                    || Fingerprint::of_parts([key.as_bytes(), &revision.to_le_bytes()]),
                    |(answer, _)| answer.fingerprint,
                ),
        };
        let kept = made.bytes.and_then(|bytes| {
            if provider.inline {
                return Some(Kept::Inline(bytes.into()));
            }
            self.values?.save(&bytes).map(Kept::Stored)
        });
        let changed = match before {
            Some(answer) if answer.fingerprint == fingerprint => answer.changed,
            _ => {
                // an answer told by its reads may be worked out again with
                // more of them, as a check that also lowers its module
                debug_assert!(
                    !same || matches!(made.told, Told::ByReads),
                    "`{}` of `{key}` answers the same reads otherwise",
                    provider.name
                );
                revision
            }
        };
        let mut state = self.graph.lock();
        let gave = Gave::after(before, fingerprint);
        #[cfg(feature = "native-project")]
        if self.graph.explains
            && gave == Gave::Changed
            && let Some(kept) = before.map(|answer| answer.kept.clone())
        {
            state.replaced.push((id, Past { value: old, kept }));
        }
        state.ran(id, because, gave);
        let answer = Answer {
            fingerprint,
            reads: seen.into(),
            kept,
            verified: revision,
            changed,
            outdated: false,
            idle: 0,
        };
        let keep = self.values.is_some() && provider.kind == Kind::Derived;
        state.nodes[id as usize].replace(answer, Some(Arc::clone(&made.value)), keep);
        Ok(Current {
            fingerprint,
            value: Some(made.value),
        })
    }

    /// The answer of an earlier revision whose reads are all as they were
    /// then, put in the place of the last one. The first read of a provider
    /// is always the same and each next one follows from those before it, so
    /// an older trace asks for nothing the provider would not ask for now.
    fn earlier(
        &self,
        within: &Reads<'_, C>,
        id: u32,
        key: &str,
        because: Option<u32>,
        want: bool,
    ) -> Result<Option<Current>, Stopped> {
        let older = self.graph.lock().nodes[id as usize].older.clone();
        for mut answer in older {
            if within.first_changed(&answer.reads)?.is_some() {
                continue;
            }
            let value = (answer.kept.as_ref().filter(|_| want))
                .and_then(|kept| self.decoded(within.context, id, key, kept));
            if want && value.is_none() {
                return Ok(None);
            }
            let revision = self.graph.revision;
            (answer.verified, answer.changed, answer.idle) = (revision, revision, 0);
            let fingerprint = answer.fingerprint;
            let mut state = self.graph.lock();
            #[cfg(feature = "native-project")]
            if self.graph.explains {
                let node = &state.nodes[id as usize];
                let was = Past {
                    value: node.value.clone(),
                    kept: node.answer.as_ref().and_then(|answer| answer.kept.clone()),
                };
                state.replaced.push((id, was));
            }
            state.ran(id, because, Gave::Returned);
            state.nodes[id as usize].replace(answer, value.clone(), true);
            drop(state);
            return Ok(Some(Current { fingerprint, value }));
        }
        Ok(None)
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

    /// The value an earlier process left as `kept`.
    fn decoded(&self, context: &C, id: u32, key: &str, kept: &Kept) -> Option<Value> {
        let kind = self.graph.lock().nodes[id as usize].kind;
        let value = (self.provider(kind)?.decode)(context, key, self.load(kept)?)?;
        #[cfg(feature = "native-project")]
        (self.graph.lock()).stands(kind, |stood| &mut stood.loaded);
        Some(value)
    }

    fn load(&self, kept: &Kept) -> Option<Vec<u8>> {
        match kept {
            Kept::Inline(bytes) => Some(bytes.to_vec()),
            Kept::Stored(id) => self.values?.load(id),
        }
    }
}

impl<'e, C: ?Sized> Reads<'e, C> {
    /// The same request for an answer that stands as an earlier revision left
    /// it, which costs a look at its inputs. Any other ends it with
    /// [`Stopped::Unsettled`].
    pub(crate) fn standing(mut self) -> Self {
        self.standing = true;
        self
    }

    /// From here on a stop cancels nothing that this provider asks: for one
    /// that runs to its end with or without the answers.
    pub(crate) fn run_to_end(&self) {
        self.begun.set(true);
    }

    /// What cancels the next request.
    fn stop(&self) -> Option<&'e AtomicBool> {
        self.stop.filter(|_| !self.begun.get())
    }

    pub(crate) fn get<Q: Query<C>>(&self, key: &str) -> Result<Arc<Q::Value>, Stopped> {
        let value = (self.read::<Q>(key, true)?.value).expect("a wanted value");
        let value: Arc<dyn Any + Send + Sync> = value;
        Ok(value.downcast().expect("the value of the query's own type"))
    }

    /// The answer now, which the caller does not depend on: nothing records
    /// that it was read.
    pub(crate) fn peek<Q: Query<C>>(&self, key: &str) -> Result<Arc<Q::Value>, Stopped> {
        let asked = Reads {
            standing: self.standing,
            ..self.engine.ask(self.context, self.stop())
        };
        asked.get::<Q>(key)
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
        let mut left = reads.iter();
        loop {
            // most reads are up to date by now, and one look at the graph
            // passes them all
            let state = self.engine.graph.lock();
            let next = left.find_map(|read| {
                let node = &state.nodes[read.node as usize];
                let answer = (node.answer.as_ref()).filter(|answer| {
                    !node.running && answer.verified == self.engine.graph.revision
                });
                match answer {
                    Some(answer) if answer.fingerprint == read.fingerprint => None,
                    Some(_) => Some((read, None)),
                    None => Some((read, Some(node.kind))),
                }
            });
            drop(state);
            let Some((read, kind)) = next else {
                return Ok(None);
            };
            let Some(kind) = kind else {
                return Ok(Some(read.node));
            };
            if self.engine.provider(kind).is_none()
                || self.engine.current(self, read.node, false)?.fingerprint != read.fingerprint
            {
                return Ok(Some(read.node));
            }
        }
    }
}
