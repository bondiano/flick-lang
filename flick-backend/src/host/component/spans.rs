//! The host's side of the spans: its clock, and who listens.

use std::result;
use std::time::{Duration, Instant};

use wasmtime::{Error, ResourceLimiter, Result, Store};

use super::cpu::thread_time;
use super::{State, bindings};
use crate::CallTimings;
use crate::spans::{SpanLog, SpanReport};

/// A call that somebody listens to, from the moment its state was made.
pub(super) struct Listener {
    log: SpanLog,
    since: Instant,
}

impl Listener {
    pub(super) fn new() -> Self {
        Self {
            log: SpanLog::default(),
            since: Instant::now(),
        }
    }

    /// The guest starts: what came before is no part of its call.
    pub(super) fn start(&mut self, called: Instant) {
        self.since = called;
    }

    /// It returned after `guest`, which the phases then add up to.
    pub(super) fn end(self, guest: Duration) -> SpanReport {
        self.log.end(guest)
    }
}

/// Runs the guest in `call`, and writes down in `timed` how long and where.
pub(super) fn measured<T>(
    store: &mut Store<State>,
    timed: &mut CallTimings,
    call: impl FnOnce(&mut Store<State>) -> T,
) -> T {
    let ran = thread_time();
    let called = Instant::now();
    if let Some(listener) = &mut store.data_mut().listener {
        listener.start(called);
    }
    let result = call(store);
    timed.guest = called.elapsed();
    timed.cpu = ran.and_then(|ran| thread_time()?.checked_sub(ran));
    let listener = store.data_mut().listener.take();
    timed.spans = listener.map(|listener| listener.end(timed.guest));
    result
}

impl State {
    /// Tells the log of this call, if there is one.
    fn told<T: Default>(
        &mut self,
        tell: impl FnOnce(&mut SpanLog, Duration) -> result::Result<T, &'static str>,
    ) -> Result<T> {
        let Some(listener) = &mut self.listener else {
            return Ok(T::default());
        };
        tell(&mut listener.log, listener.since.elapsed()).map_err(|why| {
            self.violation = Some(why.into());
            Error::msg(why)
        })
    }
}

impl bindings::flick::backend::spans::Host for State {
    fn begin(&mut self, phases: Vec<String>, counters: Vec<String>) -> Result<bool> {
        self.told(|log, now| log.begin(phases, counters, now).map(|()| true))
    }

    fn enter(&mut self, phase: u32) -> Result<()> {
        self.told(|log, now| log.enter(phase, now))
    }

    fn leave(&mut self) -> Result<()> {
        self.told(SpanLog::leave)
    }

    fn count(&mut self, counter: u32, amount: u64) -> Result<()> {
        self.told(|log, _| log.count(counter, amount))
    }
}

/// The limits of the call, with the growth they allow told to its log.
impl ResourceLimiter for State {
    fn memory_growing(
        &mut self,
        current: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> Result<bool> {
        let grows = self.limits.memory_growing(current, desired, maximum)?;
        if grows && let Some(listener) = &mut self.listener {
            let bytes = u64::try_from(desired.saturating_sub(current)).unwrap_or(u64::MAX);
            listener.log.grew(bytes);
        }
        Ok(grows)
    }

    fn table_growing(
        &mut self,
        current: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> Result<bool> {
        self.limits.table_growing(current, desired, maximum)
    }

    fn memory_grow_failed(&mut self, error: Error) -> Result<()> {
        self.limits.memory_grow_failed(error)
    }

    fn table_grow_failed(&mut self, error: Error) -> Result<()> {
        self.limits.table_grow_failed(error)
    }

    fn instances(&self) -> usize {
        self.limits.instances()
    }

    fn tables(&self) -> usize {
        self.limits.tables()
    }

    fn memories(&self) -> usize {
        self.limits.memories()
    }
}
