//! The phases of one call of a backend, timed by the host.

use std::time::Duration;

use crate::bindings::flick::backend::spans as host;

/// Where a backend says what it works on. It learns nothing about time.
pub trait Spans {
    /// Names the phases and the counters of this call. False when nobody
    /// listens, and then nothing else is to be reported.
    fn begin(&self, phases: &[&str], counters: &[&str]) -> bool;
    fn enter(&self, phase: u32);
    fn leave(&self);
    fn count(&self, counter: u32, amount: u64);
}

/// Nobody listens.
impl Spans for () {
    fn begin(&self, _: &[&str], _: &[&str]) -> bool {
        false
    }

    fn enter(&self, _: u32) {}

    fn leave(&self) {}

    fn count(&self, _: u32, _: u64) {}
}

/// The host that called this component. Only a component has one.
pub struct Caller;

impl Spans for Caller {
    fn begin(&self, phases: &[&str], counters: &[&str]) -> bool {
        let owned = |names: &[&str]| {
            names
                .iter()
                .map(|&name| name.to_owned())
                .collect::<Vec<_>>()
        };
        host::begin(&owned(phases), &owned(counters))
    }

    fn enter(&self, phase: u32) {
        host::enter(phase);
    }

    fn leave(&self) {
        host::leave();
    }

    fn count(&self, counter: u32, amount: u64) {
        host::count(counter, amount);
    }
}

/// What one phase took itself, without the phases inside it.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct PhaseTime {
    pub name: String,
    /// How often it began.
    pub spans: u64,
    pub own: Duration,
    /// By how much the memory grew in it. Memory is reused and never given
    /// back, so this is the phase that needed more than all before it.
    pub grown: u64,
}

impl PhaseTime {
    fn add(&mut self, other: &Self) {
        self.spans += other.spans;
        self.own += other.own;
        self.grown = self.grown.saturating_add(other.grown);
    }
}

/// Where a whole call went: its phases, and what was in none.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct SpanReport {
    pub phases: Vec<PhaseTime>,
    /// Outside every phase. Its name is empty.
    pub rest: PhaseTime,
    pub counters: Vec<(String, u64)>,
}

impl SpanReport {
    /// The own times together, which is the time of the call.
    #[must_use]
    pub fn total(&self) -> Duration {
        self.phases.iter().map(|phase| phase.own).sum::<Duration>() + self.rest.own
    }

    /// Adds another call of the same component, which may name other phases.
    pub fn add(&mut self, other: Self) {
        self.rest.add(&other.rest);
        for phase in other.phases {
            match self.phases.iter_mut().find(|own| own.name == phase.name) {
                Some(own) => own.add(&phase),
                None => self.phases.push(phase),
            }
        }
        for (name, amount) in other.counters {
            match self.counters.iter_mut().find(|(own, _)| *own == name) {
                Some((_, own)) => *own = own.saturating_add(amount),
                None => self.counters.push((name, amount)),
            }
        }
    }
}

/// How many phases, counters, and phases inside each other a call may have,
/// and how long a name is. What a component says is not trusted.
const MOST: usize = 64;

/// The events of one call, each with the time since the call began. All time
/// between two events belongs to the phase that is innermost there.
#[derive(Debug, Default)]
pub struct SpanLog {
    report: SpanReport,
    began: bool,
    open: Vec<usize>,
    /// When the last event was.
    at: Duration,
}

impl SpanLog {
    pub fn begin(
        &mut self,
        phases: Vec<String>,
        counters: Vec<String>,
        now: Duration,
    ) -> Result<(), &'static str> {
        let fits = |names: &[String]| names.len() <= MOST && names.iter().all(|n| n.len() <= MOST);
        if self.began || !fits(&phases) || !fits(&counters) {
            return Err("named its phases twice, or too many of them");
        }
        self.began = true;
        self.pass(now);
        let phase = |name| PhaseTime {
            name,
            ..PhaseTime::default()
        };
        self.report.phases = phases.into_iter().map(phase).collect();
        self.report.counters = counters.into_iter().map(|name| (name, 0)).collect();
        Ok(())
    }

    pub fn enter(&mut self, phase: u32, now: Duration) -> Result<(), &'static str> {
        self.pass(now);
        let phase = usize::try_from(phase).unwrap_or(usize::MAX);
        let entered = self.report.phases.get_mut(phase);
        let entered = entered.ok_or("entered a phase it did not name")?;
        if self.open.len() == MOST {
            return Err("entered too many phases inside each other");
        }
        entered.spans += 1;
        self.open.push(phase);
        Ok(())
    }

    pub fn leave(&mut self, now: Duration) -> Result<(), &'static str> {
        self.pass(now);
        self.open.pop().ok_or("left a phase it did not enter")?;
        Ok(())
    }

    pub fn count(&mut self, counter: u32, amount: u64) -> Result<(), &'static str> {
        let counter = usize::try_from(counter).unwrap_or(usize::MAX);
        let found = self.report.counters.get_mut(counter);
        let (_, count) = found.ok_or("counted what it did not name")?;
        *count = count.saturating_add(amount);
        Ok(())
    }

    /// The memory of the call grew.
    pub fn grew(&mut self, bytes: u64) {
        let phase = self.innermost();
        phase.grown = phase.grown.saturating_add(bytes);
    }

    /// The call ended, also out of the phases that are still open.
    #[must_use]
    pub fn end(mut self, now: Duration) -> SpanReport {
        self.pass(now);
        self.report
    }

    fn pass(&mut self, now: Duration) {
        let passed = now.saturating_sub(self.at);
        self.innermost().own += passed;
        self.at = self.at.max(now);
    }

    fn innermost(&mut self) -> &mut PhaseTime {
        match self.open.last() {
            Some(&phase) => &mut self.report.phases[phase],
            None => &mut self.report.rest,
        }
    }
}

#[cfg(test)]
mod tests;
