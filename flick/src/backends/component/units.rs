//! The build of a backend that emits in units: only what an edit changed
//! runs again.

use std::num::NonZeroU64;
use std::path::Path;
use std::time::Instant;

use flick_backend::spans::SpanReport;
use flick_backend::{
    BackendPin, Failure, Generated, OperationCalls, Policy, TargetRequest, UnitCounts, emits_units,
    generate_units,
};
use flick_core::project::lock::LockedBackend;
use tracing::debug;

use super::super::request::Prepared;
use super::Package;
use super::support::record_generation;
use crate::cache::packs::Packs;
use crate::commands::build::{BuildPlan, Purpose};
use crate::timings;

impl Package {
    /// The generation of `prepared` in units, or `None` when the backend has
    /// none for this build, with the answers still to save for the next one. A
    /// build that is not kept has nothing to reuse.
    pub(super) fn units(
        &self,
        prepared: &Prepared,
        output: &BuildPlan,
        policy: &Policy,
    ) -> Result<Option<(Generated, Packs)>, Failure> {
        let request = &prepared.request;
        if !output.cacheable
            || output.purpose == Purpose::Inspect
            || !emits_units(self.backend.descriptor(), request.target.profile)
        {
            return Ok(None);
        }
        let fuel = output.options.backend_fuel;
        let backend = (self.backend.for_build(fuel)).map_err(Failure::Rejected)?;
        let replay = backend.for_build();
        let backend = if timings::enabled() {
            backend.listening()
        } else {
            backend
        };
        let packs = timings::timed("backend units: read", || {
            kept(&self.root, &self.pin, &request.target, fuel)
        });
        let started = Instant::now();
        let built = timings::timed("backend units: generate", || {
            generate_units(
                &backend,
                request,
                &prepared.program.as_view(),
                policy,
                |id| prepared.bytes.get(id).cloned(),
                &packs,
                Some(&replay),
            )
        })?;
        let Some((generated, counts)) = built else {
            return Ok(None);
        };
        if timings::enabled() {
            let mut calls = backend.take_unit_calls();
            calls.extend(together("replay", &replay.take_unit_calls()));
            record_generation(&counts.request, started.elapsed(), calls);
            report(&counts);
        }
        Ok(Some((generated, packs)))
    }
}

/// What the last build that `target`, `pin` and `fuel` also describe kept: one
/// with less fuel may have to fail. The capabilities a program needs change
/// with an edit and say nothing more.
fn kept(root: &Path, pin: &BackendPin, target: &TargetRequest, fuel: Option<NonZeroU64>) -> Packs {
    let target = TargetRequest {
        required_capabilities: Vec::new(),
        ..target.clone()
    };
    let backend = LockedBackend {
        id: pin.identity.id.clone(),
        version: pin.identity.version.clone(),
        sha256: pin.sha256.clone(),
        url: String::new(),
    };
    Packs::open(root, |mut key| {
        key.add("target", format!("{target:?}"));
        key.add("fuel", format!("{fuel:?}"));
        key.backend_action_key("flick/emission-units/v1", &backend)
    })
}

/// All `calls` as those of one operation, if there are any.
fn together(operation: &'static str, calls: &[OperationCalls]) -> Option<OperationCalls> {
    (!calls.is_empty()).then(|| OperationCalls {
        operation,
        calls: calls.iter().map(|calls| calls.calls).sum(),
        guest: calls.iter().map(|calls| calls.guest).sum(),
        cpu: calls.iter().map(|calls| calls.cpu).sum(),
        spans: SpanReport::default(),
    })
}

fn report(counts: &UnitCounts) {
    let count = |counter: &str, n: usize| debug!(counter, count = n as u64);
    count("emission modules", counts.modules);
    count("emission modules summarized", counts.summarized);
    count("emission plans made", usize::from(counts.planned));
    count("emission units", counts.units);
    count("emission units emitted", counts.emitted);
    count("emission conclusions made", usize::from(counts.concluded));
}
