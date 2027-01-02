//! The build of a backend that emits in units: only what an edit changed
//! runs again.

use std::path::Path;
use std::time::Instant;

use flick_backend::spans::SpanReport;
use flick_backend::{
    BackendPin, Failure, Generated, OperationCalls, Policy, TargetRequest, UnitCounts, emits_units,
    generate_units,
};
use flick_core::project::cache::Key;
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
    /// none for this build. A build that is not kept has nothing to reuse.
    pub(super) fn units(
        &self,
        prepared: &Prepared,
        output: &BuildPlan,
        policy: &Policy,
    ) -> Result<Option<Generated>, Failure> {
        let request = &prepared.request;
        if !output.cacheable
            || output.purpose == Purpose::Inspect
            || !emits_units(self.backend.descriptor(), request.target.profile)
        {
            return Ok(None);
        }
        let backend =
            (self.backend.for_build(output.options.backend_fuel)).map_err(Failure::Rejected)?;
        let replay = backend.for_build();
        let backend = if timings::enabled() {
            backend.listening()
        } else {
            backend
        };
        let packs = timings::timed("backend units: read", || {
            kept(&self.root, &self.pin, &request.target)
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
        timings::timed("backend units: write", || packs.save());
        Ok(Some(generated))
    }
}

/// What the last build that `target` and `pin` also describe kept. The
/// capabilities a program needs change with an edit and say nothing more.
fn kept(root: &Path, pin: &BackendPin, target: &TargetRequest) -> Packs {
    let target = TargetRequest {
        required_capabilities: Vec::new(),
        ..target.clone()
    };
    let mut inputs = Key::default();
    inputs.add("target", format!("{target:?}"));
    let backend = LockedBackend {
        id: pin.identity.id.clone(),
        version: pin.identity.version.clone(),
        sha256: pin.sha256.clone(),
        url: String::new(),
    };
    Packs::open(root, inputs, |key| {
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
