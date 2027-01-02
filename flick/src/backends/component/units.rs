//! The build of a backend that emits in units: only what an edit changed
//! runs again.

use flick_backend::{Failure, Generated, Policy, UnitCounts, emits_units, generate_units};
use tracing::debug;

use super::super::request::Prepared;
use super::Package;
use super::packs::Packs;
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
        let backend =
            (self.backend.for_build(output.options.backend_fuel)).map_err(Failure::Rejected)?;
        let replay = backend.for_build();
        let packs = timings::timed("backend units: read", || {
            Packs::open(&self.root, &self.pin, &request.target)
        });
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
        report(counts);
        Ok(Some((generated, packs)))
    }
}

fn report(counts: UnitCounts) {
    let count = |counter: &str, n: usize| debug!(counter, count = n as u64);
    count("emission modules", counts.modules);
    count("emission modules summarized", counts.summarized);
    count("emission plans made", usize::from(counts.planned));
    count("emission units", counts.units);
    count("emission units emitted", counts.emitted);
    count("emission conclusions made", usize::from(counts.concluded));
}
