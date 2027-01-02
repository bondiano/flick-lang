//! Command contributor forwarding and host build policy helpers for a
//! loaded backend component.

use std::sync::Arc;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use flick_backend::host::WasmBackend;
use flick_backend::host::runtime::Cancellation;
use flick_backend::{Backend, BuildRequest, OperationCalls, StageTimings, cache_key, command};
use flick_core::build::go::FILES;
use flick_core::diagnostics::Diagnostic;
use flick_core::project::{Compilation, Project, target};

use super::super::launch;
use super::super::request::{Prepared, record_sizes};
use super::Package;
use crate::artifact::Artifact;
use crate::commands::build::{BuildPlan, Emission, Purpose};
use crate::commands::contributed::Contributor;
use crate::timings::{self, generation::Generation};

impl Contributor for Package {
    fn describe(&self) -> Result<Vec<command::Descriptor>, String> {
        Ok(self.backend.wasm()?.commands())
    }

    fn run(
        &self,
        invocation: &command::Invocation,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        Backend::run(&**self.loaded()?, invocation)
    }

    fn resume(
        &self,
        state: Vec<u8>,
        outputs: Vec<command::File>,
        answers: Vec<command::Answer>,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        Backend::resume(&**self.loaded()?, state, outputs, answers)
    }

    fn open(
        &self,
        invocation: &command::Invocation,
    ) -> Result<command::Opened, Vec<command::Diagnostic>> {
        Backend::open(&**self.loaded()?, invocation)
    }

    fn handle(
        &self,
        state: Vec<u8>,
        request: Vec<u8>,
        answers: &[command::Answer],
        cancel: &Cancellation,
    ) -> Result<command::Handled, String> {
        (self.backend.wasm()?).handle_cancellable(&state, &request, answers, cancel)
    }

    fn close(&self, state: Vec<u8>) -> command::Plan {
        match self.backend.wasm() {
            Ok(backend) => Backend::close(&**backend, state),
            Err(_) => command::Plan::empty(),
        }
    }

    fn templates(&self) -> Result<Vec<command::TemplateDescriptor>, String> {
        self.backend.wasm()?.try_templates()
    }

    fn scaffold(
        &self,
        request: &command::TemplateRequest,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        Backend::scaffold(&**self.loaded()?, request)
    }
}

impl Package {
    /// The loaded component, or why a command of it cannot run.
    fn loaded(&self) -> Result<&Arc<WasmBackend>, Vec<command::Diagnostic>> {
        (self.backend.wasm()).map_err(|why| vec![command::Diagnostic::error("P013", why)])
    }
}

/// Records where the calls of this generation went, under a name of its own.
/// `request` is the digest of what was generated.
pub(super) fn record_generation(request: &str, elapsed: Duration, calls: Vec<OperationCalls>) {
    let at = (SystemTime::now().duration_since(UNIX_EPOCH)).unwrap_or_default();
    timings::generation(Generation::of(request, at, elapsed, calls));
}

/// Records the generation of a whole program for `request`, and returns the
/// time it took with the naming of it.
pub(super) fn record_whole(request: &BuildRequest, stages: &StageTimings) -> Duration {
    let recorded = record_stage_timings(stages);
    let named = Instant::now();
    record_generation(&cache_key(request), stages.total, stages.operations());
    let recorded = recorded.saturating_add(named.elapsed());
    let program = u64::try_from(request.program.len()).unwrap_or(u64::MAX);
    record_sizes(program, &request.inputs);
    recorded
}

/// Records the driver's phases and returns the time they take together:
/// the whole call, since some of them run at once.
fn record_stage_timings(stages: &StageTimings) -> Duration {
    // a generation whose result cannot be stored is not replayed
    let replay = [
        (
            "backend determinism replay generate #2 (guest decode #4)",
            stages.generate_replay,
        ),
        ("backend replay validation #2", stages.replay_validation),
    ]
    .into_iter()
    .filter(|_| stages.replayed);
    for (label, duration) in [
        ("backend handshake", stages.handshake),
        ("backend host input snapshot", stages.input_snapshot),
        (
            "backend host request validation (decode #1)",
            stages.request_validation,
        ),
        (
            "backend prepare: program CBOR encode",
            stages.program_encode,
        ),
        (
            "backend check-target (guest decode #2)",
            stages.check_target,
        ),
        (
            "backend generate #1 (guest decode #3)",
            stages.generate_first,
        ),
        ("backend result validation #1", stages.result_validation),
    ]
    .into_iter()
    .chain(replay)
    {
        timings::phase(label, duration);
    }
    // nested in the calls above, so not attributed again
    for (call, parts) in [
        ("backend check-target", &stages.check_target_call),
        ("backend generate #1", &stages.generate_first_call),
        (
            "backend determinism replay generate #2",
            &stages.generate_replay_call,
        ),
    ] {
        let Some(parts) = parts else { continue };
        for (part, duration) in [
            ("host inputs & request", parts.prepare),
            ("instantiate", parts.instantiate),
            ("guest call", parts.guest),
        ] {
            timings::phase(&format!("{call}: {part}"), duration);
        }
    }
    stages.total
}

pub(super) fn reserved_outputs(prepared: &Prepared, project: Option<&Project>) -> Vec<String> {
    let mut reserved: Vec<_> = prepared.shared.iter().map(|a| a.path.clone()).collect();
    reserved.push(launch::FILE.into());
    if project.is_none() {
        reserved.push(FILES.into());
    }
    reserved
}

pub(super) fn required_launches(
    result: &flick_backend::BuildResult,
    output: &BuildPlan,
    require_runs: bool,
) -> Result<(), String> {
    let require_runs = require_runs
        && output.options.get("kind") != Some("library")
        && !(output.purpose == Purpose::Build
            && (output.options.flag("sources-only") || output.options.flag("ir-only")));
    for (name, kind) in output
        .entries
        .iter()
        .filter(|_| require_runs)
        .map(|(name, _)| (name.as_str(), flick_backend::LaunchKind::Run))
        .chain(
            (output.purpose == Purpose::Test).then_some(("test", flick_backend::LaunchKind::Test)),
        )
    {
        if !result
            .launches
            .iter()
            .any(|l| l.name == name && l.kind == kind)
        {
            return Err(format!(
                "backend supplied no {kind:?} launch named `{name}`"
            ));
        }
    }
    Ok(())
}

pub(super) fn host_preflight(
    project: Option<&Project>,
    compilation: &Compilation,
    output: &BuildPlan,
) -> Vec<Diagnostic> {
    let Some(project) = project else {
        return vec![];
    };
    let mut diagnostics = target::conflicts(&compilation.target_dependencies);
    diagnostics.extend(super::super::verify_for_target(
        project,
        Some(&output.target),
        &compilation.target_dependencies,
        true,
    ));
    diagnostics
}

pub(super) fn standalone_files(emission: &mut Emission) {
    if !emission.diagnostics.is_empty() {
        return;
    }
    let files = emission
        .artifacts
        .iter()
        .fold(String::new(), |mut files, artifact| {
            files.push_str(&artifact.path);
            files.push('\n');
            files
        });
    emission
        .artifacts
        .push(Artifact::source(FILES.into(), files));
}
