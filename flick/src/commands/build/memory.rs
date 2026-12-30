//! The memory profile of a target, and whether a build fits it.

use std::io::{self, Write as _};
use std::sync::Arc;

use flick_backend::RuntimeDependency;
use flick_core::diagnostics::Diagnostic;
use flick_core::project::Project;
use flick_core::project::memory::Profile;
use flick_core::source::SourceMap;

use super::{BuildCommand, BuildPlan};
use crate::args::ReportFormat;
use crate::artifact::Artifact;
#[cfg(feature = "wasm-backends")]
use crate::backends::Selected;
use crate::memory_report::{Input, Report};
use crate::sources::FsHost;
use crate::static_areas::StaticAreas;

/// What `[target.<name>.memory]` of the project says, `None` without one.
pub(super) fn profile(
    host: &FsHost,
    sources: &mut SourceMap,
    project: Option<&Project>,
    target: &str,
) -> Result<Option<Arc<Profile>>, Vec<Diagnostic>> {
    let Some((project, own)) =
        project.and_then(|project| Some((project, project.config.memory.get(target)?)))
    else {
        return Ok(None);
    };
    Profile::resolve(host, sources, &project.root, own).map(|profile| Some(Arc::new(profile)))
}

fn static_areas(output: &BuildPlan, files: &[Artifact]) -> StaticAreas {
    match &output.backend {
        #[cfg(feature = "wasm-backends")]
        Selected::Component(package) => package.static_areas(files),
        _ => {
            let _ = files;
            StaticAreas::new()
        }
    }
}

fn runtime(output: &BuildPlan, files: &[Artifact]) -> Vec<RuntimeDependency> {
    match &output.backend {
        #[cfg(feature = "wasm-backends")]
        Selected::Component(package) => package.runtime(files),
        _ => {
            let _ = files;
            Vec::new()
        }
    }
}

impl BuildCommand {
    /// Compares the files of a build with the memory of its target: an error
    /// for each region that is too small. Keeps the report when it is asked for.
    pub(super) fn check_memory(
        &self,
        output: &BuildPlan,
        artifacts: &[Artifact],
    ) -> Vec<Diagnostic> {
        let profile = output.options.memory.as_deref();
        if self.options.memory_report.is_none() && profile.is_none() {
            return Vec::new();
        }
        let report = Report::new(&Input {
            target: &output.target,
            release: output.release,
            entries: &output.entries,
            runners: &output.backend.run_paths(artifacts),
            artifacts,
            profile,
            static_areas: &static_areas(output, artifacts),
            runtime: &runtime(output, artifacts),
            heap_limit: (output.options.get("heap-bytes")).and_then(|bytes| bytes.parse().ok()),
        });
        let problems = report.problems();
        *self.memory.borrow_mut() = Some(report);
        problems
    }

    /// Prints the report of the last build, when `--memory-report` asks for it.
    pub(super) fn print_memory(&self) {
        let report = self.memory.take();
        if let Some((format, report)) = self.options.memory_report.zip(report) {
            let text = match format {
                ReportFormat::Text => report.to_string(),
                ReportFormat::Json => report.to_json() + "\n",
            };
            // a reader that closed the pipe has seen what it wanted
            let _ = io::stdout().lock().write_all(text.as_bytes());
        }
    }
}
