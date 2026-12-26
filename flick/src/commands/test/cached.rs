//! Restore test artifacts under the selected backend.

use super::super::build::{BuildPlan, Emission, Purpose, publication_paths, publish_artifacts};
use super::Runner;
use super::verdict::Build;
use crate::backends::options::ResolvedOptions;
use crate::progress::Progress;
use crate::{backends::Selected, cache};
use flick_core::build::Extras;
use flick_core::project::Project;
use std::path::Path;
use tracing::debug;

pub(super) fn cached_prepare(
    project: &Project,
    key: &cache::Signed,
    out: &Path,
    progress: &Progress,
    backend: &Selected,
) -> Option<Runner> {
    let Some(artifacts) = cache::load(&project.root, key) else {
        debug!(miss = %cache::missed(&project.root, key));
        return None;
    };
    if !backend.accepts_cached(&artifacts) {
        return None;
    }
    let current = cache::artifacts_current(out, &artifacts);
    let build = Build::restored(project, key, &artifacts);
    let output = BuildPlan {
        purpose: Purpose::Test,
        backend: backend.clone(),
        target: String::new(),
        target_overridden: false,
        options: ResolvedOptions::default(),
        inspect_module: None,
        out_dir: out.to_path_buf(),
        entries: Vec::new(),
        typescript: false,
        stages_by_class: false,
        suites: Vec::new(),
        extras: Extras::default(),
        release: false,
        cacheable: false,
    };
    if current {
        cache::record(&project.root, out, publication_paths(&artifacts)).ok()?;
        progress.stage("Reusing test build");
        return Some(Runner::component(out.to_path_buf(), backend, build));
    }
    progress.stage("Restoring cached test artifacts");
    let mut emitted = Emission {
        artifacts,
        diagnostics: Vec::new(),
    };
    publish_artifacts(&output, &mut emitted, progress, Some(&project.root));
    if emitted.diagnostics.is_empty() {
        Some(Runner::component(out.to_path_buf(), backend, build))
    } else {
        None
    }
}
