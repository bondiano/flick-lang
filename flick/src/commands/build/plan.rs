//! What a build writes where, decided before its backend runs.

use std::path::PathBuf;

use flick_core::build::Extras;
use flick_core::project::Project;
use flick_core::project::config::{Kind, MAIN_ENTRY};

use super::BuildCommand;
use crate::backends::Selected;
use crate::backends::options::ResolvedOptions;

/// Where and what a build writes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Purpose {
    Build,
    Run,
    Dev,
    Test,
    Inspect,
}

#[allow(
    clippy::struct_excessive_bools,
    reason = "build plan flags mirror independent build dimensions"
)]
pub struct BuildPlan {
    pub purpose: Purpose,
    pub backend: Selected,
    pub target: String,
    #[cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]
    pub target_overridden: bool,
    pub options: ResolvedOptions,
    #[cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]
    pub inspect_module: Option<String>,
    pub out_dir: PathBuf,
    /// The entries a runner is written for, by name and module.
    pub entries: Vec<(String, String)>,
    pub typescript: bool,
    /// Whether this build uses class-derived built-in stages.
    pub stages_by_class: bool,
    /// Test module names whose `tests` a test runner runs instead of entries.
    #[cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]
    pub suites: Vec<String>,
    pub extras: Extras,
    pub release: bool,
    /// Whether the build cache may store the result: only then does the
    /// backend's generation run twice to show that it is deterministic.
    #[cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]
    pub cacheable: bool,
}

impl BuildCommand {
    /// The entries of the project's build, by name and module: `--entry`,
    /// else those of an app; a library has none.
    pub fn entries(&self, project: &Project) -> Vec<(String, String)> {
        if self.entry.is_some() {
            return self.entries_given();
        }
        match project.config.kind {
            Kind::App => project
                .config
                .entries
                .iter()
                .map(|e| (e.name.clone(), e.module.clone()))
                .collect(),
            Kind::Lib => Vec::new(),
        }
    }

    /// `--entry M` as the entry `main`; an empty one builds no runner.
    pub(super) fn entries_given(&self) -> Vec<(String, String)> {
        self.entry
            .iter()
            .filter(|e| !e.is_empty())
            .map(|e| (MAIN_ENTRY.to_owned(), e.clone()))
            .collect()
    }
}
