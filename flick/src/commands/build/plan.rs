//! What a build writes where, decided before its backend runs.

use std::path::PathBuf;

use flick_core::build::Extras;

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
