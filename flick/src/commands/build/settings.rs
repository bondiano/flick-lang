//! Shared host preparation of native and component frontend projections.

use crate::args::ProfileArgument;
use crate::artifact::Artifact;
use crate::backends::Selected;
use crate::backends::options::{self, ResolvedOptions, TargetChoice};
use crate::sources::FsHost;
use flick_core::build::{Backend, Extras, Settings};
use flick_core::codegen::EffectBridge;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::TargetOverride;
use flick_core::project::config::{Build, Profile};
use flick_core::project::{self, Compilation, Project};
use flick_core::source::FileId;
use std::collections::{BTreeMap, HashMap};
use std::io;
use std::path::{Path, PathBuf};

pub(crate) fn with_settings<R>(
    host: &FsHost,
    project: Option<&Project>,
    compilation: &Compilation,
    output: &BuildPlan,
    effect_bridge: EffectBridge,
    prepare: impl FnOnce(&Settings<'_>) -> R,
) -> R {
    let out_dir = output.out_dir.as_path();
    let modules = &compilation.modules;
    let package = project.and_then(|p| project::project_name(host, p));
    // indexed: request preparation asks for every file of every module; the
    // first module of a file names it, as a search in order would
    let mut paths = HashMap::<FileId, String>::new();
    for m in modules {
        paths
            .entry(m.file)
            .or_insert_with(|| m.path.display().to_string());
    }
    let source_path = |file: FileId| paths.get(&file).cloned().unwrap_or_default();
    let dirs: HashMap<&str, PathBuf> = (modules.iter())
        .map(|m| {
            (
                m.name.as_str(),
                m.path.parent().map_or_default(Path::to_path_buf),
            )
        })
        .collect();
    let source_dir = |module: &str| dirs.get(module).cloned();
    let runners: Vec<(String, String)> = project
        .iter()
        .flat_map(|p| &p.config.entries)
        .filter_map(|e| Some((e.name.clone(), e.runner.as_ref()?.0.clone())))
        .collect();
    let backend = if output.stages_by_class {
        Backend::Rt
    } else {
        Backend::Effect
    };

    let settings = Settings {
        source_dir: &source_dir,
        out_dir,
        package: package.as_deref(),
        entries: &output.entries,
        typescript: output.typescript,
        source_path: &source_path,
        extras: output.extras,
        release: output.release,
        root: project.map(|p| p.root.as_path()),
        backend,
        effect_bridge,
        ui: output.options.get("ui"),
        runners: &runners,
        environment: project.and_then(|p| p.config.build.environment.as_ref()),
    };
    prepare(&settings)
}

/// Builds a core `TargetOverride` from the selected backend and resolved options.
pub(crate) fn target_override(
    backend: &Selected,
    choice: &TargetChoice,
    target_overridden: bool,
    resolved: &ResolvedOptions,
    rt: bool,
    for_tests: bool,
    test_paths: Vec<PathBuf>,
) -> TargetOverride {
    TargetOverride {
        target: Some(choice.short().to_owned()),
        target_overridden,
        backend: if matches!(backend, Selected::Vm) {
            None
        } else {
            backend.descriptor().map(|d| options::descriptor_tags(&d))
        },
        options: resolved.values.clone(),
        rt: Some(rt),
        ui: resolved.get("ui").map(str::to_owned),
        effect_adapter: None,
        for_tests,
        test_paths,
        skip_backend_check_target: false,
        disable_native_overrides: false,
        repl_private_access: BTreeMap::new(),
        external_interfaces: BTreeMap::new(),
        external_privates: BTreeMap::new(),
    }
}

pub(super) fn stale_inputs() -> io::Error {
    io::Error::other("build inputs changed during compilation")
}

pub(super) fn stale_diagnostic(error: &io::Error) -> Diagnostic {
    Diagnostic::new(codes::P013, Severity::Error, error.to_string())
}

/// Whether the build optimizes: `--profile`, else `build.profile`.
pub fn release(profile: Option<ProfileArgument>, config: Option<&Build>) -> bool {
    match profile {
        Some(p) => p == ProfileArgument::Release,
        None => config.is_some_and(|b| b.profile == Profile::Release),
    }
}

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
}

/// Native emission keeps diagnostics and artifacts in named fields.
pub struct Emission {
    pub artifacts: Vec<Artifact>,
    pub diagnostics: Vec<Diagnostic>,
}
