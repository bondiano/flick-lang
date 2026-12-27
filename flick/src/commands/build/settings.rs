//! Shared host preparation of native and component frontend projections.

use super::{BuildCommand, BuildPlan, memory};
use crate::args::ProfileArgument;
use crate::artifact::Artifact;
use crate::backends::Selected;
use crate::backends::options::{self, ResolvedOptions, TargetChoice};
use crate::sources::FsHost;
#[cfg(feature = "vm")]
use crate::vm;
use flick_backend::Descriptor;
use flick_core::build::{Backend, Settings};
use flick_core::codegen::EffectBridge;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::TargetOverride;
use flick_core::project::config::{Build, Profile};
use flick_core::project::{self, Compilation, Project};
use flick_core::source::{FileId, SourceMap};
use std::collections::{BTreeMap, HashMap};
use std::io;
use std::path::{Path, PathBuf};

/// Resolve target options and pin any external runtime before cache lookup.
pub(super) fn resolve_options(
    command: &BuildCommand,
    host: &FsHost,
    sources: &mut SourceMap,
    project: Option<&Project>,
    backend: &Selected,
    descriptor: Option<&Descriptor>,
    target: &str,
) -> Result<ResolvedOptions, Vec<Diagnostic>> {
    let profile = resolve_profile(command.options.profile, project.map(|p| &p.config.build));
    let memory = memory::profile(host, sources, project, target)?;
    let Some(descriptor) = descriptor else {
        return Ok(ResolvedOptions {
            memory,
            ..ResolvedOptions::default()
        }
        .with_build_profile(profile));
    };
    let mut options = options::resolve(
        descriptor,
        command.verb(),
        project,
        &command.options.backend_options,
    )?
    .with_cli_fuel(command.options.backend_fuel)
    .with_build_profile(profile);
    options.memory = memory;
    #[cfg(feature = "vm")]
    if matches!(backend, Selected::Vm) {
        return vm::prepare_build(host, options).map_err(|diag| vec![diag]);
    }
    #[cfg(not(feature = "vm"))]
    let _ = (host, backend);
    Ok(options)
}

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
        environment: None,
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

/// Resolves the active build profile from CLI `--profile`, else `build.profile`.
pub fn resolve_profile(profile: Option<ProfileArgument>, config: Option<&Build>) -> Profile {
    match profile {
        Some(ProfileArgument::Debug) => Profile::Debug,
        Some(ProfileArgument::Dev) => Profile::Dev,
        Some(ProfileArgument::Fast) => Profile::Fast,
        Some(ProfileArgument::Release) => Profile::Release,
        Some(ProfileArgument::Max) => Profile::Max,
        None => config.map_or(Profile::Debug, |b| b.profile),
    }
}

/// Target override after applying profile defaults (`dev` selects `vm` when
/// `--target` is not passed so VM development builds need no LLVM toolchain).
pub fn effective_target(cli_target: Option<&str>, profile: Profile) -> Option<&str> {
    if cli_target.is_none() && profile == Profile::Dev {
        Some("vm")
    } else {
        cli_target
    }
}

/// Whether the build runs the Flick IR optimizer: `--profile`, else `build.profile`.
pub fn release(profile: Option<ProfileArgument>, config: Option<&Build>) -> bool {
    resolve_profile(profile, config).optimizes_flick_ir()
}

/// Native emission keeps diagnostics and artifacts in named fields.
pub struct Emission {
    pub artifacts: Vec<Artifact>,
    pub diagnostics: Vec<Diagnostic>,
}

#[cfg(test)]
mod profile_tests {
    use super::*;

    #[test]
    fn resolve_profile_and_dev_vm_target_preserve_legacy_defaults() {
        let mut cfg = Build::default();
        assert_eq!(resolve_profile(None, Some(&cfg)), Profile::Debug);
        assert!(!release(None, Some(&cfg)));
        assert_eq!(effective_target(None, Profile::Debug), None);

        cfg.profile = Profile::Release;
        assert_eq!(resolve_profile(None, Some(&cfg)), Profile::Release);
        assert!(release(None, Some(&cfg)));

        assert_eq!(
            resolve_profile(Some(ProfileArgument::Dev), Some(&cfg)),
            Profile::Dev
        );
        assert!(!release(Some(ProfileArgument::Dev), Some(&cfg)));
        assert_eq!(effective_target(None, Profile::Dev), Some("vm"));
        assert_eq!(
            effective_target(Some("native"), Profile::Dev),
            Some("native")
        );

        assert!(release(Some(ProfileArgument::Fast), None));
        assert!(release(Some(ProfileArgument::Max), None));

        // Cache keys distinguish extended profiles while leaving debug/release keys unchanged.
        let base_key = ResolvedOptions::default().cache_key();
        let dbg_key = ResolvedOptions::default()
            .with_build_profile(Profile::Debug)
            .cache_key();
        let rel_key = ResolvedOptions::default()
            .with_build_profile(Profile::Release)
            .cache_key();
        let fast_key = ResolvedOptions::default()
            .with_build_profile(Profile::Fast)
            .cache_key();
        let max_key = ResolvedOptions::default()
            .with_build_profile(Profile::Max)
            .cache_key();
        let dev_key = ResolvedOptions::default()
            .with_build_profile(Profile::Dev)
            .cache_key();
        assert_eq!(base_key, dbg_key);
        assert_eq!(base_key, rel_key);
        assert_ne!(fast_key, rel_key);
        assert_ne!(max_key, fast_key);
        assert_ne!(dev_key, dbg_key);
    }
}
