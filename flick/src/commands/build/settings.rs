//! Shared host preparation of native and component frontend projections.

use super::BuildPlan;
use crate::backends::Selected;
use crate::backends::options::{self, ResolvedOptions, TargetChoice};
use crate::sources::FsHost;
use flick_core::build::{Backend, Settings};
use flick_core::codegen::EffectBridge;
use flick_core::project::TargetOverride;
use flick_core::project::{self, Compilation, Project};
use flick_core::source::FileId;
use std::collections::BTreeMap;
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
    let paths: Vec<(FileId, PathBuf)> = modules.iter().map(|m| (m.file, m.path.clone())).collect();
    let source_path = |file: FileId| {
        paths
            .iter()
            .find(|(f, _)| *f == file)
            .map_or_else(String::new, |(_, p)| p.display().to_string())
    };
    let dirs: Vec<(String, PathBuf)> = modules
        .iter()
        .map(|m| {
            (
                m.name.clone(),
                m.path.parent().map_or_default(Path::to_path_buf),
            )
        })
        .collect();
    let source_dir = |module: &str| {
        dirs.iter()
            .find(|(name, _)| name == module)
            .map(|(_, dir)| dir.clone())
    };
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
