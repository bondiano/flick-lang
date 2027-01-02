//! The host's record of a build, cached with its output: the program, what it
//! was built for and with, every file by digest, and how to launch it. The
//! guest chooses artifact ids; only the host resolves tools to executable paths.

use std::collections::BTreeSet;
use std::fs;
use std::iter;
use std::path::Path;
use std::process::Command;

use flick_backend::{
    ArtifactKind, BackendPin, BuildResult, LaunchKind, Limits, OptionValue, RuntimeDependency,
    TargetRequest, Toolchain, ToolchainStep, sha256,
};
use flick_core::parallel::parallel;
use flick_core::project::Compilation;
use flick_core::project::cache::Key;
use serde::{Deserialize, Serialize};

use super::tools::{self, Tool};
use crate::artifact::Artifact;
pub(super) use crate::artifact::MANIFEST as FILE;
use crate::builtins;
use crate::commands::build::BuildPlan;
use crate::static_areas::StaticAreas;

#[derive(Serialize, Deserialize)]
struct Manifest {
    /// What [`program_root`] gave.
    program: String,
    /// The environment, profile and options, with the versions of the
    /// compiler, the IR and the runtime ABIs.
    target: TargetRequest,
    backend: BackendPin,
    /// The tools that made files of the build, each with its arguments.
    steps: Vec<ToolchainStep>,
    /// Every other file of the build, in the order of their paths.
    files: Vec<File>,
    runtime_dependencies: Vec<RuntimeDependency>,
    importers: Vec<String>,
    launches: Vec<Launch>,
    /// What `--memory-report` shows of a cached build too.
    #[serde(default)]
    static_areas: StaticAreas,
}

#[derive(PartialEq, Serialize, Deserialize)]
struct File {
    path: String,
    kind: ArtifactKind,
    size: usize,
    sha256: String,
}

/// All of `files` but the record itself.
fn inventory(files: &[Artifact]) -> Vec<File> {
    let others: Vec<usize> = (0..files.len())
        .filter(|&i| files[i].path != FILE)
        .collect();
    let mut all = parallel(&others, |i| File {
        path: files[i].path.clone(),
        kind: files[i].kind,
        size: files[i].contents.len(),
        sha256: sha256(&files[i].contents),
    });
    all.sort_by(|a, b| a.path.cmp(&b.path));
    all
}

/// Names the program of `compilation` that `output` builds, whatever it is
/// built for: its modules in their order, where it starts, the built-in modules
/// and the version of the IR. An edit that only moves code gives another name,
/// as the files of a build name places in the source.
pub(super) fn program_root(compilation: &Compilation, output: &BuildPlan) -> String {
    let mut key = Key::default();
    key.add("program of IR", flick_ir::VERSION);
    key.add("std", builtins::implicit_hash());
    for (at, module) in compilation.modules.iter().enumerate() {
        let (name, package) = (module.ir.name(), module.ir.package().unwrap_or_default());
        key.add(format!("module {at}"), format!("{package}\0{name}"));
        key.add(format!("code {at}"), *module.ir.id());
    }
    for (name, module) in &output.entries {
        key.add(format!("entry {name}"), module.as_str());
    }
    for suite in &output.suites {
        key.add("suite", suite.as_str());
    }
    key.sha256()
}

#[derive(Serialize, Deserialize)]
struct Launch {
    name: String,
    kind: LaunchKind,
    path: String,
    runtime: Option<Toolchain>,
    #[serde(default)]
    runtime_arguments: Vec<String>,
    arguments: Vec<String>,
    #[serde(default)]
    environment: Vec<OptionValue>,
}

/// The record of a build whose files [`seal`] adds once they are final.
pub(super) fn artifact(
    pin: &BackendPin,
    (program, target): (&str, &TargetRequest),
    result: &BuildResult,
    private: &BTreeSet<&str>,
    static_areas: StaticAreas,
) -> Result<Artifact, String> {
    let launches = result
        .launches
        .iter()
        .map(|launch| {
            let outputs = result.steps.iter().flat_map(|s| &s.outputs);
            let path = (result.artifacts.iter())
                .map(|a| (&a.id, &a.path))
                .chain(outputs.map(|o| (&o.id, &o.path)))
                .find(|(id, _)| **id == launch.artifact)
                .map(|(_, path)| path.clone())
                .ok_or("backend launch names an unknown artifact")?;
            Ok(Launch {
                name: launch.name.clone(),
                kind: launch.kind,
                path,
                runtime: launch.runtime.clone(),
                runtime_arguments: launch.runtime_arguments.clone(),
                arguments: launch.arguments.clone(),
                environment: launch.environment.clone(),
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let manifest = Manifest {
        program: program.to_owned(),
        target: target.clone(),
        backend: pin.clone(),
        steps: result.steps.clone(),
        files: vec![],
        runtime_dependencies: result.runtime_dependencies.clone(),
        importers: result
            .artifacts
            .iter()
            .filter(|a| !private.contains(a.id.as_str()))
            .map(|a| a.path.clone())
            .collect(),
        launches,
        static_areas,
    };
    Ok(Artifact {
        path: FILE.into(),
        contents: encoded(&manifest)?,
        kind: ArtifactKind::Resource,
    })
}

fn encoded(manifest: &Manifest) -> Result<Vec<u8>, String> {
    let mut contents = vec![];
    ciborium::into_writer(manifest, &mut contents).map_err(|e| e.to_string())?;
    Ok(contents)
}

/// Writes the digests of `files` into their record, if they have one. Nothing
/// may change a file after that.
pub(crate) fn seal(files: &mut [Artifact]) -> Result<(), String> {
    let Some(at) = files.iter().position(|f| f.path == FILE) else {
        return Ok(());
    };
    let mut manifest: Manifest = ciborium::from_reader(files[at].contents.as_slice())
        .map_err(|e| format!("invalid launch manifest: {e}"))?;
    manifest.files = inventory(files);
    files[at].contents = encoded(&manifest)?;
    Ok(())
}

pub(super) fn validate(
    files: &[Artifact],
    pin: &BackendPin,
    tools: &[Toolchain],
    installed: &[RuntimeDependency],
) -> Result<(), String> {
    let file = files
        .iter()
        .find(|f| f.path == FILE)
        .ok_or("component build has no launch manifest")?;
    let manifest = read(&file.contents, pin)?;
    if manifest.files != inventory(files) {
        return Err("the files of a cached build differ from its record".into());
    }
    if !manifest
        .runtime_dependencies
        .iter()
        .all(|pin| installed.contains(pin))
    {
        return Err("cached runtime dependency differs from its host pin".into());
    }
    for launch in manifest.launches {
        let artifact = files
            .iter()
            .find(|a| a.path == launch.path)
            .ok_or("launch artifact is missing")?;
        tools::authorize_launch_parts(
            launch.runtime.as_ref(),
            &launch.runtime_arguments,
            &launch.environment,
        )?;
        if let Some(runtime) = launch.runtime {
            if !tools.contains(&runtime) {
                return Err("cached launch toolchain differs from the selected toolchain".into());
            }
        } else if artifact.kind != ArtifactKind::Executable {
            return Err("launch without a runtime requires an executable".into());
        }
    }
    Ok(())
}

fn read(bytes: &[u8], pin: &BackendPin) -> Result<Manifest, String> {
    if bytes.len() > Limits::default().artifact_bytes {
        return Err("launch manifest exceeds its size limit".into());
    }
    let manifest: Manifest =
        ciborium::from_reader(bytes).map_err(|e| format!("invalid launch manifest: {e}"))?;
    if manifest.backend != *pin {
        return Err("launch manifest differs from the selected backend pin".into());
    }
    flick_backend::validate_output_paths(
        manifest.importers.iter().map(String::as_str),
        Limits::default(),
    )?;
    let mut names = BTreeSet::new();
    for launch in &manifest.launches {
        if launch.name.is_empty() || !names.insert((&launch.name, launch.kind == LaunchKind::Test))
        {
            return Err("duplicate or empty launch name".into());
        }
        flick_backend::validate_output_paths([launch.path.as_str()], Limits::default())?;
    }
    Ok(manifest)
}

fn manifest_of(files: &[Artifact], pin: &BackendPin) -> Option<Manifest> {
    let file = files.iter().find(|f| f.path == FILE)?;
    read(&file.contents, pin).ok()
}

pub(super) fn static_areas(files: &[Artifact], pin: &BackendPin) -> StaticAreas {
    manifest_of(files, pin).map_or_default(|manifest| manifest.static_areas)
}

pub(super) fn runtime(files: &[Artifact], pin: &BackendPin) -> Vec<RuntimeDependency> {
    manifest_of(files, pin).map_or_default(|manifest| manifest.runtime_dependencies)
}

pub(super) fn run_paths(files: &[Artifact], pin: &BackendPin) -> Vec<(String, String)> {
    manifest_of(files, pin).map_or_default(|m| {
        m.launches
            .into_iter()
            .filter(|l| l.kind == LaunchKind::Run)
            .map(|l| (l.name, l.path))
            .collect()
    })
}

fn load_manifest(root: &Path, pin: &BackendPin) -> Result<Manifest, String> {
    let path = root.join(FILE);
    let size = fs::metadata(&path)
        .map_err(|e| format!("cannot read launch manifest: {e}"))?
        .len();
    if size > u64::try_from(Limits::default().artifact_bytes).unwrap_or(u64::MAX) {
        return Err("launch manifest exceeds its size limit".into());
    }
    let manifest = read(&fs::read(&path).map_err(|e| e.to_string())?, pin)?;
    Ok(manifest)
}

fn verify_runtime_manifest(root: &Path, manifest: &Manifest) -> Result<(), String> {
    if !manifest.runtime_dependencies.is_empty() {
        let directories: BTreeSet<_> = manifest
            .importers
            .iter()
            .map(|path| {
                root.join(path)
                    .parent()
                    .expect("validated artifact path")
                    .to_path_buf()
            })
            .chain(iter::once(root.to_path_buf()))
            .collect();
        let names: Vec<String> = (manifest.runtime_dependencies.iter())
            .map(|d| d.package.clone())
            .collect();
        for directory in directories {
            let installed =
                super::runtimes::runtime_from(&manifest.backend, &directory, root, &names)?;
            if !manifest
                .runtime_dependencies
                .iter()
                .all(|pin| installed.contains(pin))
            {
                return Err(
                    "launch runtime dependency differs from its pinned version and digest".into(),
                );
            }
        }
    }
    Ok(())
}

pub(crate) fn command(
    root: &Path,
    pin: &BackendPin,
    kind: LaunchKind,
    name: &str,
) -> Result<Command, String> {
    let manifest = load_manifest(root, pin)?;
    verify_runtime_manifest(root, &manifest)?;
    let launch = manifest
        .launches
        .iter()
        .find(|l| l.kind == kind && l.name == name)
        .ok_or_else(|| format!("backend supplied no {kind:?} launch named `{name}`"))?;
    tools::authorize_launch_parts(
        launch.runtime.as_ref(),
        &launch.runtime_arguments,
        &launch.environment,
    )?;
    let artifact = root.join(&launch.path);
    let mut command = if let Some(runtime) = &launch.runtime {
        let mut command = Tool::find(&runtime.id, Some(runtime))?.command();
        command.args(&launch.runtime_arguments);
        command.arg(artifact);
        command
    } else {
        Command::new(artifact)
    };
    command.args(&launch.arguments);
    command.envs(launch.environment.iter().map(|v| (&v.key, &v.value)));
    Ok(command)
}

#[cfg(test)]
mod tests;
