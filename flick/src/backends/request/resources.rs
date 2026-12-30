//! Project-relative files and directories named by backend-declared
//! `ValueKind::Path` build options, attached as content-addressed
//! `InputKind::Resource` entries (`resource/<option>/<relative-path>`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

use std::sync::OnceLock;

use flick_backend::command::ValueKind;
use flick_backend::{Descriptor, InputKind, OptionValue, Profile};
use flick_core::project::Project;

use super::Prepared;
use crate::backends::options::{self, OFFICIAL_NATIVE, ResolvedOptions};
use crate::builtins::runtime_archive::{
    RUNTIME_ARCHIVE_INPUT_PREFIX, RuntimeArchiveSpec, host_clang_version, load_or_build_verified,
};
use crate::commands::build::BuildPlan;
use crate::sources::FsHost;

/// Maximum combined bytes of declared resource inputs per build request.
const RESOURCE_BUDGET: u64 = 64 << 20;

/// Normalizes a project-relative path, refusing absolute, parent (`..`), or
/// empty paths so guests never read outside the project root.
fn normalize_relative(raw: &str) -> Result<String, String> {
    let mut parts = Vec::new();
    for component in Path::new(raw).components() {
        match component {
            Component::CurDir => {}
            Component::Normal(seg) => {
                let text = seg
                    .to_str()
                    .ok_or_else(|| format!("resource path `{raw}` is not valid UTF-8"))?;
                if text.is_empty() {
                    continue;
                }
                parts.push(text);
            }
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "resource path `{raw}` must stay inside the project root"
                ));
            }
        }
    }
    if parts.is_empty() {
        return Err(format!(
            "resource path `{raw}` must name a file or directory"
        ));
    }
    Ok(parts.join("/"))
}

fn collect_resource(
    root: &Path,
    option: &str,
    rel: &str,
    files: &mut BTreeMap<String, PathBuf>,
    total_bytes: &mut u64,
) -> Result<(), String> {
    let full = root.join(rel);
    for parent in Path::new(rel)
        .ancestors()
        .skip(1)
        .filter(|p| !p.as_os_str().is_empty())
    {
        if fs::symlink_metadata(root.join(parent)).is_ok_and(|m| m.is_symlink()) {
            return Err(format!(
                "option `{option}` cannot read through symlink `{}`",
                parent.display()
            ));
        }
    }
    let meta = fs::symlink_metadata(&full).map_err(|_| {
        format!("option `{option}` names `{rel}`, which does not exist in the project")
    })?;
    if meta.file_type().is_symlink() {
        return Err(format!(
            "option `{option}` cannot read symlink `{rel}` inside the project"
        ));
    }
    if meta.is_file() {
        *total_bytes = total_bytes.saturating_add(meta.len());
        if *total_bytes > RESOURCE_BUDGET {
            return Err(format!(
                "declared resource inputs exceed {} MiB",
                RESOURCE_BUDGET >> 20
            ));
        }
        files.insert(rel.to_owned(), full);
        return Ok(());
    }
    if meta.is_dir() {
        let entries = fs::read_dir(&full)
            .map_err(|e| format!("cannot read resource directory `{rel}`: {e}"))?;
        let mut names: Vec<String> = entries
            .flatten()
            .filter_map(|e| e.file_name().into_string().ok())
            .filter(|name| !name.starts_with('.'))
            .collect();
        names.sort();
        for name in names {
            let child = format!("{rel}/{name}");
            collect_resource(root, option, &child, files, total_bytes)?;
        }
        return Ok(());
    }
    Err(format!(
        "option `{option}` names `{rel}`, which is neither a file nor a directory"
    ))
}

impl Prepared {
    /// Attaches files named by any `ValueKind::Path` option in `descriptor` as
    /// `InputKind::Resource` entries under `resource/<option>/<relative-path>`.
    pub(super) fn path_option_resources(
        &mut self,
        host: &FsHost,
        project: Option<&Project>,
        output: &BuildPlan,
        descriptor: &Descriptor,
    ) -> Result<(), String> {
        self.attach_verified_runtime_archive();
        let root = project.map_or(host.cwd.as_path(), |p| p.root.as_path());
        for (id, bytes) in resource_inputs_in_root(root, descriptor, &output.options.to_wire())? {
            self.input(id, InputKind::Resource, bytes);
        }
        Ok(())
    }

    /// Attaches a verified seeded/cached C99 runtime static archive (`libflick_rt.a`)
    /// for `flick/native` when present and matching the exact target, ABI, profile,
    /// and host `clang` identity (`#2551`). Absence or mismatch falls back to
    /// compiling the embedded C99 runtime sources inside the backend step DAG.
    fn attach_verified_runtime_archive(&mut self) {
        static CLANG_VER: OnceLock<Option<String>> = OnceLock::new();
        if self.request.backend.identity.id != OFFICIAL_NATIVE {
            return;
        }
        let Some(clang_version) = CLANG_VER
            .get_or_init(|| host_clang_version(Path::new("clang")))
            .as_ref()
        else {
            return;
        };
        let opt = |key: &str| -> Option<&str> {
            let prefixed = format!("option.{key}");
            self.request
                .target
                .options
                .iter()
                .rev()
                .find(|o| o.key == key || o.key == prefixed)
                .map(|o| o.value.as_str())
        };
        let platform = self.request.target.environment.platform.as_str();
        let triple = match opt("triple") {
            Some(t) => t,
            None => match platform {
                "linux-aarch64" => "aarch64-unknown-linux-gnu",
                "wasm32" | "wasm32-node" | "wasm32-browser" | "wasm32-wasi"
                | "wasm32-component" => "wasm32-unknown-unknown",
                _ => "x86_64-unknown-linux-gnu",
            },
        };
        let is_wasm = triple.starts_with("wasm32");
        let prof = opt("build.profile").unwrap_or(match self.request.target.profile {
            Profile::Debug => "debug",
            Profile::Release => "release",
        });
        let (def_opt, def_dbg, def_lto) = match prof {
            "debug" | "dev" => ("-O0", "full", "none"),
            "fast" => ("-O1", "full", "none"),
            "max" => (
                "-O3",
                "line-tables",
                if triple == "x86_64-unknown-linux-gnu" {
                    "thin"
                } else {
                    "none"
                },
            ),
            _ => ("-O2", "line-tables", "none"),
        };
        let clang_opt = match opt("llvm-opt") {
            Some("O0" | "0") => "-O0",
            Some("O1" | "1") => "-O1",
            Some("O2" | "2") => "-O2",
            Some("O3" | "3") => "-O3",
            _ => def_opt,
        };
        let debug_info = if is_wasm {
            "none"
        } else {
            opt("debug-info").unwrap_or(def_dbg)
        };
        let lto = if is_wasm {
            "none"
        } else {
            opt("lto").unwrap_or(def_lto)
        };
        let spec = RuntimeArchiveSpec {
            triple: triple.to_owned(),
            clang_opt: clang_opt.to_owned(),
            lto: lto.to_owned(),
            debug_info: debug_info.to_owned(),
            is_wasm,
            clang_version: clang_version.clone(),
        };
        let Some((bytes, sha256)) = load_or_build_verified(&spec) else {
            return;
        };
        let id = format!(
            "{RUNTIME_ARCHIVE_INPUT_PREFIX}{}/libflick_rt.a",
            spec.guest_key()
        );
        self.input_hashed(id, InputKind::Resource, sha256, bytes);
    }
}

/// Content of path options available through the same declared input IDs during check and build.
pub(in crate::backends) fn resource_inputs(
    project: &Project,
    descriptor: &Descriptor,
    options: &[OptionValue],
) -> Result<BTreeMap<String, Vec<u8>>, String> {
    resource_inputs_in_root(&project.root, descriptor, options)
}

fn resource_inputs_in_root(
    root: &Path,
    descriptor: &Descriptor,
    options: &[OptionValue],
) -> Result<BTreeMap<String, Vec<u8>>, String> {
    let mut inputs = BTreeMap::new();
    let mut total_bytes = 0;
    for parameter in descriptor
        .options
        .iter()
        .map(|option| &option.parameter)
        .filter(|p| p.kind == ValueKind::Path)
    {
        let name = &parameter.name;
        let key = format!("option.{name}");
        let mut collected = BTreeMap::new();
        for entry in options.iter().filter(|o| o.key == key) {
            let rel = normalize_relative(&entry.value)?;
            collect_resource(root, name, &rel, &mut collected, &mut total_bytes)?;
        }
        for (rel, path) in collected {
            let bytes = fs::read(path).map_err(|e| format!("cannot read resource `{rel}`: {e}"))?;
            inputs.insert(format!("resource/{name}/{rel}"), bytes);
        }
    }
    Ok(inputs)
}

/// Collects project files referenced by `ValueKind::Path` backend options for
/// build-cache invalidation.
pub(crate) fn path_option_files(
    project: &Project,
    target_override: Option<&str>,
    backend_options: Option<&ResolvedOptions>,
) -> Vec<PathBuf> {
    let Some(descriptor) = options::descriptor_for_target(project, target_override) else {
        return Vec::new();
    };
    let wire = backend_options.map_or_else(
        || options::project_wire_options(project, target_override),
        ResolvedOptions::to_wire,
    );
    let mut paths = Vec::new();
    for opt in descriptor
        .options
        .iter()
        .filter(|o| o.parameter.kind == ValueKind::Path)
    {
        let wire_key = format!("option.{}", opt.parameter.name);
        for entry in wire.iter().filter(|o| o.key == wire_key) {
            let Ok(rel) = normalize_relative(&entry.value) else {
                continue;
            };
            let mut found = BTreeMap::new();
            if collect_resource(&project.root, &opt.parameter.name, &rel, &mut found, &mut 0)
                .is_ok()
            {
                paths.extend(found.into_values());
            }
        }
    }
    paths
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalize_relative_rejects_escape_and_accepts_nested() {
        assert_eq!(
            normalize_relative("./assets/Sprites/Hero.png").expect("valid relative path"),
            "assets/Sprites/Hero.png"
        );
        assert!(normalize_relative("../secret.txt").is_err());
        assert!(normalize_relative("/etc/passwd").is_err());
        assert!(normalize_relative("").is_err());
        assert!(normalize_relative(".").is_err());
    }
}
