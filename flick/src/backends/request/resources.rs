//! Project-relative files and directories named by backend-declared
//! `ValueKind::Path` build options, attached as content-addressed
//! `InputKind::Resource` entries (`resource/<option>/<relative-path>`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

use flick_backend::command::ValueKind;
use flick_backend::{Descriptor, InputKind};
use flick_core::project::Project;

use super::Prepared;
use crate::backends::options::{self, ResolvedOptions};
use crate::cache;
use crate::commands::build::BuildPlan;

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
    files: &mut BTreeMap<String, Vec<u8>>,
    total_bytes: &mut u64,
) -> Result<(), String> {
    let full = root.join(rel);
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
        let bytes = fs::read(&full).map_err(|e| format!("cannot read resource `{rel}`: {e}"))?;
        files.insert(rel.to_owned(), bytes);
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
        project: Option<&Project>,
        output: &BuildPlan,
        descriptor: &Descriptor,
    ) -> Result<(), String> {
        let Some(project) = project else {
            return Ok(());
        };
        let mut total_bytes = 0_u64;
        for opt in descriptor
            .options
            .iter()
            .filter(|o| o.parameter.kind == ValueKind::Path)
        {
            let name = opt.parameter.name.as_str();
            let Some(values) = output.options.values.get(name) else {
                continue;
            };
            let mut collected = BTreeMap::new();
            for raw in values {
                let rel = normalize_relative(raw)?;
                collect_resource(&project.root, name, &rel, &mut collected, &mut total_bytes)?;
            }
            for (rel, bytes) in collected {
                let id = format!("resource/{name}/{rel}");
                self.input(id, InputKind::Resource, bytes);
            }
        }
        Ok(())
    }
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
            let full = project.root.join(&rel);
            if full.is_dir() {
                cache::files_under(&full, &mut paths);
            } else {
                paths.push(full);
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
