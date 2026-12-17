//! The package manifests of a compiled project: one for each library of
//! `[dependencies]` and one for the project when it has a `[package]` table,
//! each built on the manifests of its modules, dependencies first.
//!
//! The identity of a package is what loading resolved: its name, the version
//! `flick.lock` pins (or its `[package]` version) and the lineage of its
//! source. A path dependency and the project are `local`, so where a
//! checkout or a path dependency lives never enters a manifest.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use flick_ir::Program;
use serde::Deserialize;

use super::config::Source;
use super::packages::Packages;
use super::{Compilation, Host, Project, normalize};
use crate::ir::identity::{
    ContentId, Lineage, ManifestHash, PackageBuild, PackageError, PackageIdentity, PackageManifest,
    PluginPin, SemanticProfile, SemanticRef, SemanticSidecar, VerifiedObject,
    build_module_manifest,
};
use crate::source::SourceMap;

/// The pin beside a VM plugin's component.
const PIN: &str = "vm-plugin.json";

/// The manifest of every library of `project` and, when it has a
/// `[package]` table, of the project itself, dependencies before dependents,
/// each with the objects to publish beside it. `program` and `sidecar` are
/// `compilation` materialized.
///
/// A package lists the modules `compilation` checked of it, so a build that
/// checks part of a library pins that part. It names no foreign library: a
/// module with foreign definitions has no manifest yet, and neither has its
/// package.
///
/// # Errors
///
/// The first module without a manifest, as [`PackageError::Module`]; a
/// package without a version, a VM plugin without a readable pin, or
/// libraries that depend on each other.
pub fn package_manifests(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: &Project,
    compilation: &Compilation,
    program: &Program,
    sidecar: &SemanticSidecar,
) -> Result<Vec<PackageBuild>, PackageError> {
    let packages = Packages::load(host, sources, project, &mut Vec::new());
    let plugins: BTreeMap<String, PathBuf> = packages.vm_plugins().into_iter().collect();
    let mut nodes: BTreeMap<Option<String>, Node> = packages
        .libraries()
        .map(|(name, _, library)| {
            let lineage = match &library.source {
                Source::Path(_) => Lineage::Local,
                source => Lineage::of_source_key(&source.key()),
            };
            let node = Node {
                name: name.to_owned(),
                version: library.version.clone(),
                lineage,
                dependencies: library.dependencies.clone(),
                plugin: plugins.get(name).cloned(),
                modules: BTreeMap::new(),
                objects: BTreeMap::new(),
            };
            (Some(name.to_owned()), node)
        })
        .collect();
    if let Some(package) = &project.config.package {
        let node = Node {
            name: package.name.clone(),
            version: Some(package.version.clone()),
            lineage: Lineage::Local,
            dependencies: (project.config.dependencies.iter())
                .filter(|d| nodes.contains_key(&Some(d.name.clone())))
                .map(|d| d.name.clone())
                .collect(),
            plugin: (package.vm_plugin.as_ref()).map(|dir| normalize(&project.root.join(dir))),
            modules: BTreeMap::new(),
            objects: BTreeMap::new(),
        };
        nodes.insert(None, node);
    }
    for compiled in &compilation.modules {
        if compiled.test || compiled.name.is_empty() {
            continue;
        }
        let Some(node) = nodes.get_mut(&compiled.package) else {
            continue;
        };
        let failed = |error| PackageError::Module {
            module: compiled.name.clone(),
            error,
        };
        let index = (program.modules.iter())
            .position(|module| module.name == compiled.name)
            .and_then(|index| u32::try_from(index).ok())
            .ok_or_else(|| PackageError::Unresolved(compiled.name.clone()))?;
        let build =
            build_module_manifest(program, sidecar, index, &compiled.interface).map_err(failed)?;
        let object = build.manifest.object().map_err(failed)?;
        let address = ManifestHash::try_from(SemanticRef::from(object.id()))
            .expect("a manifest object has a manifest address");
        node.modules.insert(compiled.name.clone(), address);
        for object in build.objects.into_iter().chain([object]) {
            node.objects.insert(object.id(), object);
        }
    }
    let mut graph = Graph {
        host,
        nodes,
        done: BTreeMap::new(),
        visiting: BTreeSet::new(),
        out: Vec::new(),
    };
    let keys: Vec<Option<String>> = graph.nodes.keys().cloned().collect();
    for key in keys {
        graph.build(key)?;
    }
    Ok(graph.out)
}

/// A package before its manifest: what loading and checking found of it.
struct Node {
    name: String,
    version: Option<String>,
    lineage: Lineage,
    dependencies: Vec<String>,
    plugin: Option<PathBuf>,
    modules: BTreeMap<String, ManifestHash>,
    objects: BTreeMap<ContentId, VerifiedObject>,
}

struct Graph<'h> {
    host: &'h dyn Host,
    /// By library name; the project is `None`.
    nodes: BTreeMap<Option<String>, Node>,
    done: BTreeMap<Option<String>, ManifestHash>,
    visiting: BTreeSet<Option<String>>,
    out: Vec<PackageBuild>,
}

impl Graph<'_> {
    /// The snapshot of the package `key`, built after its dependencies.
    fn build(&mut self, key: Option<String>) -> Result<ManifestHash, PackageError> {
        if let Some(&snapshot) = self.done.get(&key) {
            return Ok(snapshot);
        }
        let name = || key.clone().unwrap_or_default();
        if !self.visiting.insert(key.clone()) {
            return Err(PackageError::Cycle(name()));
        }
        let node = self
            .nodes
            .get(&key)
            .ok_or_else(|| PackageError::Unresolved(name()))?;
        let wanted = node.dependencies.clone();
        let mut dependencies = BTreeMap::new();
        for dependency in wanted {
            let snapshot = self.build(Some(dependency.clone()))?;
            dependencies.insert(dependency, snapshot);
        }
        let node = self.nodes.remove(&key).expect("a package is built once");
        let identity = PackageIdentity {
            version: node
                .version
                .ok_or_else(|| PackageError::Identity(node.name.clone()))?,
            name: node.name,
            lineage: node.lineage,
        };
        let plugins = match &node.plugin {
            Some(dir) => vec![read_pin(self.host, &identity.name, dir)?],
            None => Vec::new(),
        };
        let manifest = PackageManifest {
            identity,
            semantics: SemanticProfile::current(),
            modules: node.modules,
            dependencies,
            plugins,
            foreign: Vec::new(),
        };
        let snapshot = manifest.hash()?;
        self.visiting.remove(&key);
        self.done.insert(key, snapshot);
        self.out.push(PackageBuild {
            manifest,
            objects: node.objects.into_values().collect(),
        });
        Ok(snapshot)
    }
}

/// `vm-plugin.json`, as the VM checks a component against it.
#[derive(Deserialize)]
struct Pin {
    identity: PinIdentity,
    sha256: String,
    vm_plugin_api: PinRange,
}

#[derive(Deserialize)]
struct PinIdentity {
    id: String,
    version: String,
}

#[derive(Deserialize)]
struct PinRange {
    minimum: String,
    maximum_exclusive: String,
}

/// The pin of the VM plugin of `package` in `dir`.
fn read_pin(host: &dyn Host, package: &str, dir: &Path) -> Result<PluginPin, PackageError> {
    let refuse = |reason: String| PackageError::Plugin {
        package: package.to_owned(),
        reason,
    };
    let path = dir.join(PIN);
    let bytes = host
        .read(&path)
        .map_err(|e| refuse(format!("cannot read `{}`: {e}", host.display(&path))))?;
    let pin: Pin = serde_json::from_slice(&bytes).map_err(|e| refuse(e.to_string()))?;
    let sha256 = sha256_bytes(&pin.sha256)
        .ok_or_else(|| refuse(format!("`{}` is no SHA-256 digest", pin.sha256)))?;
    Ok(PluginPin {
        id: pin.identity.id,
        version: pin.identity.version,
        sha256,
        api: (
            pin.vm_plugin_api.minimum,
            pin.vm_plugin_api.maximum_exclusive,
        ),
    })
}

/// The 32 bytes 64 lowercase or uppercase hex digits spell.
fn sha256_bytes(hex: &str) -> Option<[u8; 32]> {
    if hex.len() != 64 {
        return None;
    }
    let mut digest = [0; 32];
    for (i, byte) in digest.iter_mut().enumerate() {
        *byte = u8::from_str_radix(hex.get(2 * i..2 * i + 2)?, 16).ok()?;
    }
    Some(digest)
}
