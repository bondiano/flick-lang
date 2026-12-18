//! The program manifest of a compiled project: its packages by snapshot,
//! its modules in initialization order and its entry points, pinned from
//! one compilation so nothing of a later checkout can enter.

use std::collections::BTreeMap;

use flick_backend_support::order::post_order;
use flick_ir::Program;

use super::{Compilation, Host, Project, package_manifests};
use crate::iface::Namespace;
use crate::ir::identity::{
    ClosedCode, CodeMemberId, CodeRef, CodeTarget, ContentId, DecodeLimits, Entrypoint,
    ManifestError, ManifestExport, ManifestHash, ModuleManifest, PackageBuild, PackageError,
    ProgramBuild, ProgramError, ProgramManifest, SemanticProfile, SemanticSidecar, VerifiedObject,
    build_module_manifest, close_program_with_sidecar,
};
use crate::source::SourceMap;

/// The manifest of the program that starts at `entries`, each a module and
/// a value it exports, with every object its closure needs. `program` and
/// `sidecar` are `compilation` materialized.
///
/// Modules initialize each after the modules it imports, the entries' modules
/// first. A module no package manifest pins, such as one of a project
/// without `[package]`, is pinned by its own manifest.
///
/// # Errors
///
/// A package or module without a manifest, or an entry its module does not
/// export as a value.
pub fn program_manifest(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: &Project,
    compilation: &Compilation,
    program: &Program,
    sidecar: &SemanticSidecar,
    entries: &[(String, String)],
) -> Result<ProgramBuild, ProgramError> {
    let mut objects = BTreeMap::new();
    let (packages, pinned) = pin_packages(
        package_manifests(host, sources, project, compilation, program, sidecar),
        &mut objects,
    )
    .map_err(|error| ProgramError::Unpinned(Box::new(error)))?;
    let compiled: Vec<_> = (compilation.modules.iter())
        .filter(|module| !module.test && !module.name.is_empty())
        .collect();
    let mut modules = BTreeMap::new();
    for module in &compiled {
        let failed = |error| ProgramError::Module {
            module: module.name.clone(),
            error,
        };
        let address = if let Some(&address) = pinned.get(&module.name) {
            address
        } else {
            let index = (program.modules.iter())
                .position(|m| m.name == module.name)
                .and_then(|index| u32::try_from(index).ok())
                .ok_or(ManifestError::InvalidStructure(
                    "a module outside the program",
                ))
                .map_err(failed)?;
            let build = build_module_manifest(program, sidecar, index, &module.interface)
                .map_err(failed)?;
            let address = build.manifest.hash().map_err(failed)?;
            let object = build.manifest.object().map_err(failed)?;
            objects.extend(build.objects.into_iter().map(|o| (o.id(), o)));
            objects.insert(object.id(), object);
            address
        };
        let object = &objects[&ContentId::from(address)];
        let manifest =
            ModuleManifest::from_object(object, DecodeLimits::DEFAULT).map_err(failed)?;
        modules.insert(module.name.clone(), (address, manifest));
    }
    let closed = close_program_with_sidecar(program, sidecar)
        .map_err(|error| ProgramError::Manifest(error.into()))?;
    let mut entrypoints = Vec::with_capacity(entries.len());
    for (module, name) in entries {
        let def_id = match (modules.get(module))
            .and_then(|(_, manifest)| manifest.export(Namespace::Value, name))
        {
            Some(ManifestExport::Entity { def_id, .. }) => def_id.clone(),
            _ => {
                return Err(ProgramError::Entry {
                    module: module.clone(),
                    name: name.clone(),
                });
            }
        };
        let code = CodeMemberId::from_def_id(&def_id).and_then(|id| closed.get(&id));
        if let Some(code) = code {
            add_code(&closed, code, &mut objects)?;
        }
        entrypoints.push(Entrypoint {
            module: module.clone(),
            name: name.clone(),
            def_id,
            code,
        });
    }
    entrypoints.sort_by(|a, b| a.key().cmp(&b.key()));
    entrypoints.dedup_by(|a, b| a.key() == b.key());
    let manifest = ProgramManifest {
        semantics: SemanticProfile::current(),
        packages,
        modules: initialization(&compiled, entries)
            .into_iter()
            .map(|name| (name.clone(), modules[name].0))
            .collect(),
        entrypoints,
    };
    Ok(ProgramBuild {
        manifest,
        objects: objects.into_values().collect(),
    })
}

type Objects = BTreeMap<ContentId, VerifiedObject>;
type Addresses = BTreeMap<String, ManifestHash>;

/// Each package's snapshot by name and the module manifest each pins by
/// module name, with their objects added to `objects`.
fn pin_packages(
    builds: Result<Vec<PackageBuild>, PackageError>,
    objects: &mut Objects,
) -> Result<(Addresses, Addresses), PackageError> {
    let mut packages = BTreeMap::new();
    let mut pinned = BTreeMap::new();
    for build in builds? {
        let manifest = build.manifest.object()?;
        packages.insert(build.manifest.identity.name.clone(), build.manifest.hash()?);
        pinned.extend(build.manifest.modules);
        objects.extend(build.objects.into_iter().map(|o| (o.id(), o)));
        objects.insert(manifest.id(), manifest);
    }
    Ok((packages, pinned))
}

/// Adds the code group of `code` and of everything it reaches to `objects`.
fn add_code(closed: &ClosedCode, code: CodeRef, objects: &mut Objects) -> Result<(), ProgramError> {
    let mut pending = vec![code];
    while let Some(CodeRef { group, .. }) = pending.pop() {
        let Some(group) = closed.group(group) else {
            continue;
        };
        let id = ContentId::from(group.hash());
        if objects.contains_key(&id) {
            continue;
        }
        let object = VerifiedObject::new(id, group.bytes().to_vec())
            .map_err(|error| ProgramError::Manifest(error.into()))?;
        objects.insert(id, object);
        for member in group.members() {
            pending.extend(member.targets.iter().filter_map(|target| match target {
                CodeTarget::External(external) => Some(*external),
                CodeTarget::Internal { .. } => None,
            }));
        }
    }
    Ok(())
}

/// The modules in the order they initialize: each after the modules it
/// imports, starting from the entries' modules, then the rest in
/// compilation order.
fn initialization<'a>(
    compiled: &[&'a super::Compiled],
    entries: &[(String, String)],
) -> Vec<&'a String> {
    let index: BTreeMap<&str, usize> = (compiled.iter().enumerate())
        .map(|(i, module)| (module.name.as_str(), i))
        .collect();
    let starts = (entries.iter())
        .filter_map(|(module, _)| index.get(module.as_str()).copied())
        .chain(0..compiled.len())
        .collect::<Vec<_>>();
    post_order(compiled.len(), starts, &mut |i| {
        (compiled[i].imports.iter())
            .filter_map(|import| index.get(import.as_str()).copied())
            .collect()
    })
    .into_iter()
    .map(|i| &compiled[i].name)
    .collect()
}
