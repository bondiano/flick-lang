//! Saving whole sessions, selected module subsets, and static AOT builds into [`VmImage`].

use std::collections::{BTreeMap, BTreeSet};

use flick_core::iface::{self, Interface};
use flick_core::ir::memory::{self, CodeId, DebugInfo, Name, Program};
use flick_core::parallel::parallel;
#[cfg(not(target_arch = "wasm32"))]
use flick_core::types::Type;

use super::format::{cbor_encode, sha256_bytes};
use super::heap_snap::HeapSnapper;
use super::heap_types::{HeapSnapshot, SnapValue};
use super::{
    GlobalEntry, ImageError, ImageManifest, ModuleRecord, PreparedMetadata, VmImage, compiler_hash,
    memory_ir_hash,
};
use crate::engine::{self, PrepareError, PrepareOpts, Prepared};
use crate::session::VmSession;
use crate::session::program::collect_block_codes;

const ENGINE_METADATA_VERSION: u32 = 1;

/// Selects which modules of a [`VmSession`] to capture in an image.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SaveSelection<'a> {
    /// Save every module currently loaded in the session.
    WholeSession,
    /// Save only the named modules and their reachable globals/heap state.
    Modules(&'a [&'a str]),
}

/// Saves the entire live [`VmSession`] into a [`VmImage`].
pub fn save_session_image(session: &VmSession, entry: Option<Name>) -> Result<VmImage, ImageError> {
    save_session_modules(session, SaveSelection::WholeSession, entry)
}

/// Saves the entire live [`VmSession`] for REPL `:image save`, skipping globals
/// whose reachable heap values contain host resources and returning those
/// skipped globals together with their human-readable resource kinds so they
/// reload as lost per `#1016`.
pub fn save_session_image_lossy(
    session: &VmSession,
    entry: Option<Name>,
) -> Result<(VmImage, BTreeMap<Name, String>), ImageError> {
    save_session_modules_inner(session, SaveSelection::WholeSession, entry, true)
}

/// Saves a selected set of modules (or the whole session) from a live [`VmSession`].
///
/// Rejects open interfaces and any reachable host resource or transient handle,
/// naming the root global and exact field/index path on failure.
pub fn save_session_modules(
    session: &VmSession,
    selection: SaveSelection<'_>,
    entry: Option<Name>,
) -> Result<VmImage, ImageError> {
    save_session_modules_inner(session, selection, entry, false).map(|(img, _)| img)
}

fn save_session_modules_inner(
    session: &VmSession,
    selection: SaveSelection<'_>,
    entry: Option<Name>,
    skip_host_resources: bool,
) -> Result<(VmImage, BTreeMap<Name, String>), ImageError> {
    let loaded = session.loaded_modules();
    let selected: BTreeSet<String> = match selection {
        SaveSelection::WholeSession => loaded,
        SaveSelection::Modules(names) => {
            let mut set = BTreeSet::new();
            for &name in names {
                if !loaded.contains(name) {
                    return Err(ImageError::UnknownModule(name.to_owned()));
                }
                set.insert(name.to_owned());
            }
            set
        }
    };

    // Snapshot all initialized globals belonging to the selected modules first,
    // collecting every `CodeId` referenced by live closures/tasks/generators.
    let (mut snapped_globals, lost_globals, extra_codes, mut heap) =
        snapshot_selected_globals(session, &selected, skip_host_resources)?;

    // Extract a compact, self-contained memory-IR slice covering selected
    // globals and all code reachable from them and from live heap closures.
    let (program, live_to_image, code_owners) =
        session.program.extract_slice(&selected, &extra_codes);
    heap.remap_codes(&live_to_image)?;

    // Discover external module dependencies and verify closed interfaces.
    let mut external_imports: BTreeMap<String, Interface> = BTreeMap::new();
    let mut interfaces: Vec<ModuleRecord> = Vec::with_capacity(selected.len());
    for mod_name in &selected {
        let iface = canonical_closed_interface(session.modules.get(mod_name), mod_name)?;
        let mut dep_names: BTreeSet<String> = iface.dependencies.keys().cloned().collect();
        dep_names.extend(session.program.module_global_dependencies(mod_name));
        let mut import_fingerprints = BTreeMap::new();
        for dep in dep_names {
            if selected.contains(&dep) {
                continue;
            }
            let dep_iface = canonical_closed_interface(session.modules.get(&dep), &dep)?;
            let fp =
                iface::fingerprint(&dep_iface).map_err(|detail| ImageError::OpenInterface {
                    module: dep.clone(),
                    detail,
                })?;
            import_fingerprints.insert(dep.clone(), fp);
            external_imports.entry(dep).or_insert(dep_iface);
        }
        #[cfg(not(target_arch = "wasm32"))]
        let foreign_schemes = session_foreign_schemes(session, mod_name, &iface)?;
        interfaces.push(ModuleRecord {
            name: mod_name.clone(),
            interface: iface,
            import_fingerprints,
            #[cfg(not(target_arch = "wasm32"))]
            foreign_schemes,
        });
    }

    let globals: Vec<GlobalEntry> = program
        .globals
        .iter()
        .map(|g| GlobalEntry {
            name: g.name.clone(),
            initializer: g.initializer,
            value: snapped_globals.remove(&g.name),
        })
        .collect();

    let root_layer = session
        .root_layer_name
        .as_ref()
        .filter(|n| selected.contains(&n.module))
        .cloned();

    let prepared = if external_imports.is_empty() && globals.iter().all(|g| g.value.is_none()) {
        entry
            .as_ref()
            .and_then(|e| try_prepare_metadata(&program, e))
    } else {
        None
    };

    let manifest = ImageManifest {
        entry,
        root_layer,
        modules: selected.into_iter().collect(),
        external_imports,
        code_owners,
        static_areas: Vec::new(),
    };

    #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
    let vm_plugins = session.bundled_vm_plugins().to_vec();
    #[cfg(not(all(feature = "vm-plugins", not(target_arch = "wasm32"))))]
    let vm_plugins = Vec::new();
    Ok((
        VmImage {
            compiler_hash: compiler_hash(),
            memory_ir_hash: memory_ir_hash(),
            manifest,
            interfaces,
            program,
            prepared,
            globals,
            heap,
            repl_meta: None,
            vm_plugins,
        },
        lost_globals,
    ))
}

type SnappedGlobals = (
    BTreeMap<Name, SnapValue>,
    BTreeMap<Name, String>,
    BTreeSet<CodeId>,
    HeapSnapshot,
);

fn snapshot_selected_globals(
    session: &VmSession,
    selected: &BTreeSet<String>,
    skip_host_resources: bool,
) -> Result<SnappedGlobals, ImageError> {
    let mut snapper = HeapSnapper::new(&session.heap);
    let mut snapped_globals: BTreeMap<Name, SnapValue> = BTreeMap::new();
    let mut lost_globals: BTreeMap<Name, String> = BTreeMap::new();
    for (name, val) in &session.persistent.globals {
        if !selected.contains(&name.module) {
            continue;
        }
        if skip_host_resources {
            match snapper.try_snapshot_root(name, val)? {
                Ok(root_val) => {
                    snapped_globals.insert(name.clone(), root_val);
                }
                Err(kind) => {
                    lost_globals.insert(name.clone(), kind);
                }
            }
        } else {
            let root_val = snapper.snapshot_root(name, val)?;
            snapped_globals.insert(name.clone(), root_val);
        }
    }
    let extra_codes = snapper.referenced_codes.clone();
    Ok((snapped_globals, lost_globals, extra_codes, snapper.finish()))
}

/// Builds a cold (uninitialized-heap) standalone [`VmImage`] from compiled
/// memory IR and closed module interfaces (used by `flick build --target vm`).
pub fn build_static_image(
    mut program: Program,
    raw_interfaces: Vec<Interface>,
    entry: Option<Name>,
    root_layer: Option<Name>,
) -> Result<VmImage, ImageError> {
    // Debugger names stay out of images, so they never change image bytes.
    program.debug = DebugInfo::default();
    memory::validate_program(&program)
        .map_err(|err| ImageError::Vm(format!("invalid memory IR: {err}")))?;

    let mut iface_by_name: BTreeMap<String, Interface> = BTreeMap::new();
    let all: Vec<usize> = (0..raw_interfaces.len()).collect();
    let closed = parallel(&all, |i| check_closed(&raw_interfaces[i]));
    closed.into_iter().collect::<Result<(), _>>()?;
    for raw in raw_interfaces {
        iface_by_name.insert(raw.module.clone(), without_local_schemes(raw));
    }

    let mut modules_set: BTreeSet<String> = iface_by_name.keys().cloned().collect();
    for g in &program.globals {
        modules_set.insert(g.name.module.clone());
    }

    let mut interfaces = Vec::with_capacity(modules_set.len());
    for name in &modules_set {
        let iface = match iface_by_name.remove(name) {
            Some(i) => i,
            None => Interface {
                module: name.clone(),
                ..Interface::default()
            },
        };
        interfaces.push(ModuleRecord {
            name: name.clone(),
            interface: iface,
            import_fingerprints: BTreeMap::new(),
            #[cfg(not(target_arch = "wasm32"))]
            foreign_schemes: BTreeMap::new(),
        });
    }

    let code_owners = infer_static_code_owners(&program);
    let globals: Vec<GlobalEntry> = program
        .globals
        .iter()
        .map(|g| GlobalEntry {
            name: g.name.clone(),
            initializer: g.initializer,
            value: None,
        })
        .collect();

    let prepared = entry
        .as_ref()
        .and_then(|e| try_prepare_metadata(&program, e));

    let manifest = ImageManifest {
        entry,
        root_layer,
        modules: modules_set.into_iter().collect(),
        external_imports: BTreeMap::new(),
        code_owners,
        static_areas: Vec::new(),
    };

    Ok(VmImage {
        compiler_hash: compiler_hash(),
        memory_ir_hash: memory_ir_hash(),
        manifest,
        interfaces,
        program,
        prepared,
        globals,
        heap: HeapSnapshot::default(),
        repl_meta: None,
        vm_plugins: Vec::new(),
    })
}

/// The bytecode whose counts the metadata of an image holds. It keeps helpers
/// apart, as when the first images were written, so those still match; the
/// bytecode that runs is prepared and verified on its own.
pub(crate) fn prepare_counted(program: &Program, entry: &Name) -> Result<Prepared, PrepareError> {
    let opts = PrepareOpts {
        nameless_helpers: false,
        ..PrepareOpts::all()
    };
    engine::prepare_with_opts(program, entry, None, opts)
}

fn try_prepare_metadata(program: &Program, entry: &Name) -> Option<PreparedMetadata> {
    let prepared = prepare_counted(program, entry).ok()?;
    let stats = prepared.stats();
    let ir_bytes = cbor_encode(program, "memory-ir").ok()?;
    Some(PreparedMetadata {
        entry: entry.clone(),
        engine_version: ENGINE_METADATA_VERSION,
        functions: stats.functions,
        instructions: stats.instructions,
        fused_compute: stats.fused_compute,
        fused_compare_branch: stats.fused_compare_branch,
        fused_update_cell: stats.fused_update_cell,
        fused_match_flag: stats.fused_match_flag,
        fused_tail_calls: stats.fused_tail_calls,
        memory_ir_digest: sha256_bytes(&ir_bytes),
    })
}

pub(crate) fn canonical_closed_interface(
    registered: Option<&Interface>,
    module: &str,
) -> Result<Interface, ImageError> {
    let raw = match registered {
        Some(iface) => iface.clone(),
        None => Interface {
            module: module.to_owned(),
            ..Interface::default()
        },
    };
    sanitize_closed_interface(raw)
}

fn sanitize_closed_interface(iface: Interface) -> Result<Interface, ImageError> {
    check_closed(&iface)?;
    Ok(without_local_schemes(iface))
}

fn without_local_schemes(iface: Interface) -> Interface {
    #[cfg(not(target_arch = "wasm32"))]
    let iface = {
        let mut iface = iface;
        iface.local_schemes.clear();
        iface
    };
    iface
}

fn check_closed(iface: &Interface) -> Result<(), ImageError> {
    // `iface::fingerprint` enforces closedness via `flick_core::iface::closed`.
    let checked = iface::fingerprint(iface).map(|_| ());
    checked.map_err(|detail| ImageError::OpenInterface {
        module: iface.module.clone(),
        detail,
    })
}

#[cfg(not(target_arch = "wasm32"))]
fn session_foreign_schemes(
    session: &VmSession,
    module: &str,
    iface: &Interface,
) -> Result<BTreeMap<String, Type>, ImageError> {
    use flick_core::iface::{Decl, Entity, Export, Namespace};

    let mut out = BTreeMap::new();
    let mut extra_exports = Vec::new();
    for (name, scheme) in &session.binding_schemes {
        if name.module != module || iface.find(Namespace::Value, &name.name).is_some() {
            continue;
        }
        extra_exports.push(Export {
            entity: Entity {
                module: module.to_owned(),
                namespace: Namespace::Value,
                name: name.name.clone(),
            },
            decl: Decl::Foreign,
            parent: None,
            scheme: Some(scheme.clone()),
            definition: None,
            blocked: None,
            at: None,
            via: Vec::new(),
        });
    }
    if extra_exports.is_empty() {
        return Ok(out);
    }
    let check_iface = Interface {
        module: module.to_owned(),
        exports: extra_exports.clone(),
        ..Interface::default()
    };
    let _ = iface::fingerprint(&check_iface).map_err(|detail| ImageError::OpenInterface {
        module: module.to_owned(),
        detail,
    })?;
    for export in extra_exports {
        if let Some(scheme) = export.scheme {
            out.insert(export.entity.name, scheme);
        }
    }
    Ok(out)
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn attach_foreign_schemes(
    records: &mut [ModuleRecord],
    program: &Program,
    declarations: &[&Interface],
) -> Result<(), ImageError> {
    use flick_core::iface::{Decl, Export, Namespace};

    let foreign_bindings = collect_program_foreign_names(program);
    if foreign_bindings.is_empty() {
        return Ok(());
    }
    for decl_iface in declarations {
        let Some(rec) = records.iter_mut().find(|r| r.name == decl_iface.module) else {
            continue;
        };
        let mut extra_exports = Vec::new();
        for export in &decl_iface.exports {
            if export.entity.namespace == Namespace::Value
                && export.entity.module == decl_iface.module
                && foreign_bindings
                    .contains(&(decl_iface.module.clone(), export.entity.name.clone()))
                && rec
                    .interface
                    .find(Namespace::Value, &export.entity.name)
                    .is_none()
                && let Some(scheme) = &export.scheme
            {
                extra_exports.push(Export {
                    entity: export.entity.clone(),
                    decl: Decl::Foreign,
                    parent: None,
                    scheme: Some(scheme.clone()),
                    definition: None,
                    blocked: None,
                    at: None,
                    via: Vec::new(),
                });
            }
        }
        if extra_exports.is_empty() {
            continue;
        }
        let check_iface = Interface {
            module: decl_iface.module.clone(),
            exports: extra_exports.clone(),
            ..Interface::default()
        };
        let _ = iface::fingerprint(&check_iface).map_err(|detail| ImageError::OpenInterface {
            module: decl_iface.module.clone(),
            detail,
        })?;
        for export in extra_exports {
            if let Some(scheme) = export.scheme {
                rec.foreign_schemes.insert(export.entity.name, scheme);
            }
        }
    }
    Ok(())
}

#[cfg(not(target_arch = "wasm32"))]
fn collect_program_foreign_names(program: &Program) -> BTreeSet<(String, String)> {
    use flick_core::ir::memory::{Block, Exit, Instruction, Operation};

    fn scan_block(block: &Block, specs: &mut BTreeSet<(String, String)>) -> bool {
        let mut found = false;
        for inst in &block.instructions {
            if let Instruction::Let {
                value: Operation::ForeignCall { spec, .. },
                ..
            } = inst
            {
                specs.insert((spec.module.clone(), spec.name.clone()));
                found = true;
            }
        }
        if let Exit::Branch { then_, else_, .. } = &block.exit {
            found |= scan_block(then_, specs);
            found |= scan_block(else_, specs);
        }
        found
    }

    let mut names = BTreeSet::new();
    for func in program.functions.values() {
        let _ = scan_block(&func.body, &mut names);
    }
    for global in &program.globals {
        let mut work = vec![global.initializer];
        let mut visited = BTreeSet::new();
        let mut has_foreign = false;
        while let Some(code_id) = work.pop() {
            if !visited.insert(code_id) {
                continue;
            }
            let Some(func) = program.functions.get(&code_id) else {
                continue;
            };
            if scan_block(&func.body, &mut names) {
                has_foreign = true;
            }
            let mut refs = BTreeSet::new();
            collect_block_codes(&func.body, &mut refs);
            work.extend(refs);
        }
        if has_foreign {
            names.insert((global.name.module.clone(), global.name.name.clone()));
        }
    }
    names
}

fn infer_static_code_owners(program: &Program) -> BTreeMap<CodeId, String> {
    let mut owners = BTreeMap::new();
    for global in &program.globals {
        let mut work = vec![global.initializer];
        while let Some(id) = work.pop() {
            if owners.contains_key(&id) {
                continue;
            }
            owners.insert(id, global.name.module.clone());
            if let Some(func) = program.functions.get(&id) {
                let mut refs = BTreeSet::new();
                collect_block_codes(&func.body, &mut refs);
                work.extend(refs);
            }
        }
    }
    owners
}
