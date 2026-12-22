//! Loading [`VmImage`]s into a live [`VmSession`] and executing standalone images.

use std::collections::{BTreeMap, BTreeSet};
use std::slice;

use flick_core::iface::{self, Interface};
use flick_core::ir::memory::{CodeId, Name};

use super::save::canonical_closed_interface;
use super::{ImageError, VmImage, compiler_hash, memory_ir_hash};
use crate::ffi::LinkedFfi;
#[cfg(not(target_arch = "wasm32"))]
use crate::reference::execute_image_main_measured;
use crate::reference::{
    ExecutionReport, Heap, HostMode, SessionPersistentState, Value, allocate_execution_id,
    execute_main_with_persistent_state, execute_program_with_persistent_state,
};
use crate::sandbox::{SandboxConfig, check_program_capabilities, verify_image};
use crate::session::VmSession;
use crate::stdlib::ConsoleSink;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use crate::stdlib::HostBridge;

/// Summary returned by [`load_image_into_session`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoadReport {
    pub loaded_modules: Vec<String>,
    pub loaded_globals: Vec<Name>,
    pub restored_values: usize,
}

/// Validates hashes and imported interfaces, remaps `CodeId`s and `ObjectId`s
/// monotonically, and links `image` into `session`.
pub fn load_image_into_session(
    session: &mut VmSession,
    image: &VmImage,
) -> Result<LoadReport, ImageError> {
    load_selected(session, image, image.entry().map(slice::from_ref))
}

impl VmSession {
    /// Load an application for an explicit entry, as for `run --entry --attach`.
    pub fn load_image_for_entry(
        &mut self,
        image: &VmImage,
        entry: &Name,
    ) -> Result<LoadReport, ImageError> {
        self.load_image_for_entries(image, slice::from_ref(entry))
    }

    /// Load an image for several entries, checking the capabilities and
    /// services each of them reaches, as for a REPL session pinned to code.
    pub fn load_image_for_entries(
        &mut self,
        image: &VmImage,
        entries: &[Name],
    ) -> Result<LoadReport, ImageError> {
        if let Some(entry) =
            (entries.iter()).find(|e| !image.program.globals.iter().any(|g| &g.name == *e))
        {
            return Err(ImageError::Vm(format!(
                "unknown image entry `{}.{}`",
                entry.module, entry.name
            )));
        }
        load_selected(self, image, Some(entries))
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "sequential image verification, rollback-safe heap restore, and interface registration"
)]
fn load_selected(
    session: &mut VmSession,
    image: &VmImage,
    entries: Option<&[Name]>,
) -> Result<LoadReport, ImageError> {
    crate::ensure_host_installed();
    verify_loadable(image)?;
    verify_image(image)?;
    let cap_roots = image_capability_roots(image, entries);
    check_program_capabilities(&image.program, cap_roots.as_deref(), session.capabilities())?;

    let already_loaded = session.loaded_modules();
    for module in &image.manifest.modules {
        if already_loaded.contains(module) {
            return Err(ImageError::ModuleAlreadyLoaded(module.clone()));
        }
    }

    // Verify all external imported modules exist in `session` with identical interfaces.
    let first_module = image
        .manifest
        .modules
        .first()
        .cloned()
        .unwrap_or_else(|| "<image>".to_owned());
    for (dep, expected_iface) in &image.manifest.external_imports {
        if !already_loaded.contains(dep) {
            return Err(ImageError::MissingDependency {
                module: first_module.clone(),
                dependency: dep.clone(),
            });
        }
        let live_iface = canonical_closed_interface(session.modules.get(dep), dep)?;
        check_interfaces_identical(dep, expected_iface, &live_iface)?;
    }

    // Check cross-module references before allocating any live code or heap slots.
    image.check_linked_runtime(session, entries)?;

    // Validate heap snapshot indices before mutating `session`.
    for entry in &image.globals {
        if let Some(val) = &entry.value {
            image.heap.validate_value_indices(val)?;
        }
    }
    image.heap.validate_structure(&image.program.functions)?;

    // Merge program with monotonic CodeId remapping.
    let code_map = session
        .program
        .load_with_owners(&image.program, Some(&image.manifest.code_owners));

    let roots: Vec<Option<&super::heap_types::SnapValue>> =
        image.globals.iter().map(|g| g.value.as_ref()).collect();
    let default_module = image.manifest.modules.first().map(String::as_str);

    let prev_heap_limit = session.heap.byte_limit();
    if let Some(limit) = session.limits().heap_bytes {
        session.heap.set_byte_limit(Some(limit));
    }
    let restore_res = image
        .heap
        .restore(
            &mut session.heap,
            session.execution,
            &code_map,
            &roots,
            default_module,
        )
        .map_err(ImageError::from)
        .and_then(|restored| {
            if let Err(err) = session.heap.check_byte_limit() {
                let mut to_drop: Vec<Value> = restored.values.into_iter().flatten().collect();
                to_drop.extend(restored.cells);
                to_drop.extend(restored.lazies);
                let _ = session.heap.drop_values(to_drop);
                return Err(ImageError::Vm(err.to_string()));
            }
            Ok(restored)
        });
    session.heap.set_byte_limit(prev_heap_limit);

    let restored = match restore_res {
        Ok(restored) => restored,
        Err(err) => {
            // Roll back the program additions on any restoration error.
            for module in &image.manifest.modules {
                let _ = session.program.unload_module(module);
            }
            let live_codes = session.heap.live_code_ids();
            session.program.reclaim_retired_codes(&live_codes);
            return Err(err);
        }
    };

    let mut loaded_globals = Vec::with_capacity(image.globals.len());
    let mut restored_values = 0usize;
    for (entry, maybe_val) in image.globals.iter().zip(restored.values) {
        loaded_globals.push(entry.name.clone());
        if let Some(val) = maybe_val {
            session.persistent.globals.insert(entry.name.clone(), val);
            restored_values += 1;
        }
    }
    session.persistent.cells.extend(restored.cells);
    session.persistent.lazies.extend(restored.lazies);

    for rec in &image.interfaces {
        session
            .modules
            .insert(rec.name.clone(), rec.interface.clone());
        #[cfg(not(target_arch = "wasm32"))]
        for (binding_name, scheme) in &rec.foreign_schemes {
            session
                .binding_schemes
                .insert(Name::new(&rec.name, binding_name), scheme.clone());
        }
    }
    if session.root_layer_name.is_none()
        && let Some(root) = &image.manifest.root_layer
    {
        session.root_layer_name = Some(root.clone());
    }

    Ok(LoadReport {
        loaded_modules: image.manifest.modules.clone(),
        loaded_globals,
        restored_values,
    })
}

/// Executes `entry` in a standalone [`VmImage`] using the `main` protocol on
/// Reference, restoring any pre-initialized globals/heap snapshot before running.
pub fn execute_image_main_with_args(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
) -> Result<ExecutionReport, ImageError> {
    execute_image_main_opt_sink(
        heap,
        image,
        entry,
        fuel,
        host_mode,
        program_args,
        None,
        None,
    )
}

/// Executes `entry` in a standalone [`VmImage`] using the `main` protocol on
/// Reference, streaming console writes directly to `console_sink` in execution order.
pub fn execute_image_main_with_sink(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
) -> Result<ExecutionReport, ImageError> {
    execute_image_main_opt_sink(
        heap,
        image,
        entry,
        fuel,
        host_mode,
        program_args,
        Some(console_sink),
        None,
    )
}

/// Executes `entry` in a standalone [`VmImage`] using the `main` protocol on
/// Reference under `sandbox`, streaming console writes to `console_sink`.
pub fn execute_sandboxed_image_main_with_sink(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<ExecutionReport, ImageError> {
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    execute_image_main_opt_sink(
        heap,
        image,
        entry,
        fuel,
        host_mode,
        program_args,
        Some(console_sink),
        Some(sandbox),
    )
}

/// Executes `entry` in a standalone [`VmImage`] using the `main` protocol on
/// Reference under `sandbox`, streaming console writes to `console_sink` and
/// returning native GPU execution counters when GPU operations ran.
#[cfg(not(target_arch = "wasm32"))]
pub fn execute_sandboxed_image_main_with_sink_measured(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<(ExecutionReport, Option<flick_vm_core::GpuRunStats>), ImageError> {
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    execute_image_main_opt_sink_inner(
        heap,
        image,
        entry,
        fuel,
        host_mode,
        program_args,
        Some(console_sink),
        Some(sandbox),
        true,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal standalone image runner"
)]
fn execute_image_main_opt_sink(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
) -> Result<ExecutionReport, ImageError> {
    Ok(execute_image_main_opt_sink_inner(
        heap,
        image,
        entry,
        fuel,
        host_mode,
        program_args,
        console_sink,
        sandbox,
        false,
    )?
    .0)
}

#[cfg(not(target_arch = "wasm32"))]
type GpuStatsSlot = Option<flick_vm_core::GpuRunStats>;
#[cfg(target_arch = "wasm32")]
type GpuStatsSlot = ();

#[expect(
    clippy::too_many_arguments,
    reason = "internal standalone image runner"
)]
fn execute_image_main_opt_sink_inner(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
    measured: bool,
) -> Result<(ExecutionReport, GpuStatsSlot), ImageError> {
    crate::ensure_host_installed();
    verify_loadable(image)?;
    verify_image(image)?;
    image.check_compiled_runtime(entry)?;
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
    let mut bridge = if image.needs_bridge(entry) {
        if let Some(cfg) = sandbox {
            let roots = [entry.clone()];
            check_program_capabilities(image.program(), Some(&roots), cfg.capabilities)?;
            if cfg != &SandboxConfig::unrestricted() {
                return Err(ImageError::Vm(
                    "sandbox policy denied the JS host bridge".into(),
                ));
            }
        }
        if host_mode != HostMode::LiveOs {
            return Err(ImageError::Vm(
                "the JS host bridge requires a live host".into(),
            ));
        }
        Some(HostBridge::new().map_err(|err| ImageError::Vm(err.to_string()))?)
    } else {
        None
    };
    let execution = allocate_execution_id();
    let persistent = restore_standalone_persistent(heap, image, execution)?;
    #[cfg(not(target_arch = "wasm32"))]
    if measured {
        return Ok(execute_image_main_measured(
            heap,
            &image.program,
            execution,
            entry,
            image.root_layer(),
            persistent,
            fuel,
            host_mode,
            program_args,
            console_sink,
            sandbox,
            #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
            bridge.as_mut().map(|b| b as &mut _),
        ));
    }
    #[cfg(target_arch = "wasm32")]
    let _ = measured;
    let report = execute_main_with_persistent_state(
        heap,
        &image.program,
        execution,
        entry,
        image.root_layer(),
        persistent,
        fuel,
        host_mode,
        program_args,
        console_sink,
        sandbox,
        #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
        bridge.as_mut().map(|b| b as &mut _),
    );
    #[cfg(not(target_arch = "wasm32"))]
    let no_gpu = None;
    #[cfg(target_arch = "wasm32")]
    let no_gpu = ();
    Ok((report, no_gpu))
}

/// Executes `entry` with `arguments` in a standalone [`VmImage`] on Reference,
/// restoring any pre-initialized globals/heap snapshot before running.
pub fn execute_image_program(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
) -> Result<ExecutionReport, ImageError> {
    crate::ensure_host_installed();
    verify_loadable(image)?;
    verify_image(image)?;
    image.check_compiled_runtime(entry)?;
    let execution = allocate_execution_id();
    let persistent = restore_standalone_persistent(heap, image, execution)?;
    Ok(execute_program_with_persistent_state(
        heap,
        &image.program,
        execution,
        entry,
        arguments,
        persistent,
        fuel,
        host_mode,
    ))
}

pub(super) fn restore_standalone_persistent(
    heap: &mut Heap,
    image: &VmImage,
    execution: usize,
) -> Result<SessionPersistentState, ImageError> {
    crate::ensure_host_installed();
    if !image.has_initialized_globals() && image.heap.objects.is_empty() {
        return Ok(SessionPersistentState::default());
    }
    let identity_codes: BTreeMap<CodeId, CodeId> =
        image.program.functions.keys().map(|&id| (id, id)).collect();
    let roots: Vec<Option<&super::heap_types::SnapValue>> =
        image.globals.iter().map(|g| g.value.as_ref()).collect();
    let default_module = image.manifest.modules.first().map(String::as_str);
    let restored = image
        .heap
        .restore(heap, execution, &identity_codes, &roots, default_module)?;
    let mut globals = BTreeMap::new();
    for (entry, maybe_val) in image.globals.iter().zip(restored.values) {
        if let Some(val) = maybe_val {
            globals.insert(entry.name.clone(), val);
        }
    }
    Ok(SessionPersistentState {
        globals,
        cells: restored.cells,
        lazies: restored.lazies,
        native_ffi: LinkedFfi::empty(),
    })
}

/// Selects the roots for link-time capability checking when loading `image`.
///
/// Images lowered with `Host.live` carry transitive `Host.*` / `std` root-layer
/// helper globals (such as `ChildProcess.*` or `File.*`) even when user modules
/// never call them. Checking from the declared `entry`, or from globals owned
/// by the image's user `interfaces` (falling back to all non-`Host.live`
/// globals for synthetic images without interfaces), prevents false denials on
/// unused root-layer services while still statically rejecting any capability
/// actually reachable from user code.
fn image_capability_roots(image: &VmImage, entries: Option<&[Name]>) -> Option<Vec<Name>> {
    if let Some(entries) = entries {
        return Some(entries.to_vec());
    }
    // REPL snapshots and library images lowered with `Host.live` carry
    // transitive `std` / `Host.live` helper modules (`ChildProcess`, `File`, ...)
    // in `image.interfaces` (with empty synthesized interfaces for library builds)
    // even when user code never calls them. Checking from `Repl.*` globals or
    // from user modules that actually declare exports still statically rejects
    // any capability reachable from user code without false denials on unused
    // root-layer services.
    if let Some(root_layer) = &image.manifest.root_layer {
        let repl_roots: Vec<Name> = image
            .program
            .globals
            .iter()
            .filter(|g| g.name.module.starts_with("Repl."))
            .map(|g| g.name.clone())
            .collect();
        if !repl_roots.is_empty() {
            return Some(repl_roots);
        }
        let exported_modules: BTreeSet<&str> = image
            .interfaces
            .iter()
            .filter(|rec| !rec.interface.exports.is_empty() && rec.name != root_layer.module)
            .map(|rec| rec.name.as_str())
            .collect();
        if !exported_modules.is_empty() {
            let roots: Vec<Name> = image
                .program
                .globals
                .iter()
                .filter(|g| exported_modules.contains(g.name.module.as_str()))
                .map(|g| g.name.clone())
                .collect();
            if !roots.is_empty() {
                return Some(roots);
            }
        }
    }
    if !image.interfaces.is_empty() {
        let user_modules: BTreeSet<&str> = image
            .interfaces
            .iter()
            .map(|rec| rec.name.as_str())
            .collect();
        let skip_host_live = image.program.globals.len() > 1;
        let roots: Vec<Name> = image
            .program
            .globals
            .iter()
            .filter(|g| user_modules.contains(g.name.module.as_str()))
            .filter(|g| !(skip_host_live && g.name.module == "Host" && g.name.name == "live"))
            .map(|g| g.name.clone())
            .collect();
        if !roots.is_empty() {
            return Some(roots);
        }
    }
    None
}

/// Checks that this build can load `image` and that it needs no VM plugin:
/// a host that links none must not run the program without them.
pub(super) fn verify_loadable(image: &VmImage) -> Result<(), ImageError> {
    let expected_compiler = compiler_hash();
    if image.compiler_hash != expected_compiler {
        return Err(ImageError::CompilerHashMismatch {
            expected: expected_compiler,
            found: image.compiler_hash,
        });
    }
    let expected_ir = memory_ir_hash();
    if image.memory_ir_hash != expected_ir {
        return Err(ImageError::MemoryIrHashMismatch {
            expected: expected_ir,
            found: image.memory_ir_hash,
        });
    }
    if let Some(plugin) = image.plugins().first() {
        return Err(ImageError::Vm(plugin.unsupported("this route")));
    }
    Ok(())
}

fn check_interfaces_identical(
    dependency: &str,
    expected: &Interface,
    found: &Interface,
) -> Result<(), ImageError> {
    let exp_fp = iface::fingerprint(expected).map_err(|detail| ImageError::OpenInterface {
        module: dependency.to_owned(),
        detail,
    })?;
    let found_fp = iface::fingerprint(found).map_err(|detail| ImageError::OpenInterface {
        module: dependency.to_owned(),
        detail,
    })?;
    if exp_fp != found_fp || canonicalize(expected) != canonicalize(found) {
        return Err(ImageError::InterfaceMismatch {
            dependency: dependency.to_owned(),
            expected: exp_fp,
            found: found_fp,
        });
    }
    Ok(())
}

fn canonicalize(iface: &Interface) -> Interface {
    let mut bare = iface.clone();
    bare.dependencies.clear();
    bare.source = None;
    bare.docs.clear();
    #[cfg(not(target_arch = "wasm32"))]
    bare.local_schemes.clear();
    for export in &mut bare.exports {
        export.at = None;
    }
    bare
}
