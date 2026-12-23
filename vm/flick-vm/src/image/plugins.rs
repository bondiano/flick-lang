//! Verification, linking, and tier execution for `[package] vm-plugin`
//! components bundled inside a standalone [`VmImage`].

use std::sync::Arc;

use flick_core::iface::{Decl, Entity, Export, Interface, Namespace};
use flick_core::ir::memory::Name;

use super::{BundledVmPlugin, ImageError, ModuleRecord, VmImage};
use crate::engine::{self, native};
use crate::plugins::{ComponentPin, Linked, PluginError, Plugins, WasmtimePlugin};
use crate::reference::{self, ExecutionReport, Heap, HostMode};
use crate::sandbox::{CapabilitySet, SandboxConfig, verify_image};
use crate::session::VmSession;
use crate::stdlib::ConsoleSink;

pub(super) type PreparedSessionPlugins = (Plugins, Vec<(String, String)>);

/// Loads the plugins `image` brings to `session`: none when the session runs
/// the same ones, whose live instances it keeps.
///
/// # Errors
/// A plugin that fails its checks, or a session that runs other plugins: one
/// set would replace the other under code that is already loaded.
pub(super) fn prepare_session_plugins(
    session: &VmSession,
    image: &VmImage,
) -> Result<Option<PreparedSessionPlugins>, ImageError> {
    let running = session.bundled_vm_plugins();
    if image.vm_plugins().is_empty() || image.vm_plugins() == running {
        return Ok(None);
    }
    if !running.is_empty() {
        return Err(ImageError::Vm(
            "the image brings other VM plugins than the session runs: load it in a session of its own"
                .into(),
        ));
    }
    load_image_plugins(image.vm_plugins(), session.capabilities()).map(Some)
}

pub(super) fn install_session_plugins(
    session: &mut VmSession,
    image: &VmImage,
    loaded: Option<PreparedSessionPlugins>,
) -> Result<(), ImageError> {
    for iface in image_declaration_interfaces(image.interfaces()) {
        session
            .module_declarations
            .insert(iface.module.clone(), iface);
    }
    if let Some((plugins, packages)) = loaded {
        session.install_vm_plugins(plugins, packages, image.vm_plugins().to_vec());
    }
    session.relink_vm_plugins().map_err(ImageError::Vm)
}

/// Loads every bundled VM plugin component into a [`Plugins`] registry,
/// verifying each `vm-plugin.json` pin, SHA-256 digest, WIT API version range,
/// and `capabilities`. Returns `(plugins, package_by_plugin_id)`.
pub fn load_image_plugins(
    bundled: &[BundledVmPlugin],
    capabilities: CapabilitySet,
) -> Result<(Plugins, Vec<(String, String)>), ImageError> {
    let mut plugins = Plugins::new();
    let mut packages = Vec::with_capacity(bundled.len());
    for entry in bundled {
        let refuse =
            |reason: String| ImageError::Vm(format!("package `{}`: {reason}", entry.package));
        let pin = ComponentPin::from_json(&entry.pin_json)
            .map_err(|e| refuse(format!("`vm-plugin.json` is no VM plugin pin: {e}")))?;
        let host =
            WasmtimePlugin::load_with_capabilities(&pin, &entry.component_wasm, capabilities)
                .map_err(|e| refuse(e.to_string()))?;
        let descriptor = plugins
            .load(Arc::new(host), capabilities)
            .map_err(|e| refuse(e.to_string()))?;
        packages.push((descriptor.id.clone(), entry.package.clone()));
    }
    Ok((plugins, packages))
}

/// Reconstructs closed module declaration interfaces from [`VmImage::interfaces`],
/// merging non-exported `foreign_schemes` back into exports so plugin signature
/// linking validates private `foreign ... from "plugin:<id>"` bindings too.
pub(super) fn image_declaration_interfaces(records: &[ModuleRecord]) -> Vec<Interface> {
    records
        .iter()
        .map(|rec| {
            let mut iface = rec.interface.clone();
            for (name, scheme) in &rec.foreign_schemes {
                if iface.find(Namespace::Value, name).is_none() {
                    iface.exports.push(Export {
                        entity: Entity {
                            module: rec.name.clone(),
                            namespace: Namespace::Value,
                            name: name.clone(),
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
            }
            iface
        })
        .collect()
}

fn plugin_of(error: &PluginError) -> Option<&str> {
    match error {
        PluginError::Unbound { plugin, .. } | PluginError::Signature { plugin, .. } => Some(plugin),
        _ => None,
    }
}

/// Verifies and links all bundled VM plugins in `image` under `capabilities`.
/// Returns `Ok(None)` when `image` has no bundled plugins and no `plugin:`
/// foreign calls (or when linking succeeds with an empty registry and full
/// capabilities).
pub fn link_image_plugins(
    image: &VmImage,
    capabilities: CapabilitySet,
) -> Result<Option<Linked>, ImageError> {
    let (plugins, packages) = load_image_plugins(image.vm_plugins(), capabilities)?;
    let interfaces = if packages.is_empty() {
        Vec::new()
    } else {
        image_declaration_interfaces(image.interfaces())
    };
    let linked = plugins.link(image.program(), &interfaces).map_err(|e| {
        let package = packages
            .iter()
            .find(|(id, _)| plugin_of(&e) == Some(id.as_str()))
            .map(|(_, package)| package.as_str());
        match package {
            Some(pkg) => ImageError::Vm(format!("package `{pkg}`: {e}")),
            None => ImageError::Vm(e.to_string()),
        }
    })?;
    Ok((!packages.is_empty()).then_some(linked))
}

fn check_image_for_plugin_run(image: &VmImage, entry: &Name) -> Result<(), ImageError> {
    crate::ensure_host_installed();
    image.verify_hashes()?;
    verify_image(image)?;
    image.check_compiled_runtime(entry)?;
    if image.has_initialized_globals() || !image.heap.objects.is_empty() {
        return Err(ImageError::Vm(
            "warm images with snapshotted globals do not support bundled VM plugins yet".into(),
        ));
    }
    Ok(())
}

/// Executes `entry` in a standalone [`VmImage`] on Reference with linked VM
/// `plugins` under `sandbox`.
#[expect(clippy::too_many_arguments, reason = "sandboxed plugin image runner")]
pub fn execute_sandboxed_image_main_with_plugins(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
    plugins: &Linked,
) -> Result<ExecutionReport, ImageError> {
    check_image_for_plugin_run(image, entry)?;
    Ok(reference::execute_main_with_plugins(
        heap,
        image.program(),
        entry,
        image.root_layer(),
        host_mode,
        sandbox,
        plugins,
        program_args,
        Some(console_sink),
    ))
}

/// Executes `entry` in a standalone [`VmImage`] on the Engine with linked VM
/// `plugins` under `sandbox`.
#[expect(clippy::too_many_arguments, reason = "sandboxed plugin image runner")]
pub fn execute_sandboxed_image_main_engine_with_plugins(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
    plugins: &Linked,
) -> Result<ExecutionReport, ImageError> {
    check_image_for_plugin_run(image, entry)?;
    engine::execute_main_with_plugins(
        heap,
        image.program(),
        entry,
        image.root_layer(),
        host_mode,
        sandbox,
        plugins,
        program_args,
        Some(console_sink),
    )
    .map_err(|err| ImageError::Vm(err.to_string()))
}

/// Executes `entry` in a standalone [`VmImage`] on Engine+native with linked VM
/// `plugins` under `sandbox`.
#[expect(clippy::too_many_arguments, reason = "sandboxed plugin image runner")]
pub fn execute_sandboxed_image_main_native_with_plugins(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
    plugins: &Linked,
) -> Result<ExecutionReport, ImageError> {
    check_image_for_plugin_run(image, entry)?;
    native::execute_main_with_plugins(
        heap,
        image.program(),
        entry,
        image.root_layer(),
        host_mode,
        sandbox,
        plugins,
        program_args,
        Some(console_sink),
    )
    .map_err(|err| ImageError::Vm(err.to_string()))
}
