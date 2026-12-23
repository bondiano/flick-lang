//! The VM plugins the packages of a project ship, `[package] vm-plugin`:
//! each is checked against its pin and linked to the program before the
//! program starts, and the run calls one instance of each.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::ExitCode;
use std::sync::Arc;

use flick_backend::Verb;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::Interface;
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::{self, Compiled, Project};
use flick_core::source::SourceMap;
use flick_vm::engine::{self, native};
use flick_vm::image::{BundledVmPlugin, VmImage, link_image_plugins};
use flick_vm::plugins::{ComponentPin, Linked, PluginError, Plugins, WasmtimePlugin};
use flick_vm::reference::{self, Heap, HostMode};
use flick_vm::sandbox::{CapabilitySet, SandboxConfig};

use super::descriptor::parse_sandbox_config;
use super::lower::LoweredProgram;
use super::run::prepare_failure;
use super::run_image::StdioConsoleSink;
use super::signals::{finish_signalled, interruptible};
use super::{VmTier, descriptor};
use crate::args::{GlobalArguments, RunArguments};
use crate::backends::options;
use crate::sources::FsHost;

/// The pin and the component in the directory `vm-plugin` names.
const PIN: &str = "vm-plugin.json";
const COMPONENT: &str = "component.wasm";

/// Loaded project VM plugins ready to link against one program or install into
/// a persistent REPL / `--attach` session.
pub(crate) struct LoadedProjectPlugins {
    pub(crate) plugins: Plugins,
    pub(crate) packages: Vec<(String, String)>,
    pub(crate) bundled: Vec<BundledVmPlugin>,
}

/// The capabilities `capabilities`, `allow-capability` and
/// `deny-capability` grant for `verb`: every one by default.
pub(super) fn capabilities_for(
    verb: Verb,
    backend_options: &BTreeMap<String, Vec<String>>,
    project: Option<&Project>,
) -> Result<CapabilitySet, Vec<Diagnostic>> {
    let resolved = options::resolve(&descriptor(), verb, project, backend_options)?;
    parse_sandbox_config(&resolved).map(|sandbox| sandbox.capabilities)
}

/// The capabilities `capabilities`, `allow-capability` and
/// `deny-capability` grant the run: every one by default.
pub(super) fn capabilities(
    options: &RunArguments,
    project: Option<&Project>,
) -> Result<CapabilitySet, Vec<Diagnostic>> {
    capabilities_for(Verb::Run, &options.backend_options, project)
}

/// Reads and verifies every `[package] vm-plugin` of `project` so it can be
/// embedded into a standalone `.fvm` image or Quickbin executable.
pub(super) fn bundle(project: Option<&Project>) -> Result<Vec<BundledVmPlugin>, Diagnostic> {
    let Some(project) = project else {
        return Ok(Vec::new());
    };
    let shipped = project::vm_plugins(&FsHost::new(), &mut SourceMap::default(), project);
    let mut bundled = Vec::with_capacity(shipped.len());
    for (package, dir) in shipped {
        let (pin_json, component_wasm, _) =
            read_verified_plugin(&package, &dir, CapabilitySet::all())?;
        bundled.push(BundledVmPlugin {
            package,
            pin_json,
            component_wasm,
        });
    }
    Ok(bundled)
}

/// Loads every `[package] vm-plugin` of `project` under `capabilities`,
/// returning `None` when no package of `project` ships a VM plugin.
pub(crate) fn load_for_project(
    project: &Project,
    capabilities: CapabilitySet,
) -> Result<Option<LoadedProjectPlugins>, Diagnostic> {
    let shipped = project::vm_plugins(&FsHost::new(), &mut SourceMap::default(), project);
    if shipped.is_empty() {
        return Ok(None);
    }
    let mut plugins = Plugins::new();
    let mut packages = Vec::with_capacity(shipped.len());
    let mut bundled = Vec::with_capacity(shipped.len());
    for (package, dir) in shipped {
        let (pin_json, component_wasm, host) =
            read_verified_plugin(&package, &dir, capabilities)?;
        let descriptor = plugins
            .load(Arc::new(host), capabilities)
            .map_err(|e| failed(Some(&package), e.to_string()))?;
        packages.push((descriptor.id.clone(), package.clone()));
        bundled.push(BundledVmPlugin {
            package,
            pin_json,
            component_wasm,
        });
    }
    Ok(Some(LoadedProjectPlugins {
        plugins,
        packages,
        bundled,
    }))
}

fn read_verified_plugin(
    package: &str,
    dir: &Path,
    capabilities: CapabilitySet,
) -> Result<(String, Vec<u8>, WasmtimePlugin), Diagnostic> {
    let refuse = |reason: String| failed(Some(package), reason);
    let read = |file: &str| {
        let path = dir.join(file);
        fs::read(&path).map_err(|e| refuse(format!("cannot read `{}`: {e}", path.display())))
    };
    let pin_json = String::from_utf8(read(PIN)?)
        .map_err(|e| refuse(format!("`{PIN}` is no VM plugin pin: {e}")))?;
    let pin = ComponentPin::from_json(&pin_json)
        .map_err(|e| refuse(format!("`{PIN}` is no VM plugin pin: {e}")))?;
    let component_wasm = read(COMPONENT)?;
    let host = WasmtimePlugin::load_with_capabilities(&pin, &component_wasm, capabilities)
        .map_err(|e| refuse(e.to_string()))?;
    Ok((pin_json, component_wasm, host))
}

/// Loads the VM plugin of each package of `project` that ships one under
/// `capabilities` and links them to `lowered`, whose modules are
/// `modules`; `None` when no package ships one and the run grants every
/// capability, a run the usual path takes.
pub(super) fn link(
    project: Option<&Project>,
    modules: &[Compiled],
    lowered: &LoweredProgram,
    capabilities: CapabilitySet,
) -> Result<Option<Linked>, Diagnostic> {
    let loaded = match project {
        Some(project) => load_for_project(project, capabilities)?,
        None => None,
    };
    let (plugins, packages) = match loaded {
        Some(loaded) => (loaded.plugins, loaded.packages),
        None => (Plugins::new(), Vec::new()),
    };
    // with no plugin loaded, a plugin binding fails before any type is read
    let interfaces: Vec<Interface> = if packages.is_empty() {
        Vec::new()
    } else {
        modules.iter().map(|m| (*m.declarations).clone()).collect()
    };
    // a binding of a plugin no package ships fails here, before the run
    let linked = plugins.link(&lowered.program, &interfaces).map_err(|e| {
        let package = (packages.iter())
            .find(|(id, _)| plugin_of(&e) == Some(id.as_str()))
            .map(|(_, package)| package.as_str());
        failed(package, e.to_string())
    })?;
    Ok((!packages.is_empty() || capabilities != CapabilitySet::all()).then_some(linked))
}

/// Verifies and links any `[package] vm-plugin` components bundled in `image`
/// under `capabilities`.
pub(super) fn link_image(
    image: &VmImage,
    capabilities: CapabilitySet,
) -> Result<Option<Linked>, Diagnostic> {
    link_image_plugins(image, capabilities)
        .map_err(|err| Diagnostic::new(codes::P035, Severity::Error, err.to_string()))
}

fn plugin_of(error: &PluginError) -> Option<&str> {
    match error {
        PluginError::Unbound { plugin, .. } | PluginError::Signature { plugin, .. } => Some(plugin),
        _ => None,
    }
}

fn failed(package: Option<&str>, reason: String) -> Diagnostic {
    let message = match package {
        Some(package) => format!("package `{package}`: {reason}"),
        None => reason,
    };
    Diagnostic::new(codes::P035, Severity::Error, message)
}

/// Runs `entry` of `lowered` on `tier` with `plugins` in a sandbox of
/// `capabilities` and no limit.
#[expect(clippy::too_many_arguments, reason = "sandboxed VM run inputs")]
pub(super) fn run(
    tier: VmTier,
    lowered: &LoweredProgram,
    entry: &MemoryName,
    plugins: &Linked,
    capabilities: CapabilitySet,
    program_args: Vec<String>,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let mut heap = Heap::new();
    let mut sink = StdioConsoleSink;
    let sandbox = SandboxConfig::unrestricted().with_capabilities(capabilities);
    let (program, root, mode) = (&lowered.program, lowered.root.as_ref(), HostMode::LiveOs);
    let (result, signal) = interruptible(|| match tier {
        VmTier::Reference => Ok(reference::execute_main_with_plugins(
            &mut heap,
            program,
            entry,
            root,
            mode,
            &sandbox,
            plugins,
            program_args,
            Some(&mut sink),
        )),
        VmTier::Engine => engine::execute_main_with_plugins(
            &mut heap,
            program,
            entry,
            root,
            mode,
            &sandbox,
            plugins,
            program_args,
            Some(&mut sink),
        ),
        VmTier::EngineNative => native::execute_main_with_plugins(
            &mut heap,
            program,
            entry,
            root,
            mode,
            &sandbox,
            plugins,
            program_args,
            Some(&mut sink),
        ),
    });
    match result {
        Ok(report) => finish_signalled(&mut heap, report, signal),
        Err(err) => prepare_failure(&err, sources, global),
    }
}
