//! The VM plugins the packages of a project ship, `[package] vm-plugin`:
//! each is checked against its pin and linked to the program before the
//! program starts, and the run calls one instance of each.

use std::fs;
use std::process::ExitCode;
use std::sync::Arc;

use flick_backend::Verb;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::Interface;
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::{self, Compiled, Project};
use flick_core::source::SourceMap;
use flick_vm::engine::{self, native};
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

/// The capabilities `capabilities`, `allow-capability` and
/// `deny-capability` grant the run: every one by default.
pub(super) fn capabilities(
    options: &RunArguments,
    project: Option<&Project>,
) -> Result<CapabilitySet, Vec<Diagnostic>> {
    let resolved = options::resolve(&descriptor(), Verb::Run, project, &options.backend_options)?;
    parse_sandbox_config(&resolved).map(|sandbox| sandbox.capabilities)
}

/// Refuses capability options for a `.fvm` image, which runs outside the
/// sandbox; shortcut: until an image run takes a sandbox and VM plugins.
pub(super) fn image_capabilities(
    options: &RunArguments,
    project: Option<&Project>,
) -> Result<(), Vec<Diagnostic>> {
    if capabilities(options, project)? == CapabilitySet::all() {
        return Ok(());
    }
    let message = "capability options of `flick run` do not apply to a `.fvm` image yet";
    Err(vec![Diagnostic::new(codes::P012, Severity::Error, message)])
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
    let shipped = project.map_or_else(Vec::new, |project| {
        project::vm_plugins(&FsHost::new(), &mut SourceMap::default(), project)
    });
    let mut plugins = Plugins::new();
    // the package that ships each plugin, by the plugin's id
    let mut packages = Vec::new();
    for (package, dir) in shipped {
        let refuse = |reason: String| failed(Some(&package), reason);
        let read = |file: &str| {
            let path = dir.join(file);
            fs::read(&path).map_err(|e| refuse(format!("cannot read `{}`: {e}", path.display())))
        };
        let pin = String::from_utf8(read(PIN)?)
            .map_err(|e| e.to_string())
            .and_then(|text| ComponentPin::from_json(&text))
            .map_err(|e| refuse(format!("`{PIN}` is no VM plugin pin: {e}")))?;
        let host =
            WasmtimePlugin::load(&pin, &read(COMPONENT)?).map_err(|e| refuse(e.to_string()))?;
        let descriptor =
            (plugins.load(Arc::new(host), capabilities)).map_err(|e| refuse(e.to_string()))?;
        packages.push((descriptor.id.clone(), package));
    }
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
