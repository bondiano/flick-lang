//! The VM plugins the packages of a project ship, `[package] vm-plugin`:
//! each is checked against its pin and linked to the program before the
//! program starts, and the run calls one instance of each.

use std::collections::BTreeMap;
use std::fmt::Display;
use std::fs;
use std::process::ExitCode;
use std::sync::Arc;

use flick_backend::Verb;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::Interface;
use flick_core::ir::memory::{Name as MemoryName, Program};
use flick_core::project::{self, Compiled, Project};
use flick_core::source::SourceMap;
use flick_vm::engine::{self, native};
use flick_vm::image::ImagePlugin;
use flick_vm::plugins::{
    ComponentPin, Linked, PluginError, PluginInvoker, Plugins, WasmtimePlugin,
};
use flick_vm::reference::{self, Heap, HostMode, TestSandbox};
use flick_vm::sandbox::{CapabilitySet, SandboxConfig};

use super::descriptor::parse_sandbox_config;
use super::run::prepare_failure;
use super::run_image::StdioConsoleSink;
use super::signals::{finish_signalled, interruptible};
use super::{VmTier, descriptor};
use crate::args::GlobalArguments;
use crate::backends::options;
use crate::sources::FsHost;

/// The pin and the component in the directory `vm-plugin` names.
const PIN: &str = "vm-plugin.json";
const COMPONENT: &str = "component.wasm";

/// The capabilities `capabilities`, `allow-capability` and
/// `deny-capability` grant a run or a test run: every one by default.
pub(super) fn capabilities(
    verb: Verb,
    given: &BTreeMap<String, Vec<String>>,
    project: Option<&Project>,
) -> Result<CapabilitySet, Vec<Diagnostic>> {
    let resolved = options::resolve(&descriptor(), verb, project, given)?;
    parse_sandbox_config(&resolved).map(|sandbox| sandbox.capabilities)
}

/// The VM plugin of each package of `project` that ships one, unchecked.
pub(crate) fn shipped(project: Option<&Project>) -> Result<Vec<ImagePlugin>, Diagnostic> {
    let packages = project.map_or_else(Vec::new, |project| {
        project::vm_plugins(&FsHost::new(), &mut SourceMap::default(), project)
    });
    (packages.into_iter())
        .map(|(package, dir)| {
            let read = |file: &str| {
                let path = dir.join(file);
                fs::read(&path).map_err(|e| {
                    let reason = format!("cannot read `{}`: {e}", path.display());
                    failed(Some(&package), reason)
                })
            };
            let pin = String::from_utf8(read(PIN)?).map_err(|e| no_pin(&package, &e))?;
            let component = read(COMPONENT)?;
            Ok(ImagePlugin {
                package,
                pin,
                component,
            })
        })
        .collect()
}

/// Refuses a program one of whose packages ships a plugin on `route`,
/// which links none.
pub(crate) fn refuse(shipped: &[ImagePlugin], route: &str) -> Result<(), Diagnostic> {
    match shipped.first() {
        Some(plugin) => {
            let message = plugin.unsupported(route);
            Err(Diagnostic::new(codes::P012, Severity::Error, message))
        }
        None => Ok(()),
    }
}

/// The interfaces of `modules` with their private bindings.
pub(super) fn declarations(modules: &[Compiled]) -> Vec<Interface> {
    modules.iter().map(|m| (*m.declarations).clone()).collect()
}

/// Loads the `shipped` plugins under `capabilities`, each checked against
/// its pin, and links them to `program`, whose modules have `interfaces`;
/// `None` when there is none and the run grants every capability, a run the
/// usual path takes.
pub(super) fn link(
    shipped: &[ImagePlugin],
    interfaces: impl FnOnce() -> Vec<Interface>,
    program: &Program,
    capabilities: CapabilitySet,
) -> Result<Option<Linked>, Diagnostic> {
    let mut plugins = Plugins::new();
    // the package that ships each plugin, by the plugin's id
    let mut packages = Vec::new();
    for plugin in shipped {
        let package = plugin.package.as_str();
        let refuse = |e: PluginError| failed(Some(package), e.to_string());
        let pin = ComponentPin::from_json(&plugin.pin).map_err(|e| no_pin(package, &e))?;
        let host = WasmtimePlugin::load(&pin, &plugin.component).map_err(refuse)?;
        let descriptor = plugins.load(Arc::new(host), capabilities).map_err(refuse)?;
        packages.push((descriptor.id.clone(), package));
    }
    // with no plugin loaded, a plugin binding fails before any type is read
    let interfaces = if packages.is_empty() {
        Vec::new()
    } else {
        interfaces()
    };
    // a binding of a plugin no package ships fails here, before the run
    let linked = plugins.link(program, &interfaces).map_err(|e| {
        let package = (packages.iter())
            .find(|(id, _)| plugin_of(&e) == Some(id.as_str()))
            .map(|(_, package)| *package);
        failed(package, e.to_string())
    })?;
    Ok((!packages.is_empty() || capabilities != CapabilitySet::all()).then_some(linked))
}

fn no_pin(package: &str, error: &dyn Display) -> Diagnostic {
    let reason = format!("`{PIN}` is no VM plugin pin: {error}");
    failed(Some(package), reason)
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

/// What every suite of a sandboxed test run shares: one instance of each
/// plugin.
pub(super) struct SuiteSandbox {
    pub(super) plugins: Linked,
    pub(super) config: SandboxConfig,
    invoker: Arc<dyn PluginInvoker>,
}

impl SuiteSandbox {
    pub(super) fn new(plugins: Linked, capabilities: CapabilitySet) -> Self {
        Self {
            invoker: plugins.as_invoker(),
            config: SandboxConfig::unrestricted().with_capabilities(capabilities),
            plugins,
        }
    }

    pub(super) const fn as_test(&self) -> TestSandbox<'_> {
        TestSandbox {
            config: &self.config,
            plugins: &self.invoker,
        }
    }
}

/// Runs `entry` of `program` on `tier` with `plugins` in a sandbox of
/// `capabilities` and no limit.
#[expect(clippy::too_many_arguments, reason = "sandboxed VM run inputs")]
pub(super) fn run(
    tier: VmTier,
    program: &Program,
    root: Option<&MemoryName>,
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
    let mode = HostMode::LiveOs;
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
