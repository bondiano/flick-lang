//! The fixture of the VM plugin tests: the program of `vm/tests/plugin-fixture`
//! lowered for the VM, its pinned component, and plugins written in Rust
//! that share the fixture's functions but break one rule each.
#![allow(dead_code)]

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::slice;
use std::sync::Arc;
use std::sync::atomic::{AtomicI32, AtomicU32, Ordering};

use flick_core::diagnostics::Severity;
use flick_core::iface::Interface;
use flick_core::ir::memory::{Name, Program};
use flick_core::project::{self, Host};
use flick_core::repl::lower_compilation;
use flick_core::source::SourceMap;
use flick_test_vm_fixture as fixture;
use flick_vm::engine::{self, native};
use flick_vm::plugins::{
    ComponentPin, Descriptor, Function, Linked, PluginError, PluginHost, PluginValue, Plugins,
    WasmtimePlugin,
};
use flick_vm::reference::{self, ExecutionReport, Heap, HostMode, ProgramOutcome};
use flick_vm::sandbox::{CapabilitySet, SandboxConfig};

pub const EXPECTED_REFERENCE: &str = "unprepared: hello, vm, 159, calls 1 2\n";
pub const EXPECTED_PREPARED: &str = "prepared: hello, vm, 159, calls 1 2\n";

fn fixture_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/plugin-fixture")
}

struct Disk;

impl Host for Disk {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        fs::read(path)
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

/// The fixture program, lowered with `main` of `App.Main` as its entry.
pub struct Lowered {
    pub program: Program,
    pub entry: Name,
    pub root: Option<Name>,
    /// Every module's declarations, as the link checks them.
    pub interfaces: Vec<Interface>,
}

pub fn lower_fixture() -> Lowered {
    let fixture = fixture_dir();
    let roots = [
        fixture.join("plugin/flick/VmFixture.fl"),
        fixture.join("src/App/Main.fl"),
    ];
    let mut sources = SourceMap::default();
    let (diagnostics, compilation) = project::compile(&Disk, &mut sources, None, &roots);
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "the fixture compiles: {diagnostics:?}"
    );
    let entry = Name::new("App.Main", "main");
    let lowered = lower_compilation(&compilation, slice::from_ref(&entry), false)
        .expect("the fixture lowers for the VM");
    Lowered {
        program: lowered.program,
        entry,
        root: lowered.root,
        interfaces: compilation
            .modules
            .iter()
            .map(|m| (*m.declarations).clone())
            .collect(),
    }
}

/// The pinned component and its pin.
pub fn component() -> (ComponentPin, Vec<u8>) {
    let package = fixture_dir().join("plugin/package");
    let pin = fs::read_to_string(package.join("vm-plugin.json")).expect("the pin");
    let bytes = fs::read(package.join("component.wasm")).expect("the component");
    (ComponentPin::from_json(&pin).expect("a pin"), bytes)
}

pub fn wasmtime_fixture() -> Arc<dyn PluginHost> {
    let (pin, bytes) = component();
    Arc::new(WasmtimePlugin::load(&pin, &bytes).expect("the pinned component loads"))
}

pub fn link(host: Arc<dyn PluginHost>, lowered: &Lowered) -> Result<Linked, PluginError> {
    let mut plugins = Plugins::new();
    plugins.load(host, CapabilitySet::all())?;
    plugins.link(&lowered.program, &lowered.interfaces)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tier {
    Reference,
    Engine,
    EngineNative,
}

pub fn run(tier: Tier, lowered: &Lowered, plugins: &Linked) -> Result<String, String> {
    run_in(tier, lowered, plugins, &SandboxConfig::unrestricted())
}

pub fn run_in(
    tier: Tier,
    lowered: &Lowered,
    plugins: &Linked,
    sandbox: &SandboxConfig,
) -> Result<String, String> {
    let mut heap = Heap::new();
    let (program, entry, root) = (&lowered.program, &lowered.entry, lowered.root.as_ref());
    let mode = HostMode::Deterministic;
    let report = match tier {
        Tier::Reference => Ok(reference::execute_main_with_plugins(
            &mut heap,
            program,
            entry,
            root,
            mode,
            sandbox,
            plugins,
            Vec::new(),
            None,
        )),
        Tier::Engine => engine::execute_main_with_plugins(
            &mut heap,
            program,
            entry,
            root,
            mode,
            sandbox,
            plugins,
            Vec::new(),
            None,
        ),
        Tier::EngineNative => native::execute_main_with_plugins(
            &mut heap,
            program,
            entry,
            root,
            mode,
            sandbox,
            plugins,
            Vec::new(),
            None,
        ),
    }
    .map_err(|e| e.to_string())?;
    finish(&mut heap, report)
}

fn finish(heap: &mut Heap, report: ExecutionReport) -> Result<String, String> {
    match report.outcome {
        ProgramOutcome::Returned(value) => {
            heap.drop_value(value).expect("drop the result");
            heap.finish().expect("no live slots");
            Ok(report.stdout)
        }
        ProgramOutcome::Fault(error) => {
            heap.finish().expect("a fault leaves no live slots");
            Err(error.to_string())
        }
        other => {
            let shown = format!("{other:?}");
            other.release(heap).expect("release the outcome");
            Err(shown)
        }
    }
}

/// A plugin in Rust with the fixture's functions; `pass` gets the input
/// and the number of the run.
pub struct Native {
    pub host_greet_signature: &'static str,
    pub pass: fn(&[u8], u32) -> Vec<u8>,
    /// Whether `host_greet` fails, as a trap or the plugin's error does.
    pub host_fails: bool,
    runs: AtomicU32,
    counted: AtomicI32,
}

impl Native {
    pub fn new(pass: fn(&[u8], u32) -> Vec<u8>) -> Self {
        Self {
            host_greet_signature: fixture::HOST_GREET_SIGNATURE,
            pass,
            host_fails: false,
            runs: AtomicU32::new(0),
            counted: AtomicI32::new(0),
        }
    }
}

pub fn fixture_pass(bytecode: &[u8], _run: u32) -> Vec<u8> {
    fixture::mark_prepared(bytecode).expect("bytecode is CBOR")
}

fn function(name: &str, signature: &str) -> Function {
    Function {
        name: name.to_owned(),
        signature: signature.to_owned(),
    }
}

impl PluginHost for Native {
    fn describe(&self) -> Result<Descriptor, String> {
        Ok(Descriptor {
            id: fixture::ID.to_owned(),
            version: "0.1.0".to_owned(),
            intrinsics: vec![function(fixture::HOT_MIX, fixture::HOT_MIX_SIGNATURE)],
            host_functions: vec![
                function(fixture::HOST_GREET, self.host_greet_signature),
                function(fixture::HOST_COUNT, fixture::HOST_COUNT_SIGNATURE),
            ],
            passes: vec![fixture::MARK_PREPARED.to_owned()],
        })
    }

    fn invoke_intrinsic(&self, _: &str, args: &[PluginValue]) -> Result<PluginValue, String> {
        match args {
            [PluginValue::Int(a), PluginValue::Int(b)] => {
                Ok(PluginValue::Int(fixture::hot_mix(*a, *b)))
            }
            _ => Err("hot_mix takes two Ints".to_owned()),
        }
    }

    fn invoke_host_function(
        &self,
        name: &str,
        args: &[PluginValue],
    ) -> Result<PluginValue, String> {
        match (name, args) {
            _ if self.host_fails => Err("the host is down".to_owned()),
            (fixture::HOST_GREET, [PluginValue::String(name)]) => {
                Ok(PluginValue::String(fixture::host_greet(name)))
            }
            (fixture::HOST_COUNT, [PluginValue::Unit]) => Ok(PluginValue::Int(
                self.counted.fetch_add(1, Ordering::Relaxed) + 1,
            )),
            _ => Err(format!("no host function `{name}` of these arguments")),
        }
    }

    fn run_pass(&self, _: &str, bytecode: &[u8]) -> Result<Vec<u8>, String> {
        let run = self.runs.fetch_add(1, Ordering::Relaxed);
        Ok((self.pass)(bytecode, run))
    }

    fn hot_intrinsic_wasm(&self, _: &str) -> Result<Option<Vec<u8>>, String> {
        Ok(Some(fixture::HOT_MIX_WASM.to_vec()))
    }
}
