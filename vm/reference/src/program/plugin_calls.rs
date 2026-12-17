// VM plugins on Reference: a plugin call crosses into the component; Reference
// prepares no bytecode, so it runs no preparation pass.

use flick_core::ir::ForeignMode;

use flick_vm_core::plugins_abi::plugin_of;
use flick_vm_kernel::plugins::invoke_plugin_call;

impl Machine<'_, '_> {
    fn plugin_call(
        &mut self,
        binding: Local,
        spec: &ForeignCallSpec,
        args: &[Local],
    ) -> Result<(), Error> {
        self.check_foreign_call_capability(spec)?;
        let plugin = plugin_of(spec.from.as_deref()).unwrap_or_default();
        self.stage(args.iter().copied())?;
        let intrinsic = spec.mode == ForeignMode::Pure;
        let value = invoke_plugin_call(
            self.sandbox.capabilities,
            self.plugins.as_deref(),
            self.heap,
            plugin,
            &spec.name,
            intrinsic,
            &self.scratch,
        )?;
        self.primitive_result(binding, value)
    }
}

/// Runs `main` of `program` (under the root layer `root`, if any) on Reference
/// under `sandbox`, its plugin calls going to `plugins`; `console_sink`, if
/// any, takes its console output as it is written.
#[expect(clippy::too_many_arguments, reason = "plugin execution entrypoint")]
pub fn execute_main_with_plugins(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
    plugins: &Arc<dyn PluginInvoker>,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
) -> ExecutionReport {
    let fault = |error| ExecutionReport {
        outcome: ProgramOutcome::Fault(error),
        stdout: String::new(),
        stderr: String::new(),
    };
    if let Err(err) =
        check_program_capabilities(program, Some(slice::from_ref(entry)), sandbox.capabilities)
    {
        return fault(sandbox_error_to_vm_error(err));
    }
    let (start, stage) = match root {
        Some(_) if !program.globals.iter().any(|g| &g.name == entry) => {
            return fault(Error::UnknownGlobal(entry.clone()));
        }
        Some(root) => (
            root,
            MainStage::Root {
                main: entry.clone(),
                eager_inits: VecDeque::new(),
            },
        ),
        None => (entry, MainStage::Function),
    };
    let arguments = match prepare_arguments(heap, program, start, vec![]) {
        Ok(arguments) => arguments,
        Err(error) => return fault(error),
    };
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    let mut machine = Machine::new(heap, program, next_execution_id(), arguments, fuel, stage);
    machine.host_mode = host_mode;
    machine.program_args = program_args;
    machine.console_sink = console_sink;
    machine.plugins = Some(Arc::clone(plugins));
    machine.configure_sandbox(sandbox);
    let result = machine
        .link_native_ffi()
        .and_then(|()| machine.global(start, None))
        .and_then(|()| machine.run());
    let outcome = machine.finish(result);
    ExecutionReport {
        outcome,
        stdout: machine.stdout,
        stderr: machine.stderr,
    }
}
