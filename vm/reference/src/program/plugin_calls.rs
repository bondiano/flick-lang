// VM plugins on Reference: a plugin call crosses into the component; Reference
// prepares no bytecode, so it runs no preparation pass. Host functions may
// suspend the calling fiber cooperatively on a `HostWakeHub` task.

use flick_core::ir::ForeignMode;

use flick_vm_core::plugins_abi::{PluginCallOutcome, PluginPollOutcome, plugin_of};
use flick_vm_core::plugins_host::PluginHostBridge;
use flick_vm_kernel::PendingPluginWait;
use flick_vm_kernel::plugins::{PluginBridgeGuard, invoke_plugin_call_async};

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
        let now_ns = self.sync_live_clock();
        self.host_services.sync_plugin_clock(self.host_mode, now_ns);
        let intrinsic = spec.mode == ForeignMode::Pure;
        let outcome = invoke_plugin_call_async(
            self.sandbox.capabilities,
            self.plugins.as_deref(),
            self.heap,
            plugin,
            &spec.name,
            intrinsic,
            &self.scratch,
        )?;
        match outcome {
            PluginCallOutcome::Ready(value) => self.primitive_result(binding, value),
            PluginCallOutcome::Suspend(task_id) => {
                self.release_operands()?;
                self.pending_host_tasks.insert(
                    task_id,
                    KPendingHostTask {
                        fiber: self.active_fiber,
                        binding,
                        catch_fn: None,
                        plugin_wait: Some(PendingPluginWait {
                            plugin: plugin.to_owned(),
                            name: spec.name.clone(),
                        }),
                    },
                );
                self.park_current(ParkReason::HostTask { id: task_id })
            }
        }
    }

    fn poll_pending_plugin_task(
        &mut self,
        task_id: u64,
        pending: KPendingHostTask<Local, Value>,
        pw: PendingPluginWait,
        still_parked: bool,
    ) -> Result<bool, Error> {
        let Some(plugins) = self.plugins.clone() else {
            return Err(Error::Plugin(format!("`{}` is not linked", pw.plugin)));
        };
        if !still_parked {
            plugins.cancel_task(&pw.plugin, task_id);
            return Ok(false);
        }
        let now_ns = self.sync_live_clock();
        self.host_services.sync_plugin_clock(self.host_mode, now_ns);
        match plugins.poll_task_value(self.heap, &pw.plugin, &pw.name, task_id)? {
            PluginPollOutcome::Ready(value) => {
                self.wake_fiber_with_value(pending.fiber, pending.binding, value)?;
                Ok(true)
            }
            PluginPollOutcome::Pending(new_task_id) => {
                if let Some(rec) = self.fiber_table.get_mut(&pending.fiber) {
                    rec.parked = Some(ParkReason::HostTask { id: new_task_id });
                }
                self.pending_host_tasks.insert(
                    new_task_id,
                    KPendingHostTask {
                        plugin_wait: Some(pw),
                        ..pending
                    },
                );
                Ok(false)
            }
        }
    }

    fn cancel_plugin_wait(&self, task_id: u64, plugin_wait: Option<&PendingPluginWait>) {
        if let (Some(pw), Some(plugins)) = (plugin_wait, self.plugins.as_ref()) {
            plugins.cancel_task(&pw.plugin, task_id);
        }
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
    execute_main_with_plugins_and_services(
        heap,
        program,
        entry,
        root,
        host_mode,
        HostServices::new(),
        sandbox,
        plugins,
        program_args,
        console_sink,
    )
}

/// Runs `main` of `program` on Reference with caller-configured [`HostServices`]
/// (allowing embedders and tests to pre-wire window/input bridges and wake hubs).
#[expect(clippy::too_many_arguments, reason = "plugin execution entrypoint")]
pub fn execute_main_with_plugins_and_services(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    host_mode: HostMode,
    host_services: HostServices,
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
    machine.host_services = host_services;
    machine
        .host_services
        .sync_plugin_clock(host_mode, machine.virtual_now_ns);
    machine.program_args = program_args;
    machine.console_sink = console_sink;
    machine.plugins = Some(Arc::clone(plugins));
    machine.configure_sandbox(sandbox);
    let session_bridge = Arc::clone(machine.host_services.plugin_bridge());
    session_bridge.set_document_grants(sandbox.capabilities);
    let bridge: Arc<dyn PluginHostBridge> = session_bridge;
    let _bridge_guard = PluginBridgeGuard::bind(plugins, bridge);
    let result = machine
        .link_native_ffi()
        .and_then(|()| machine.global(start, None))
        .and_then(|()| machine.run());
    let outcome = machine.finish(result);
    machine
        .heap
        .record_native_handles(machine.host_services.live_handle_count());
    ExecutionReport {
        outcome,
        stdout: machine.stdout,
        stderr: machine.stderr,
    }
}

/// Discovers leaf test metadata on Reference under `capabilities` with
/// linked VM `plugins` installed on the machine.
#[expect(clippy::too_many_arguments, reason = "plugin test discovery entrypoint")]
pub fn discover_tests_with_plugins(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    fuel_per_test: u64,
    skip_groups: &[&str],
    default_timeout_ms: Option<f64>,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    plugins: &Arc<dyn PluginInvoker>,
) -> Result<Vec<DiscoveredTest>, Error> {
    with_initialized_suite(
        heap,
        program,
        entry,
        root,
        fuel_per_test,
        host_mode,
        capabilities,
        Some(plugins),
        #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
        None,
        |machine, tests_val| {
            test_helpers::discover_test_list(
                machine.heap,
                &entry.module,
                tests_val,
                skip_groups,
                default_timeout_ms,
            )
            .map(|nodes| nodes.into_iter().map(|n| n.meta).collect())
        },
    )
}

/// Executes a `List Test.Test` suite on Reference under `capabilities` with
/// linked VM `plugins` installed on the machine.
#[expect(clippy::too_many_arguments, reason = "plugin test execution entrypoint")]
pub fn execute_tests_with_plugins(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    plugins: &Arc<dyn PluginInvoker>,
) -> Result<TestRunOutcome, Error> {
    execute_tests_program_inner(
        heap,
        program,
        entry,
        root,
        seed,
        fuel_per_test,
        options,
        host_mode,
        capabilities,
        Some(plugins),
        #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
        None,
    )
}
