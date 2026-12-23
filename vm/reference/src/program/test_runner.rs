// Counted test-tree executor for `List Test.Test` suites.
// Discovers case metadata before executing any pure, effectful (each in its
// own lexical `Scope` owner), virtual-clock, or seeded 100-case property test
// through the real counted `Machine` without leaking.

/// Evaluates `entry` (typically `Language.<Suite>.tests`) with optional root
/// layer `root` (`Host.live`), discovers the resulting `Test.$*` tree, applies
/// `Test.only` / `Test.skip` selection, executes selected cases under
/// `fuel_per_test`, and releases all machine roots. Caller verifies
/// `heap.finish()` for zero leaks.
pub fn execute_tests_program(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    skip_groups: &[&str],
) -> Result<Vec<TestCaseResult>, Error> {
    execute_tests_program_with_host(
        heap,
        program,
        entry,
        root,
        seed,
        fuel_per_test,
        skip_groups,
        HostMode::Deterministic,
    )
}

/// Evaluates and runs a `List Test.Test` suite with an explicit [`HostMode`].
#[expect(clippy::too_many_arguments, reason = "explicit host-mode test runner")]
pub fn execute_tests_program_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    skip_groups: &[&str],
    host_mode: HostMode,
) -> Result<Vec<TestCaseResult>, Error> {
    let options = TestRunOptions {
        skip_groups,
        ..TestRunOptions::default()
    };
    match execute_tests_program_with_options(
        heap,
        program,
        entry,
        root,
        seed,
        fuel_per_test,
        options,
        host_mode,
    )? {
        TestRunOutcome::Completed(results) => Ok(results),
        TestRunOutcome::ForbiddenOnly(_) => unreachable!("OnlyMode::Auto never forbids only"),
    }
}

/// Evaluates `entry` and discovers leaf test metadata without running any test bodies.
///
/// Caller verifies `heap.finish()` for zero leaks.
///
/// # Errors
/// Returns [`Error`] on invalid program, unknown entry, suite initialization failure,
/// or unsupported test node tags.
#[expect(clippy::too_many_arguments, reason = "explicit host-mode discovery")]
pub fn discover_tests_program_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    fuel_per_test: u64,
    skip_groups: &[&str],
    default_timeout_ms: Option<f64>,
    host_mode: HostMode,
) -> Result<Vec<DiscoveredTest>, Error> {
    with_initialized_suite(
        heap,
        program,
        entry,
        root,
        fuel_per_test,
        host_mode,
        CapabilitySet::all(),
        #[cfg(feature = "vm-plugins")]
        None,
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

/// Evaluates `entry`, applies [`TestRunOptions`] before running any test bodies,
/// executes selected cases, and releases all machine roots.
///
/// # Errors
/// Returns [`Error`] on invalid program, unknown entry, suite init failure,
/// unsupported test nodes, or fuel exhaustion.
#[expect(clippy::too_many_arguments, reason = "explicit options test runner")]
pub fn execute_tests_program_with_options(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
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
        CapabilitySet::all(),
        #[cfg(feature = "vm-plugins")]
        None,
        #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
        None,
    )
}

/// Evaluates and runs a `List Test.Test` suite with an explicit [`HostMode`]
/// and [`HostBridge`], releasing all Rust heap slots and host handles on return.
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
#[expect(clippy::too_many_arguments, reason = "explicit host-bridged test runner")]
pub fn execute_tests_program_with_bridge(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    skip_groups: &[&str],
    host_mode: HostMode,
    bridge: &mut (dyn ForeignBridge + 'static),
) -> Result<Vec<TestCaseResult>, Error> {
    let options = TestRunOptions {
        skip_groups,
        ..TestRunOptions::default()
    };
    match execute_tests_program_inner(
        heap,
        program,
        entry,
        root,
        seed,
        fuel_per_test,
        options,
        host_mode,
        CapabilitySet::all(),
        #[cfg(feature = "vm-plugins")]
        None,
        Some(bridge),
    )? {
        TestRunOutcome::Completed(results) => Ok(results),
        TestRunOutcome::ForbiddenOnly(_) => unreachable!("OnlyMode::Auto never forbids only"),
    }
}

#[expect(clippy::too_many_arguments, reason = "shared test-suite machine setup")]
fn with_initialized_suite<T>(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    fuel_per_test: u64,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    #[cfg(feature = "vm-plugins")] plugins: Option<&Arc<dyn PluginInvoker>>,
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))] bridge: Option<&mut (dyn ForeignBridge + 'static)>,
    run: impl FnOnce(&mut Machine<'_, '_>, &Value) -> Result<T, Error>,
) -> Result<T, Error> {
    if let Err(err) = memory::validate_program(program) {
        return Err(Error::InvalidProgram(err));
    }
    if !program.globals.iter().any(|g| &g.name == entry) {
        return Err(Error::UnknownGlobal(entry.clone()));
    }
    if capabilities != CapabilitySet::all()
        && let Err(err) =
            check_program_capabilities(program, Some(slice::from_ref(entry)), capabilities)
    {
        return Err(sandbox_error_to_vm_error(err));
    }
    let start_global = root.unwrap_or(entry);
    let main_stage = match root {
        Some(_) => MainStage::Root {
            main: entry.clone(),
            eager_inits: VecDeque::new(),
        },
        None => MainStage::Done,
    };
    let execution = next_execution_id();
    let mut machine = Machine::new(heap, program, execution, vec![], fuel_per_test, main_stage);
    machine.host_mode = host_mode;
    machine.sandbox.capabilities = capabilities;
    #[cfg(feature = "vm-plugins")]
    {
        machine.plugins = plugins.cloned();
    }
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
    {
        machine.bridge = bridge;
    }
    let tests_val = match machine
        .link_native_ffi()
        .and_then(|()| machine.global(start_global, None))
        .and_then(|()| machine.run())
    {
        Ok(LanguageExit::Success(val)) => val,
        Ok(LanguageExit::Failure(cause)) => {
            let msg = machine
                .describe_test_failure(&cause)
                .unwrap_or_else(|e| e.to_string());
            let drop_err = machine.heap.drop_cause(cause);
            let outcome = machine.finish(drop_err.map(|()| LanguageExit::Success(Value::Unit)));
            let _ = outcome.release(heap);
            return Err(Error::Assert(format!("suite init failed: {msg}")));
        }
        Err(err) => {
            let outcome = machine.finish(Err(err));
            match outcome {
                ProgramOutcome::Fault(fault) => return Err(fault),
                other => {
                    let _ = other.release(heap);
                    return Err(Error::UnsupportedOperation("test suite initialization fault"));
                }
            }
        }
    };
    let body_res = run(&mut machine, &tests_val);
    let drop_res = machine.heap.drop_value(tests_val);
    let (result_val, final_res) = match body_res {
        Ok(val) => (Some(val), drop_res.map(|()| LanguageExit::Success(Value::Unit))),
        Err(err) => {
            let _ = drop_res;
            (None, Err(err))
        }
    };
    let outcome = machine.finish(final_res);
    match outcome {
        ProgramOutcome::Fault(err) => Err(err),
        other => {
            other.release(heap)?;
            Ok(result_val.expect("suite result present when no fault occurred"))
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "shared test-suite executor")]
fn execute_tests_program_inner(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    #[cfg(feature = "vm-plugins")] plugins: Option<&Arc<dyn PluginInvoker>>,
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))] bridge: Option<&mut (dyn ForeignBridge + 'static)>,
) -> Result<TestRunOutcome, Error> {
    with_initialized_suite(
        heap,
        program,
        entry,
        root,
        fuel_per_test,
        host_mode,
        capabilities,
        #[cfg(feature = "vm-plugins")]
        plugins,
        #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
        bridge,
        |machine, tests_val| {
            let nodes = test_helpers::discover_test_list(
                machine.heap,
                &entry.module,
                tests_val,
                options.skip_groups,
                options.default_timeout_ms,
            )?;
            match test_helpers::plan_test_selection(nodes, options) {
                test_helpers::SelectionPlan::ForbiddenOnly(marked) => {
                    Ok(TestRunOutcome::ForbiddenOnly(marked))
                }
                test_helpers::SelectionPlan::Run(planned) => {
                    let mut results = Vec::with_capacity(planned.len());
                    for item in planned {
                        match item {
                            test_helpers::PlannedCase::Skip(name) => {
                                results.push(test_helpers::skipped_case(name));
                            }
                            test_helpers::PlannedCase::Run(node) => {
                                results.push(machine.run_discovered_node(node, seed, fuel_per_test)?);
                            }
                        }
                    }
                    Ok(TestRunOutcome::Completed(results))
                }
            }
        },
    )
}

impl Machine<'_, '_> {
    fn run_discovered_node(
        &mut self,
        discovered: test_helpers::DiscoveredNode,
        seed: i32,
        fuel_per_test: u64,
    ) -> Result<TestCaseResult, Error> {
        let name = discovered.meta.name;
        let place = discovered.meta.place;
        let timeout_ms = discovered.meta.timeout_ms;
        let node = &discovered.node;
        let mut res = match discovered.kind {
            test_helpers::LeafKind::Pure => {
                let body = self.heap.project(node, 1)?;
                self.exec_pure_test(name, body, fuel_per_test, timeout_ms)
            }
            test_helpers::LeafKind::Effect => {
                let task = self.heap.project(node, 1)?;
                self.exec_effect_test(name, task, fuel_per_test, false, timeout_ms)
            }
            test_helpers::LeafKind::Clock => {
                let task = self.heap.project(node, 1)?;
                self.exec_effect_test(name, task, fuel_per_test, true, timeout_ms)
            }
            test_helpers::LeafKind::Property => {
                let gen_fn = self.heap.project(node, 1)?;
                let check_fn = self.heap.project(node, 2)?;
                self.exec_property_test(name, gen_fn, check_fn, seed, fuel_per_test, timeout_ms)
            }
        }?;
        if !res.passed && !res.skipped {
            res.place = place;
        }
        Ok(res)
    }

    fn host_monotonic_ns(&mut self) -> Option<u128> {
        self.host_callbacks
            .as_mut()
            .and_then(|cb| cb.monotonic_time_nanos())
    }

    fn run_with_timeout(
        &mut self,
        deadline: Option<test_helpers::TestDeadline>,
    ) -> Result<test_helpers::RunWithTimeout, Error> {
        let Some(deadline) = deadline else {
            return self.run().map(test_helpers::RunWithTimeout::Finished);
        };
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let prev_wall_deadline =
            mem::replace(&mut self.test_wall_deadline, deadline.wall_deadline());
        let slice = test_helpers::TEST_TIMEOUT_SLICE_STEPS as u64;
        let mut timed_out = false;
        let mut unwind_steps = 0_u64;
        let result = loop {
            let host_now_ns = self
                .host_callbacks
                .as_mut()
                .and_then(|cb| cb.monotonic_time_nanos());
            if !timed_out && deadline.is_expired_with_host(self.virtual_now_ns, host_now_ns) {
                timed_out = true;
                if let Err(err) = self.interrupt_active_fiber() {
                    break Err(err);
                }
            }
            let slice_res = self.run_slice(slice);
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            if self.test_wall_deadline.is_none() && deadline.wall_deadline().is_some() {
                timed_out = true;
            }
            match slice_res {
                Ok(SliceExit::Completed(exit)) => {
                    let host_now_ns = self
                        .host_callbacks
                        .as_mut()
                        .and_then(|cb| cb.monotonic_time_nanos());
                    match exit {
                        LanguageExit::Success(val)
                            if timed_out
                                || deadline
                                    .is_expired_with_host(self.virtual_now_ns, host_now_ns) =>
                        {
                            if let Err(err) = self.heap.drop_value(val) {
                                break Err(err);
                            }
                            break Ok(test_helpers::RunWithTimeout::TimedOut(deadline.timeout_ms()));
                        }
                        LanguageExit::Failure(cause) if timed_out => {
                            if let Err(err) = self.heap.drop_cause(cause) {
                                break Err(err);
                            }
                            break Ok(test_helpers::RunWithTimeout::TimedOut(deadline.timeout_ms()));
                        }
                        other => break Ok(test_helpers::RunWithTimeout::Finished(other)),
                    }
                }
                Ok(SliceExit::Yielded | SliceExit::Idle) => {
                    if timed_out {
                        unwind_steps = unwind_steps.saturating_add(slice);
                        if unwind_steps >= test_helpers::TEST_TIMEOUT_UNWIND_GRACE_STEPS {
                            self.mask_depth = 0;
                            self.interrupt_requested = Some(0);
                        }
                        if let Err(err) = self.interrupt_active_fiber() {
                            break Err(err);
                        }
                    }
                }
                Err(err) => break Err(err),
            }
        };
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        {
            self.test_wall_deadline = prev_wall_deadline;
        }
        result
    }

    fn exec_pure_test(
        &mut self,
        name: String,
        body: Value,
        fuel: u64,
        timeout_ms: Option<f64>,
    ) -> Result<TestCaseResult, Error> {
        self.reset_test_state(fuel);
        let host_start = self
            .host_callbacks
            .as_mut()
            .and_then(|cb| cb.monotonic_time_nanos());
        let deadline = test_helpers::TestDeadline::start_with_host(timeout_ms, None, host_start);
        self.scratch.extend([body, Value::Unit]);
        self.apply_fresh(Destination::Top)?;
        match self.run_with_timeout(deadline)? {
            test_helpers::RunWithTimeout::Finished(exit) => {
                self.collect_assertion_outcome(name, exit)
            }
            test_helpers::RunWithTimeout::TimedOut(ms) => Ok(test_helpers::timeout_case(name, ms)),
        }
    }

    fn exec_effect_test(
        &mut self,
        name: String,
        task: Value,
        fuel: u64,
        clock_mode: bool,
        timeout_ms: Option<f64>,
    ) -> Result<TestCaseResult, Error> {
        self.reset_test_state(fuel);
        self.test_clock_mode = clock_mode;
        self.virtual_now_ns = if clock_mode {
            0
        } else {
            DEFAULT_VIRTUAL_NOW_NS
        };
        let virtual_start = (!clock_mode).then_some(self.virtual_now_ns);
        let host_start = self
            .host_callbacks
            .as_mut()
            .and_then(|cb| cb.monotonic_time_nanos());
        let deadline =
            test_helpers::TestDeadline::start_with_host(timeout_ms, virtual_start, host_start);
        let previous = self.current_owner;
        let owner = self.owners.len();
        self.owners.push(OwnerState::default());
        self.current_owner = owner;
        let saved_evidence = self.current_evidence;
        self.current_evidence = Some(OwnerEvidence::from_owner(&self.owner_handle(owner)));
        self.scratch.extend([task, Value::Unit]);
        self.await_task_fresh(Destination::CloseScope {
            owner,
            previous,
            binding: None,
        })?;
        let run_res = self.run_with_timeout(deadline);
        self.current_evidence = saved_evidence;
        self.test_clock_mode = false;
        match run_res? {
            test_helpers::RunWithTimeout::TimedOut(ms) => Ok(test_helpers::timeout_case(name, ms)),
            test_helpers::RunWithTimeout::Finished(LanguageExit::Success(val)) => {
                self.heap.drop_value(val)?;
                Ok(TestCaseResult {
                    name,
                    place: None,
                    passed: true,
                    skipped: false,
                    message: None,
                })
            }
            test_helpers::RunWithTimeout::Finished(LanguageExit::Failure(cause)) => {
                let msg = self.describe_test_failure(&cause)?;
                self.heap.drop_cause(cause)?;
                Ok(TestCaseResult {
                    name,
                    place: None,
                    passed: false,
                    skipped: false,
                    message: Some(msg),
                })
            }
        }
    }

    fn reset_test_state(&mut self, fuel: u64) {
        self.fuel = fuel;
        self.main_stage = MainStage::Done;
        self.failure_elected = false;
        self.active_fiber = 1;
        self.quantum = FIBER_QUANTUM;
        self.test_clock_mode = false;
        self.virtual_now_ns = DEFAULT_VIRTUAL_NOW_NS;
        self.test_clock_waiter = None;
        self.timers.clear();
        self.mask_depth = 0;
        self.interrupt_requested = None;
        self.pending_resume_close = None;
    }

    fn collect_assertion_outcome(
        &mut self,
        name: String,
        exit: LanguageExit,
    ) -> Result<TestCaseResult, Error> {
        test_helpers::collect_assertion_outcome(self.heap, name, exit)
    }

    fn describe_test_failure(&self, cause: &CauseToken) -> Result<String, Error> {
        test_helpers::describe_test_failure(self.heap, cause)
    }
}

include!("test_runner_property.rs");
