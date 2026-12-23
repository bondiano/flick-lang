//! Standalone `main` execution helper for warm/persistent Engine images.

use std::mem;

use flick_vm_core::sandbox::SandboxConfig;
use flick_vm_core::{ExecutionReport, Heap, ProgramOutcome, Value};
use flick_vm_stdlib::session_types::SessionPersistentState;
use flick_vm_stdlib::{ConsoleSink, HostMode};

use super::flat_cold_boundary::{
    export_outcome_preserving_error, import_persistent_consuming, new_flat_heap_like,
};
use super::machine::{GlobalOrigin, Machine};
use super::machine_native::NativeRuntime;
use super::opcode::Prepared;
use crate::native::compiled::CompiledLoopTable;
use crate::native::region::CompiledRegionModule;
use crate::native::{BailoutHook, RegionBailoutHook};

/// Executes a prepared standalone `main` program on the Engine (or native code when
/// `native` is supplied), seeding any pre-initialized globals, cells, and
/// lazies restored from a warm [`crate::image::VmImage`] and releasing every
/// restored root cleanly on shutdown.
#[expect(
    clippy::too_many_arguments,
    reason = "standalone warm-image execution inputs"
)]
pub fn execute_prepared_main_with_persistent(
    heap: &mut Heap,
    image: &Prepared,
    native: Option<(&CompiledLoopTable, &CompiledRegionModule)>,
    execution: usize,
    persistent: &mut SessionPersistentState,
    is_warm: bool,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
) -> ExecutionReport {
    let effective_fuel = sandbox.and_then(|cfg| cfg.limits.fuel).unwrap_or(fuel);
    let mut flat = new_flat_heap_like(heap);
    let (flat_globals, flat_cells, flat_lazies) =
        match import_persistent_consuming(heap, &mut flat, image, persistent) {
            Ok(loaded) => loaded,
            Err(err) => {
                let _ = flat.finish();
                return ExecutionReport {
                    outcome: ProgramOutcome::Fault(err),
                    stdout: String::new(),
                    stderr: String::new(),
                };
            }
        };
    let (k_outcome, stdout, stderr) = {
        let mut machine = Machine::new(
            &mut flat,
            image,
            Vec::new(),
            effective_fuel,
            host_mode,
            program_args,
            true,
        );
        machine.set_execution(execution);
        machine.console_sink = console_sink;
        machine.global_origin = if is_warm {
            GlobalOrigin::Warm
        } else {
            GlobalOrigin::Cold
        };
        machine.native = native.map(|(loops, regions)| {
            NativeRuntime::new(loops, regions, BailoutHook::None, RegionBailoutHook::None)
        });
        if let Some(cfg) = sandbox {
            machine.configure_sandbox(cfg);
        }
        machine.globals = flat_globals;
        machine.cells = flat_cells;
        machine.lazies = flat_lazies;
        machine.native_ffi = persistent.native_ffi.clone();
        #[cfg(feature = "vm-plugins")]
        {
            machine.plugins.clone_from(&persistent.plugins);
        }
        if !persistent.globals.is_empty() {
            let unused: Vec<Value> = mem::take(&mut persistent.globals).into_values().collect();
            let _ = heap.drop_values(unused);
        }
        let start_res = machine.start_entry();
        let result = machine
            .handle_sandbox_step_result(start_res)
            .and_then(|()| machine.run());
        let outcome = machine.finish(result);
        (outcome, machine.stdout, machine.stderr)
    };
    let outcome = export_outcome_preserving_error(&mut flat, heap, k_outcome);
    if let Ok(stats) = flat.finish() {
        heap.merge_external_stats(&stats, flat.peak_live_bytes());
    }
    ExecutionReport {
        outcome,
        stdout,
        stderr,
    }
}
