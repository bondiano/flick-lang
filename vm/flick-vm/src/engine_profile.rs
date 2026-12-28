//! Opt-in VM profile recording entrypoints re-exported from [`crate::engine`].

use flick_core::ir::memory::{Name, Program};
use flick_core::ir::vm_profile::VmProfile;
use flick_vm_core::{ExecutionReport, Heap};
use flick_vm_engine::PrepareError;
use flick_vm_engine::profile_record::{self, NativeAccel, ProfileRecordConfig};
use flick_vm_stdlib::{ConsoleSink, HostMode};

/// Prepares and runs `entry` with opt-in VM profile recording enabled, returning
/// both the normal [`ExecutionReport`] and a canonical [`VmProfile`].
///
/// # Errors
/// Returns [`PrepareError`] if `program` fails Engine validation or preparation.
#[expect(
    clippy::too_many_arguments,
    reason = "public profile recording entrypoint"
)]
pub fn execute_main_program_recording_profile(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    native_accel: NativeAccel,
    config: &ProfileRecordConfig,
) -> Result<(ExecutionReport, VmProfile), PrepareError> {
    crate::ensure_host_installed();
    profile_record::execute_main_program_recording_profile(
        heap,
        program,
        entry,
        fuel,
        host_mode,
        program_args,
        console_sink,
        native_accel,
        config,
    )
}

/// Prepares and runs `entry` with root service layer `root` and opt-in VM
/// profile recording enabled, returning both [`ExecutionReport`] and [`VmProfile`].
///
/// # Errors
/// Returns [`PrepareError`] if `program` fails Engine validation or preparation.
#[expect(
    clippy::too_many_arguments,
    reason = "public rooted profile recording entrypoint"
)]
pub fn execute_rooted_main_program_recording_profile(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    native_accel: NativeAccel,
    config: &ProfileRecordConfig,
) -> Result<(ExecutionReport, VmProfile), PrepareError> {
    crate::ensure_host_installed();
    profile_record::execute_rooted_main_program_recording_profile(
        heap,
        program,
        entry,
        root,
        fuel,
        host_mode,
        program_args,
        console_sink,
        native_accel,
        config,
    )
}
