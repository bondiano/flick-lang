//! Thin Engine dispatch adapter for [`CliIntrinsic`], delegating all CLI
//! parsing, help, completions, and runner transitions to [`flick_vm_stdlib::cli`].

use flick_core::ir::memory::CliIntrinsic;

use flick_vm_core::Error;
use flick_vm_stdlib::cli::{self, CliRunState, CliStep};
use flick_vm_stdlib::{FuelCounter, HostContext};

use super::machine::{End, Machine, RegVal};

impl Machine<'_, '_> {
    pub(super) fn exec_cli(
        &mut self,
        dst: usize,
        op: CliIntrinsic,
        args: &[usize],
    ) -> Result<(), Error> {
        self.stage_slots(args)?;
        if op == CliIntrinsic::RunVersion {
            let mut hooks = HostContext::new(&mut self.fuel, self.host_mode, &mut self.stdout)
                .with_stderr(&mut self.stderr)
                .with_program_args(&self.program_args)
                .with_host_services(&mut self.host_services)
                .with_capabilities(self.sandbox.capabilities);
            if let Some(sink) = self.console_sink.as_deref_mut() {
                hooks = hooks.with_console_sink(sink);
            }
            if let Some(cb) = self.host_callbacks.as_deref_mut() {
                hooks = hooks.with_host_callbacks(cb);
            }
            let step = cli::eval_run_version(self.heap, &self.scratch, &mut hooks)?;
            self.release_operands()?;
            return self.drive_cli_step(step, dst);
        }
        let value = cli::eval_builder(
            self.heap,
            op,
            &self.scratch,
            &mut FuelCounter(&mut self.fuel),
        )?;
        self.finish_primitive(dst, value)
    }

    pub(super) fn complete_cli_step(
        &mut self,
        state: CliRunState,
        dst: usize,
    ) -> Result<(), Error> {
        let reg = self.pending.take().expect("cli callback return");
        let returned = self.materialize_reg(reg);
        let mut hooks = HostContext::new(&mut self.fuel, self.host_mode, &mut self.stdout)
            .with_stderr(&mut self.stderr)
            .with_program_args(&self.program_args)
            .with_host_services(&mut self.host_services)
            .with_capabilities(self.sandbox.capabilities);
        if let Some(sink) = self.console_sink.as_deref_mut() {
            hooks = hooks.with_console_sink(sink);
        }
        if let Some(cb) = self.host_callbacks.as_deref_mut() {
            hooks = hooks.with_host_callbacks(cb);
        }
        let step = cli::resume_run(state, self.heap, returned, &mut hooks)?;
        self.drive_cli_step(step, dst)
    }

    fn drive_cli_step(&mut self, step: CliStep, dst: usize) -> Result<(), Error> {
        match step {
            CliStep::Return(value) => self.store_value(dst, value),
            CliStep::Raise(payload) => {
                self.scratch.push(payload);
                self.raise_ordinary()
            }
            CliStep::Call { callee, arg, state } => self.apply_reg(
                RegVal::from_value(callee),
                RegVal::from_value(arg),
                End::CliStep { state, dst },
                false,
            ),
            CliStep::InvokeHandler { handler, options } => self.apply_reg(
                RegVal::from_value(handler),
                RegVal::from_value(options),
                End::Store(dst),
                false,
            ),
        }
    }
}
