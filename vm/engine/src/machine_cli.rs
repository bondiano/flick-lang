//! Thin Engine dispatch adapter for [`CliIntrinsic`], delegating all CLI
//! parsing, help, completions, and runner transitions to [`flick_vm_stdlib::cli`].

use flick_core::ir::memory::CliIntrinsic;

use flick_vm_core::flat::{FlatVal, MarshalInState, MarshalOutState, export_value, import_value};
use flick_vm_core::{Error, Heap, Value};
use flick_vm_stdlib::cli::{self, CliRunState, CliStep};
use flick_vm_stdlib::{FuelCounter, HostContext};

use super::flat_cold_boundary::flat_eval_cold_to_val;
use super::machine::{End, Machine};

impl Machine<'_, '_> {
    pub(super) fn exec_cli(
        &mut self,
        dst: usize,
        op: CliIntrinsic,
        args: &[usize],
    ) -> Result<(), Error> {
        self.stage_slots(args)?;
        if op == CliIntrinsic::RunVersion {
            let owns_cold = self.host_cold_heap.is_none();
            if owns_cold {
                self.host_cold_heap = Some(Box::new(Heap::new()));
            }
            let cold_args = {
                let cold = self.host_cold_heap.as_deref_mut().expect("cli cold heap");
                let mut out_st = MarshalOutState::default();
                let mut vec = Vec::with_capacity(self.scratch.len());
                for &a in &self.scratch {
                    vec.push(export_value(self.heap, cold, a, &mut out_st)?);
                }
                vec
            };
            let step = {
                let cold = self.host_cold_heap.as_deref_mut().expect("cli cold heap");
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
                let res = cli::eval_run_version(cold, &cold_args, &mut hooks);
                let _ = cold.drop_values(cold_args);
                res
            };
            let step = match step {
                Ok(s) => s,
                Err(err) => {
                    if owns_cold && let Some(cold) = self.host_cold_heap.take() {
                        let _ = cold.finish();
                    }
                    return Err(err);
                }
            };
            self.release_operands()?;
            return self.drive_cli_step(step, dst, owns_cold);
        }
        let fuel = &mut self.fuel;
        let value = flat_eval_cold_to_val(self.heap, &self.scratch, |cold, cold_args| {
            cli::eval_builder(cold, op, cold_args, &mut FuelCounter(fuel))
        })?;
        self.finish_primitive(dst, value)
    }

    pub(super) fn complete_cli_step(
        &mut self,
        state: CliRunState,
        dst: usize,
    ) -> Result<(), Error> {
        let returned_flat = self.pending.take().expect("cli callback return");
        if self.host_cold_heap.is_none() {
            self.host_cold_heap = Some(Box::new(Heap::new()));
        }
        let returned = {
            let cold = self.host_cold_heap.as_deref_mut().expect("cli cold heap");
            let mut out_st = MarshalOutState::default();
            match export_value(self.heap, cold, returned_flat, &mut out_st) {
                Ok(v) => {
                    self.heap.drop_val(returned_flat)?;
                    v
                }
                Err(err) => {
                    let _ = self.heap.drop_val(returned_flat);
                    return Err(err);
                }
            }
        };
        let step = {
            let cold = self.host_cold_heap.as_deref_mut().expect("cli cold heap");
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
            cli::resume_run(state, cold, returned, &mut hooks)?
        };
        self.drive_cli_step(step, dst, true)
    }

    fn import_cli_val(&mut self, val: Value) -> Result<FlatVal, Error> {
        let cold = self.host_cold_heap.as_deref_mut().expect("cli cold heap");
        let mut in_st = MarshalInState::default();
        let res = import_value(cold, self.heap, &val, &mut in_st);
        let _ = cold.drop_value(val);
        res
    }

    pub(super) fn drain_cli_state_roots(&mut self, state: CliRunState) {
        let mut roots = Vec::new();
        state.drain_roots(&mut roots);
        if let Some(cold) = self.host_cold_heap.as_deref_mut() {
            let _ = cold.drop_values(roots);
        }
    }

    fn drive_cli_step(
        &mut self,
        step: CliStep,
        dst: usize,
        release_cold_if_done: bool,
    ) -> Result<(), Error> {
        match step {
            CliStep::Return(value) => {
                let flat_val = self.import_cli_val(value)?;
                if release_cold_if_done && let Some(cold) = self.host_cold_heap.take() {
                    cold.finish()?;
                }
                self.store_value(dst, flat_val)
            }
            CliStep::Raise(payload) => {
                let flat_payload = self.import_cli_val(payload)?;
                if release_cold_if_done && let Some(cold) = self.host_cold_heap.take() {
                    cold.finish()?;
                }
                self.scratch.push(flat_payload);
                self.raise_ordinary()
            }
            CliStep::Call { callee, arg, state } => {
                let fc = match self.import_cli_val(callee) {
                    Ok(v) => v,
                    Err(err) => {
                        self.drain_cli_state_roots(*state);
                        return Err(err);
                    }
                };
                let fa = match self.import_cli_val(arg) {
                    Ok(v) => v,
                    Err(err) => {
                        let _ = self.heap.drop_val(fc);
                        self.drain_cli_state_roots(*state);
                        return Err(err);
                    }
                };
                self.apply_reg(fc, fa, End::CliStep { state, dst }, false)
            }
            CliStep::InvokeHandler { handler, options } => {
                let fh = self.import_cli_val(handler)?;
                let fo = self.import_cli_val(options)?;
                if release_cold_if_done && let Some(cold) = self.host_cold_heap.take() {
                    cold.finish()?;
                }
                self.apply_reg(fh, fo, End::Store(dst), false)
            }
        }
    }
}
