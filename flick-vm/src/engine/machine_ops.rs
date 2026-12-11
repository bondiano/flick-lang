//! Instruction dispatch and value/primitive operations for the Engine.
//!
//! All binary ops, unary ops, and standard-library intrinsics delegate directly
//! to [`crate::stdlib`] over [`crate::reference::Heap`].

use flick_core::ir::Lit;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
use flick_core::ir::memory::HostServiceIntrinsic;
use flick_core::ir::memory::{DebugIntrinsic, Intrinsic};

use crate::reference::{Data, Error, HostMode, Value};
use crate::stdlib::{self, FuelCounter, HostContext};

use super::machine::{Machine, RegVal};
use super::opcode::{Instr, ValueSource};

impl Machine<'_, '_> {
    #[allow(clippy::too_many_lines)]
    pub(super) fn step_instr(&mut self, instr: &Instr) -> Result<(), Error> {
        if self.step_data_instr(instr)? {
            return Ok(());
        }
        match instr {
            Instr::Literal { dst, value } => {
                self.store_raw(*dst, RegVal::Value(value.to_value()));
            }
            Instr::String { dst, value } => {
                let val = self.heap.literal(&Lit::String(value.clone()))?;
                self.store_raw(*dst, RegVal::Value(val));
            }
            Instr::BigInt { dst, value } => {
                let val = self.heap.literal(&Lit::BigInt(value.clone()))?;
                self.store_raw(*dst, RegVal::Value(val));
            }
            Instr::Label { dst, value } => {
                let val = self.heap.allocate(Data::Label(value.clone()));
                self.store_raw(*dst, RegVal::Value(val));
            }
            Instr::ServiceTag { dst, key } => {
                let val = self.heap.service_tag(key)?;
                self.store_raw(*dst, RegVal::Value(val));
            }
            Instr::ReadOwnerEvidence { dst } => {
                let value = self
                    .current_evidence
                    .map_or(Value::Unit, super::machine_state::OwnerEvidence::value);
                self.store_raw(*dst, RegVal::Value(value));
            }
            Instr::Dup { src, dst } => {
                let reg = self.peek_reg(*src)?;
                let dup = match reg {
                    RegVal::StaticClosure(code) => RegVal::StaticClosure(*code),
                    RegVal::Value(val) => {
                        self.heap.admit_not_reuse_token(val)?;
                        let rep = val.representation();
                        RegVal::Value(self.heap.dup(&rep)?)
                    }
                };
                self.store_raw(*dst, dup);
            }
            Instr::Drop { src } => {
                let reg = self.take_reg(*src)?;
                self.drop_reg(reg)?;
            }
            Instr::Binary {
                dst,
                op,
                left,
                right,
            } => {
                let val =
                    self.eval_compute(*op, ValueSource::Slot(*left), ValueSource::Slot(*right))?;
                self.store_reg(*dst, RegVal::Value(val))?;
            }
            Instr::Compute {
                dst,
                op,
                left,
                right,
            } => {
                let val = self.eval_compute(*op, *left, *right)?;
                self.store_reg(*dst, RegVal::Value(val))?;
            }
            Instr::Not { dst, src } => {
                self.stage_slots(&[*src])?;
                let res = stdlib::eval_not(&self.scratch[0])?;
                self.finish_primitive(*dst, res)?;
            }
            Instr::Neg { dst, num, src } => {
                self.stage_slots(&[*src])?;
                let res = stdlib::eval_neg(
                    self.heap,
                    *num,
                    &self.scratch[0],
                    &mut FuelCounter(&mut self.fuel),
                )?;
                self.finish_primitive(*dst, res)?;
            }
            Instr::Primitive {
                dst,
                kind: Intrinsic::Debug(DebugIntrinsic::Echo),
                args,
            } => {
                // `echo` writes to the program's stderr, so it gets the console
                // hooks a metered primitive does not.
                self.stage_slots(args)?;
                let mut hooks = HostContext::new(&mut self.fuel, self.host_mode, &mut self.stdout)
                    .with_stderr(&mut self.stderr);
                if let Some(sink) = self.console_sink.as_deref_mut() {
                    hooks = hooks.with_console_sink(sink);
                }
                if let Some(cb) = self.host_callbacks.as_deref_mut() {
                    hooks = hooks.with_host_callbacks(cb);
                }
                let res = stdlib::eval_echo(self.heap, &self.scratch, &mut hooks)?;
                self.finish_primitive(*dst, res)?;
            }
            Instr::Primitive { dst, kind, args } => {
                self.stage_slots(args)?;
                let res = stdlib::eval_primitive(
                    self.heap,
                    *kind,
                    &self.scratch,
                    &mut FuelCounter(&mut self.fuel),
                )?;
                self.finish_primitive(*dst, res)?;
            }
            Instr::StringPredicate {
                dst,
                kind,
                needle,
                subject,
            } => {
                self.stage_slots(&[*needle, *subject])?;
                let res = stdlib::eval_string_predicate(
                    self.heap,
                    *kind,
                    &self.scratch[0],
                    &self.scratch[1],
                )?;
                self.finish_primitive(*dst, res)?;
            }
            Instr::HostIntrinsic { dst, kind, src } => {
                self.stage_slots(&[*src])?;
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
                if self.host_mode == HostMode::Deterministic || self.test_clock_mode {
                    hooks = hooks.with_virtual_now_ns(self.virtual_now_ns);
                }
                if let Some(rng_id) = self.seeded_random
                    && let Some(rng) = self.isaac_rngs.get_mut(&rng_id)
                {
                    hooks = hooks.with_seeded_rng(rng);
                }
                let res = stdlib::eval_intrinsic(self.heap, *kind, &self.scratch[0], &mut hooks)?;
                self.finish_primitive(*dst, res)?;
            }
            Instr::HostService { dst, op, args } => {
                self.stage_slots(args)?;
                #[cfg(all(feature = "http", not(target_arch = "wasm32")))]
                if *op == HostServiceIntrinsic::HttpBind {
                    self.offer_http_callbacks();
                }
                let mut hooks = HostContext::new(&mut self.fuel, self.host_mode, &mut self.stdout)
                    .with_stderr(&mut self.stderr)
                    .with_program_args(&self.program_args)
                    .with_host_services(&mut self.host_services)
                    .with_capabilities(self.sandbox.capabilities);
                hooks = hooks.with_wall_deadline(self.sandbox.wall_deadline.as_ref());
                if let Some(sink) = self.console_sink.as_deref_mut() {
                    hooks = hooks.with_console_sink(sink);
                }
                if let Some(cb) = self.host_callbacks.as_deref_mut() {
                    hooks = hooks.with_host_callbacks(cb);
                }
                if self.host_mode == HostMode::Deterministic || self.test_clock_mode {
                    hooks = hooks.with_virtual_now_ns(self.virtual_now_ns);
                }
                if let Some(rng_id) = self.seeded_random
                    && let Some(rng) = self.isaac_rngs.get_mut(&rng_id)
                {
                    hooks = hooks.with_seeded_rng(rng);
                }
                let res = stdlib::eval_host_service(self.heap, *op, &self.scratch, &mut hooks)?;
                self.finish_primitive(*dst, res)?;
            }
            Instr::Cli { dst, op, args } => self.exec_cli(*dst, *op, args)?,
            #[cfg(not(target_arch = "wasm32"))]
            Instr::NativeFfi { dst, call, args } => self.exec_native_ffi(*dst, *call, args)?,
            #[cfg(feature = "vm-plugins")]
            Instr::Plugin {
                dst,
                plugin,
                name,
                intrinsic,
                args,
            } => self.exec_plugin(*dst, plugin, name, *intrinsic, args)?,
            other => self.step_control(other)?,
        }
        Ok(())
    }
}
