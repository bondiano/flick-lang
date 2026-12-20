//! Engine adapters for native C FFI calls/callbacks and fast scalar tail-op handler arms.

use flick_core::ir::memory::MemorySpan;
use flick_core::types::OpClass;
use flick_vm_core::Error;
use flick_vm_core::flat::{FlatId, FlatVal};
use flick_vm_kernel::scalar_handlers::FoldedScalarArm;

use super::machine::{GlobalState, GuardMode, Machine};
use super::machine_state::PerformLookup;

#[cfg(not(target_arch = "wasm32"))]
mod lend_struct;
#[cfg(not(target_arch = "wasm32"))]
mod native_ffi;

#[cfg(target_arch = "wasm32")]
impl Machine<'_, '_> {
    #[expect(
        clippy::unnecessary_wraps,
        reason = "matches fallible load-time C FFI link hook on native targets"
    )]
    pub(super) fn link_native_ffi(&mut self) -> Result<(), Error> {
        let _ = &self.native_ffi;
        Ok(())
    }
}

impl Machine<'_, '_> {
    pub(super) fn fold_installed_scalar_arm(
        &self,
        class: OpClass,
        dicts: usize,
        arity: usize,
        func: FlatVal,
    ) -> Option<FoldedScalarArm> {
        if class != OpClass::Tail || dicts != 0 || arity != 1 || self.image.scalar_arms.is_empty() {
            return None;
        }
        if let Some((code_idx, _)) = func.as_static_closure() {
            return self
                .image
                .scalar_arms
                .get(&(code_idx as usize))?
                .fold_captures::<FlatVal>(&[]);
        }
        let id = FlatId::from_ptr_val(func)?;
        let (execution, code, captures) = self.heap.closure_parts_by_id(id).ok()?;
        if execution != self.execution {
            return None;
        }
        let fn_idx = *self.image.code_indices.get(&code)?;
        self.image
            .scalar_arms
            .get(&fn_idx)?
            .fold_captures::<FlatVal>(&captures)
    }

    pub(super) fn exec_perform_scalar(
        &mut self,
        dst: usize,
        op_id: usize,
        arg: usize,
        perform_span: Option<MemorySpan>,
    ) -> Result<(), Error> {
        if self.guard_mode == GuardMode::ForceFail || self.attn.has_debug() {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[arg], perform_span);
        }
        let Some(arg_int) = self.peek_reg(arg).ok().and_then(FlatVal::as_int) else {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[arg], perform_span);
        };

        let PerformLookup::Handler(hit) = self.lookup_perform(op_id)? else {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[arg], perform_span);
        };

        let eval_res = {
            let handler = &self.activations[&hit.activation_id];
            let op = &handler.operations[hit.op_index];
            op.scalar_arm.as_ref().and_then(|arm| {
                let globals_ok = arm.guard_globals.iter().all(|&(g_idx, init_code)| {
                    self.image.globals.get(g_idx) == Some(&init_code)
                        && !matches!(self.globals.get(g_idx), Some(GlobalState::Initializing))
                });
                globals_ok.then(|| arm.eval(arg_int)).flatten()
            })
        };
        let Some((res_int, arm_steps)) = eval_res else {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[arg], perform_span);
        };

        let transfer_frames = self.frames.len() - hit.frame_index;
        let needed_fuel =
            u64::try_from(transfer_frames.saturating_add(arm_steps)).unwrap_or(u64::MAX);
        if self.sandbox.fuel_limited && self.fuel < needed_fuel {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[arg], perform_span);
        }
        self.transfer_fuel(transfer_frames)?;
        self.charge_fuel(arm_steps)?;

        let _ = self.take_reg(arg)?;
        self.store_reg(dst, FlatVal::from_int(res_int))
    }
}
