//! The arms of handlers that native code runs itself.

#![cfg(feature = "wasm-region-emit")]

use std::mem;

use flick_core::types::OpClass;
use flick_vm_core::flat::FlatVal;

use super::machine::Machine;

/// The operations that native code performed so far and the arm that answers each
/// now, if native code can run it.
#[derive(Default)]
pub(super) struct NativeArms {
    pub(super) known: Vec<(usize, Option<FlatVal>)>,
    /// The handlers these are the arms of; `None` when some have to be found first.
    epoch: Option<u64>,
}

impl NativeArms {
    /// Remembers what native code had no arm for.
    pub(super) fn ask(&mut self, operations: Vec<usize>) {
        for op in operations {
            if (self.known.iter()).all(|&(known, _)| known != op) {
                self.known.push((op, None));
                self.epoch = None;
            }
        }
    }
}

impl Machine<'_, '_> {
    /// Finds the arms again when a handler came or went since the last time.
    pub(super) fn find_native_arms(&mut self) {
        let epoch = Some(self.handler_epoch);
        let Some(native) = &mut self.native else {
            return;
        };
        if native.arms.epoch == epoch {
            return;
        }
        let mut arms = mem::take(&mut native.arms);
        for (op, arm) in &mut arms.known {
            *arm = self.native_arm(*op);
        }
        arms.epoch = epoch;
        if let Some(native) = &mut self.native {
            native.arms = arms;
        }
    }

    fn native_arm(&mut self, op: usize) -> Option<FlatVal> {
        // whoever performs the operation pays for the search
        let fuel = self.fuel;
        let hit = self.lookup_arm(op);
        self.fuel = fuel;
        let hit = hit.ok()??;
        let found = &self.activations.get(&hit.activation_id)?.operations[hit.op_index];
        let (class, arm) = (found.class, found.function);
        let code = self.checked_closure(arm).ok()?;
        let regions = self.native.as_ref()?.regions.compiled()?.regions();
        (class == OpClass::Tail && regions.runs_arm(op, code)).then_some(arm)
    }
}
