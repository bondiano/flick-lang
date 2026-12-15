//! Entry-point initialization and `main` apply/await protocol for Engine [`Machine`].

use flick_vm_core::flat::cold::ColdObject;
use flick_vm_core::flat::{FlatVal, OBJ_CLOSURE, OBJ_COLD, word0_kind, word1_aux_id};
use flick_vm_core::{Data, Error};

use super::machine::{End, GlobalState, Machine, MainStage};

impl Machine<'_, '_> {
    pub(super) fn start_entry(&mut self) -> Result<(), Error> {
        self.link_native_ffi()?;
        let start = if matches!(
            self.main_stage,
            MainStage::Root { .. } | MainStage::RootValue { .. }
        ) {
            self.image.root.expect("rooted image has root global")
        } else {
            self.image.entry
        };
        self.start_global_top(start)
    }

    pub(super) fn start_global_top(&mut self, id: usize) -> Result<(), Error> {
        self.link_native_ffi()?;
        match &self.globals[id] {
            GlobalState::Ready(reg) => {
                let val = *reg;
                self.heap.admit_ordinary(val)?;
                let dup = self.heap.dup(val)?;
                self.attn.set_top(dup);
                Ok(())
            }
            GlobalState::Initializing => {
                Err(Error::GlobalCycle(self.image.global_names[id].clone()))
            }
            GlobalState::Empty => {
                self.globals[id] = GlobalState::Initializing;
                self.push_call(
                    self.image.globals[id],
                    [],
                    End::Global {
                        id,
                        dst: usize::MAX,
                    },
                )
            }
        }
    }

    pub(super) fn advance_main(&mut self) -> Result<(), Error> {
        if let MainStage::Root { main } = self.main_stage {
            self.install_root()?;
            self.main_stage = MainStage::Function;
            return self.start_global_top(main);
        }
        if let MainStage::RootValue { main } = self.main_stage {
            self.install_root()?;
            self.main_stage = MainStage::Done;
            return self.start_global_top(main);
        }
        let stage = self.main_stage;
        self.main_stage = if stage == MainStage::Function {
            MainStage::Task
        } else {
            MainStage::Done
        };
        let callable = match (self.attn.top(), stage) {
            (Some(&v), MainStage::Function)
                if v.as_static_closure().is_some()
                    || (v.is_ptr()
                        && self
                            .heap
                            .check_ptr(v)
                            .is_ok_and(|p| word0_kind(self.heap.word0(p)) == OBJ_CLOSURE)) =>
            {
                true
            }
            (Some(&v), MainStage::Task) if v.is_ptr() => self.heap.check_ptr(v).is_ok_and(|ptr| {
                let w0 = self.heap.word0(ptr);
                if word0_kind(w0) != OBJ_COLD {
                    return false;
                }
                match self.heap.cold_get(word1_aux_id(self.heap.word1(ptr))) {
                    Some(
                        ColdObject::Task { .. }
                        | ColdObject::MaskedTask { .. }
                        | ColdObject::ExitTask(_),
                    ) => true,
                    Some(ColdObject::Leaf(b)) => matches!(
                        **b,
                        Data::CachedRunTask { .. } | Data::CachedInvalidateTask { .. }
                    ),
                    _ => false,
                }
            }),
            _ => false,
        };
        if callable {
            if self.fuel == 0 {
                return Err(Error::OutOfFuel);
            }
            self.fuel -= 1;
            let callee = self.attn.take_top().expect("main callable");
            if stage == MainStage::Function {
                self.apply_reg(callee, FlatVal::UNIT, End::Top, false)?;
            } else {
                self.await_task_reg(callee, End::Top)?;
            }
        }
        Ok(())
    }
}
