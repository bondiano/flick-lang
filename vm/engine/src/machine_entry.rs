//! Entry-point initialization and `main` apply/await protocol for Engine [`Machine`].

use flick_vm_core::{Data, Error};

use super::machine::{End, GlobalState, Machine, MainStage, RegVal};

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
                let dup = if reg.needs_admit() {
                    let rep = reg.value_rep()?;
                    self.heap.admit_ordinary(&rep)?;
                    RegVal::from_value(self.heap.dup(&rep)?)
                } else {
                    reg.clone_rep()
                };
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
            (Some(RegVal::StaticClosure(_)), MainStage::Function) => true,
            (Some(RegVal::Object(tok)), MainStage::Function) => {
                matches!(self.heap.object(tok.id())?.data, Data::Closure { .. })
            }
            (Some(RegVal::Object(tok)), MainStage::Task) => matches!(
                self.heap.object(tok.id())?.data,
                Data::Task { .. }
                    | Data::MaskedTask { .. }
                    | Data::CachedRunTask { .. }
                    | Data::CachedInvalidateTask { .. }
                    | Data::ExitTask(_)
            ),
            _ => false,
        };
        if callable {
            if self.fuel == 0 {
                return Err(Error::OutOfFuel);
            }
            self.fuel -= 1;
            let callee = self.attn.take_top().expect("main callable");
            if stage == MainStage::Function {
                self.apply_reg(callee, RegVal::Unit, End::Top, false)?;
            } else {
                self.await_task_reg(callee, End::Top)?;
            }
        }
        Ok(())
    }
}
