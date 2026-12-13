// Manual scope ownership (`OwnerNew`, `OwnerRun`, `OwnerClose`) and captured
// service/fiber-ref environment execution (`EnvCapture`, `EnvRun`) for Stage 4B+.

impl Machine<'_, '_> {
    pub(super) fn manual_scope_intrinsic(
        &mut self,
        op: LayerIntrinsic,
        binding: Local,
    ) -> Result<(), Error> {
        match op {
            LayerIntrinsic::OwnerNew => {
                self.release_operands()?;
                let id = self.owners.len();
                self.owners.push(OwnerState::default());
                let handle = Value::Owner(self.owner_handle(id));
                self.store(binding, handle)
            }
            LayerIntrinsic::OwnerRun => {
                let task = self.scratch.pop().expect("owner_run task");
                let owner_val = self.scratch.pop().expect("owner_run owner");
                let owner = match self.owner_index(&owner_val) {
                    Ok(o) => o,
                    Err(err) => {
                        self.heap.drop_values(vec![owner_val, task])?;
                        return Err(err);
                    }
                };
                self.heap.drop_value(owner_val)?;
                let previous = self.current_owner;
                let evidence = self.current_evidence;
                self.current_owner = owner;
                self.current_evidence = Some(OwnerEvidence::from_owner(&self.owner_handle(owner)));
                self.scratch.extend([task, Value::Unit]);
                self.await_task_fresh(Destination::RestoreOwnerEvidence {
                    previous,
                    evidence,
                    binding,
                })
            }
            LayerIntrinsic::OwnerClose => self.exec_owner_close(binding),
            LayerIntrinsic::EnvCapture => {
                self.release_operands()?;
                let services = self.snapshot_active_services()?;
                let refs = match self.snapshot_fiber_refs() {
                    Ok(r) => r,
                    Err(err) => {
                        self.heap.drop_values(services)?;
                        return Err(err);
                    }
                };
                let env_val = self.heap.allocate(Data::CapturedEnv { services, refs });
                self.store(binding, env_val)
            }
            LayerIntrinsic::EnvRun => self.exec_env_run(binding),
            _ => unreachable!("non-manual-scope intrinsic"),
        }
    }

    fn exec_owner_close(&mut self, binding: Local) -> Result<(), Error> {
        let opt_cause = self.scratch.pop().expect("owner_close opt cause");
        let owner_val = self.scratch.pop().expect("owner_close owner");
        let owner = match self.owner_index(&owner_val) {
            Ok(o) => o,
            Err(err) => {
                self.heap.drop_values(vec![owner_val, opt_cause])?;
                return Err(err);
            }
        };
        self.heap.drop_value(owner_val)?;
        let exit_override = match std_coop::extract_opt_value(self.heap, opt_cause)? {
            Some(cval) => Some(CauseToken::from_cause_value(self.heap, cval)?),
            None => None,
        };
        if self.owners[owner].is_closing_or_closed() {
            if let Some(c) = exit_override {
                self.heap.drop_cause(c)?;
            }
            return self.store(binding, Value::Unit);
        }
        let previous = self.current_owner;
        self.begin_close_scope_with_override(
            owner,
            previous,
            ScopeOutcome::Normal {
                binding: Some(binding),
                value: Value::Unit,
            },
            exit_override,
            false,
        )
    }

    fn exec_env_run(&mut self, binding: Local) -> Result<(), Error> {
        let task = self.scratch.pop().expect("env_run task");
        let env_val = self.scratch.pop().expect("env_run env");
        let env = manual_scope::unpack_captured_env(self.heap, env_val, task)?;
        let previous = mem::replace(&mut self.fiber_refs, env.refs);
        let inner = Destination::RestoreEnvRefs { previous, binding };
        let dest = if env.services.is_empty() {
            inner
        } else {
            Destination::WithServices {
                services: env.services,
                next: Box::new(inner),
            }
        };
        self.scratch.extend([env.task, Value::Unit]);
        self.await_task_fresh(dest)
    }
}
