impl Machine<'_, '_> {
    fn returned_frame(&mut self, destination: Destination) -> Result<(), Error> {
        match destination {
            Destination::RecoverySelection { id } => self.complete_recovery(id)?,
            Destination::RecoveryHelper { id, binding } => {
                let value = self.pending.take().expect("helper result");
                self.store_transport(binding, value, id)?;
            }
            Destination::RecoveryBody {
                binding,
                owner,
                evidence,
            } => {
                self.current_owner = owner;
                self.current_evidence = evidence;
                let value = self.pending.take().expect("selected body result");
                self.store(binding, value)?;
            }
            Destination::LayerRun { provider, binding } => {
                let value = self.pending.take().expect("layer result");
                self.leave_provider_outcome(
                    provider,
                    ScopeOutcome::Normal {
                        binding: Some(binding),
                        value,
                    },
                )?;
            }
            Destination::Handle {
                activation,
                binding,
            } => self.handler_returned(activation, binding)?,
            Destination::Discontinue { cont_id, binding } => {
                self.discontinue_returned(cont_id, binding)?;
            }
            Destination::Invocation(id) => {
                self.invocations
                    .get_mut(&id)
                    .expect("running invocation")
                    .callee = self.pending.take();
                self.ready = Some(id);
            }
            Destination::Catch { handler, binding }
            | Destination::CatchDefect { handler, binding } => {
                self.pending_handler = Some(handler);
                self.heap
                    .drop_value(self.pending_handler.take().expect("unused handler"))?;
                let value = self.pending.take().expect("try result");
                self.store(binding, value)?;
            }
            Destination::CaptureExit { binding } => {
                kernel_resources::deliver_capture_exit(self, binding)?;
            }
            Destination::Initialize { name, binding } => {
                let value = self.pending.take().expect("returned token");
                // Another evaluation may have computed it while this one was
                // paused. The first value stays.
                let owned = if matches!(self.globals.get(&name), Some(Some(_))) {
                    value
                } else {
                    let shared = self.heap.dup(&value)?;
                    self.globals.insert(name.clone(), Some(value));
                    shared
                };
                self.deliver(&binding.map_or(Destination::Top, Destination::Bind), owned)?;
            }
            Destination::Modify { cell, binding } => {
                self.complete_modify(&cell, binding)?;
            }
            Destination::CliStep { state, binding } => {
                self.complete_cli_step(*state, binding)?;
            }
            Destination::ListSort { state, binding } => {
                self.complete_list_sort_step(*state, binding)?;
            }
            Destination::ListCb { state, binding } => {
                self.complete_list_cb_step(*state, binding)?;
            }
            Destination::CloseScope {
                owner,
                previous,
                binding,
            } => {
                let value = self.pending.take().expect("scope result");
                self.begin_close_scope(owner, previous, ScopeOutcome::Normal { binding, value })?;
            }
            Destination::ClosingScope { state } => {
                let unit = self.pending.take().expect("finalizer return");
                self.heap.drop_value(unit)?;
                self.step_close_scope(state)?;
            }
            Destination::RestoreOwner { previous, binding } => {
                self.current_owner = previous;
                let value = self.pending.take().expect("selected-owner result");
                self.store(binding, value)?;
            }
            destination => self.returned_control_destination(destination)?,
        }
        Ok(())
    }

    fn returned_control_destination(&mut self, destination: Destination) -> Result<(), Error> {
        match destination {
            Destination::Loop {
                id,
                code,
                args,
                binding,
            } => {
                let ignored = self.pending.take().expect("loop iteration result");
                self.heap.drop_value(ignored)?;
                for arg in &args {
                    match self.heap.dup(arg) {
                        Ok(dup) => self.scratch.push(dup),
                        Err(err) => {
                            self.heap.drop_values(args)?;
                            return Err(err);
                        }
                    }
                }
                self.call(
                    code,
                    Destination::Loop {
                        id,
                        code,
                        args,
                        binding,
                    },
                )?;
            }
            Destination::FunctionBoundary { binding } => {
                let value = self.pending.take().expect("function boundary result");
                self.store(binding, value)?;
            }
            Destination::GenerateStrict { items, binding, .. } => {
                let ignored = self.pending.take().expect("strict generator return");
                self.heap.drop_value(ignored)?;
                let list = self.heap.construct("$list", items)?;
                self.store(binding, list)?;
            }
            Destination::GeneratorStep { gen_id, binding } => {
                let ignored = self.pending.take().expect("lazy generator return");
                self.heap.drop_value(ignored)?;
                if let Some(slot) = self.generators.get_mut(&gen_id) {
                    slot.run = GeneratorRun::Done;
                }
                let none = self.heap.construct("Prelude.Option.None", vec![])?;
                self.store(binding, none)?;
            }
            Destination::LazyComplete { .. }
            | Destination::AcquireRegister { .. }
            | Destination::BracketUse { .. }
            | Destination::BracketRelease { .. }
            | Destination::BracketFinish { .. } => {
                self.returned_resource_destination(destination)?;
            }
            Destination::DiscardFinalizer => {
                let ignored = self.pending.take().expect("discarded result");
                self.heap.drop_value(ignored)?;
            }
            Destination::RaiseFromCatch
            | Destination::HostSyncCallback { .. }
            | Destination::HostApplyChain { .. }
            | Destination::ForeignLayerBuildFinish { .. } => {
                self.returned_foreign_destination(destination)?;
            }
            Destination::RestoreMask { .. }
            | Destination::DiscardCleanupDone { .. }
            | Destination::OnExitDiscardRunFin { .. }
            | Destination::EnsuringFinish { .. }
            | Destination::EnsuringDone { .. }
            | Destination::OnExitDecide { .. }
            | Destination::OnExitRunFin { .. }
            | Destination::OnExitFinish { .. }
            | Destination::CatchCause { .. }
            | Destination::OrDie { .. }
            | Destination::TimedFinish { .. }
            | Destination::CachedComplete { .. }
            | Destination::ProvideContext { .. }
            | Destination::WithServices { .. }
            | Destination::RestoreFiberRef { .. }
            | Destination::RestoreOwnerEvidence { .. }
            | Destination::RestoreEnvRefs { .. }
            | Destination::RestoreRandom { .. }
            | Destination::LayerBuildFinish { .. } => {
                self.returned_async_destination(destination)?;
            }
            destination => {
                let value = self.pending.take().expect("returned token");
                self.deliver(&destination, value)?;
            }
        }
        Ok(())
    }

    fn returned_foreign_destination(&mut self, destination: Destination) -> Result<(), Error> {
        match destination {
            Destination::RaiseFromCatch => {
                let err_val = self.pending.take().expect("catch mapped error");
                self.scratch.push(err_val);
                self.raise_ordinary()?;
            }
            Destination::HostSyncCallback {
                req_id,
                mut remaining_args,
            } => {
                let val = self.pending.take().expect("sync callback return");
                if let Some(next_arg) = remaining_args.pop_front() {
                    self.scratch.extend([val, next_arg]);
                    self.apply_fresh(Destination::HostSyncCallback {
                        req_id,
                        remaining_args,
                    })?;
                } else {
                    self.foreign.sync_cb_result = Some((req_id, Ok(val)));
                }
            }
            Destination::HostApplyChain { mut remaining_args } => {
                let val = self.pending.take().expect("async callback intermediate");
                if let Some(next_arg) = remaining_args.pop_front() {
                    self.scratch.extend([val, next_arg]);
                    let next_dest = if remaining_args.is_empty() {
                        Destination::Top
                    } else {
                        Destination::HostApplyChain { remaining_args }
                    };
                    self.apply_fresh(next_dest)?;
                } else {
                    self.top = Some(val);
                }
            }
            Destination::ForeignLayerBuildFinish { target, .. } => {
                let handle = self.pending.take().expect("built host layer handle");
                let ctx = self.wrap_host_context_handle(handle)?;
                self.deliver_layer_build_ok(target, ctx)?;
            }
            _ => unreachable!("non-foreign destination in returned_foreign_destination"),
        }
        Ok(())
    }

    fn returned_resource_destination(&mut self, destination: Destination) -> Result<(), Error> {
        match destination {
            Destination::LazyComplete { lazy, binding } => {
                kernel_lazy::complete_lazy_ok(self, lazy.id(), binding)?;
            }
            Destination::AcquireRegister {
                owner,
                release,
                binding,
            } => {
                kernel_resources::deliver_acquire_register(self, owner, release, binding)?;
            }
            Destination::BracketUse {
                use_fn,
                release_fn,
                binding,
            } => {
                kernel_resources::deliver_bracket_use(self, use_fn, release_fn, binding)?;
            }
            Destination::BracketRelease {
                resource,
                release_fn,
                binding,
            } => {
                kernel_resources::deliver_bracket_release(self, resource, release_fn, binding)?;
            }
            Destination::BracketFinish {
                outcome,
                saved_mask,
                binding,
            } => {
                let ignored = self.pending.take().expect("bracket release result");
                self.heap.drop_value(ignored)?;
                self.finish_masked_cleanup_ok(outcome, saved_mask, binding)?;
            }
            _ => unreachable!("non-resource destination"),
        }
        Ok(())
    }
}
