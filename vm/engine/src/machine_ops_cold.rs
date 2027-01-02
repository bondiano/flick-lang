//! Cold-path instruction dispatch for rare and effectful Engine opcodes.
//!
//! Kept behind a single `#[cold] #[inline(never)]` entry point so hot dispatch
//! loops stay compact in L1i cache and share one copy of cold opcode handling
//! across `step_at` and `exec_batch_instr`.

use flick_vm_core::flat::{DictShapeId, FlatVal, patterns as flat_patterns};
use flick_vm_core::{Data, Error};

use super::machine::Machine;
use super::opcode::Instr;

impl Machine<'_, '_> {
    #[cold]
    #[inline(never)]
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive cold-path dispatch for rare and effectful Engine opcodes"
    )]
    pub(super) fn step_cold(&mut self, code: usize, pc: usize, instr: &Instr) -> Result<(), Error> {
        match instr {
            Instr::String { dst, value } => {
                let val = self.heap.alloc_string(value.clone());
                self.store_raw(*dst, val);
            }
            Instr::BigInt { dst, value } => {
                let val = self.heap.alloc_bigint(value.clone());
                self.store_raw(*dst, val);
            }
            Instr::Label { dst, value } => {
                let val = self.heap.alloc_cold_leaf(Data::Label(value.clone()));
                self.store_raw(*dst, val);
            }
            Instr::ServiceTag { dst, key } => {
                let val = self.heap.alloc_service_tag(key.clone());
                self.store_raw(*dst, val);
            }
            Instr::ReadOwnerEvidence { dst } => {
                let value = self.current_evidence.map_or(FlatVal::UNIT, |ev| {
                    self.heap.pack_owner(ev.execution, ev.index)
                });
                self.store_raw(*dst, value);
            }
            Instr::StringPredicate {
                dst,
                kind,
                needle,
                subject,
            } => {
                self.stage_slots(&[*needle, *subject])?;
                let matched = super::flat_string::eval_string_predicate_flat(
                    self.heap,
                    *kind,
                    self.scratch[0],
                    self.scratch[1],
                )?;
                self.finish_primitive(*dst, FlatVal::from_bool(matched))?;
            }
            Instr::HostIntrinsic { dst, kind, src } => {
                self.exec_host_intrinsic(*dst, *kind, *src)?;
            }
            Instr::HostService { dst, op, args } => {
                self.exec_host_service(*dst, *op, args)?;
            }
            Instr::Cli { dst, op, args } => self.exec_cli(*dst, *op, args)?,
            Instr::ListSortBy { dst, cmp, list } => {
                self.exec_list_sort_by(*dst, *cmp, *list)?;
            }
            Instr::ListCb { dst, op, args } => {
                self.exec_list_cb(*dst, *op, args)?;
            }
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
            Instr::ReuseRecord {
                dst,
                object,
                fields,
            } => {
                let aux = self.flat_tables().fn_aux[code][pc] as usize;
                let shape = self.flat_tables().records[aux].shape;
                self.stage_slots(&[*object])?;
                for (_, slot) in fields {
                    let val = self.take_value(*slot)?;
                    self.scratch.push(val);
                }
                let candidate = self.scratch.remove(0);
                let sorted: Vec<FlatVal> = self.flat_tables().records[aux]
                    .canon_perm
                    .iter()
                    .map(|&idx| self.scratch[idx])
                    .collect();
                self.scratch.clear();
                let val = self.heap.reuse_record(candidate, shape, &sorted)?;
                self.store_value(*dst, val)?;
            }
            Instr::BoxAggregate { dst, value, layout } => {
                self.stage_slots(&[*value])?;
                let agg = self.scratch.pop().expect("aggregate");
                let boxed = self.heap.alloc_boxed_agg(agg, layout.as_deref().cloned());
                self.store_value(*dst, boxed)?;
            }
            Instr::UnboxBorrow { dst, object } => {
                let receiver = self.peek_value_rep(*object)?;
                let val = self.heap.unbox_borrow(receiver)?;
                self.store_value(*dst, val)?;
            }
            Instr::UnboxConsume { dst, object } => {
                self.stage_slots(&[*object])?;
                let boxed = self.scratch.pop().expect("boxed aggregate");
                let val = self.heap.unbox_consume(boxed)?;
                self.store_value(*dst, val)?;
            }
            Instr::Update {
                dst,
                object,
                labels: _,
                values,
            } => {
                let aux = self.flat_tables().fn_aux[code][pc] as usize;
                self.stage_slots(&[*object])?;
                self.stage_slots(values)?;
                let compiled_labels = self.flat_tables().updates[aux].clone();
                let val = flat_patterns::update_fields(
                    self.heap,
                    &mut self.scratch,
                    &compiled_labels,
                    &mut self.fuel,
                )?;
                self.finish_primitive(*dst, val)?;
            }
            Instr::Match {
                dst,
                object,
                pattern,
            } => {
                let receiver = self.peek_value_rep(*object)?;
                let aux = self.flat_tables().fn_aux[code][pc] as usize;
                let compiled = self.flat_tables().patterns.get(aux).cloned();
                let val = match compiled.as_ref() {
                    Some(pat) => flat_patterns::execute_compiled(
                        self.heap,
                        receiver,
                        pat,
                        &mut self.fuel,
                        &mut self.scratch,
                    )?,
                    None => flat_patterns::execute(
                        self.heap,
                        receiver,
                        pattern,
                        &mut self.fuel,
                        &mut self.scratch,
                    )?,
                };
                self.store_value(*dst, val)?;
            }
            Instr::Task {
                dst,
                code: task_code,
                captures,
            } => self.exec_task(*dst, *task_code, captures)?,
            Instr::Dictionary { dst, entries } => {
                let shape = self.flat_tables().fn_aux[code][pc];
                self.exec_dictionary(*dst, entries, DictShapeId::from_raw(shape))?;
            }
            Instr::Structure {
                dst,
                object,
                expected,
            } => self.exec_structure(*dst, *object, *expected)?,
            Instr::VarMake { dst, src } => {
                self.stage_slots(&[*src])?;
                let contents = self.scratch.pop().expect("var init");
                let root = self.heap.alloc_var(self.execution, contents);
                let reg_copy = self.heap.dup(root)?;
                self.frame_mut().push_var(root);
                self.store_raw(*dst, reg_copy);
            }
            Instr::VarGet { dst, var } => {
                self.stage_slots(&[*var])?;
                let handle = self.scratch[0];
                let val = self.heap.var_get(handle, self.execution)?;
                self.finish_primitive(*dst, val)?;
            }
            Instr::VarSet { dst, var, value } => {
                self.stage_slots(&[*var, *value])?;
                let handle = self.scratch[0];
                let replacement = self.scratch.pop().expect("var replacement");
                self.heap.var_set(handle, self.execution, replacement)?;
                self.finish_primitive(*dst, FlatVal::UNIT)?;
            }
            Instr::Within {
                dst,
                owner,
                code: body_code,
                args,
            } => self.exec_within(*dst, *owner, *body_code, args)?,
            Instr::WithOwnerEvidence {
                dst,
                owner,
                code: body_code,
                args,
            } => self.exec_with_owner_evidence(*dst, *owner, *body_code, args)?,
            Instr::GenerateStrict {
                dst,
                code: gen_code,
                args,
            } => self.exec_generate_strict(*dst, *gen_code, args)?,
            Instr::GenerateLazy {
                dst,
                code: gen_code,
                captures,
                limit,
            } => self.exec_generate_lazy(*dst, *gen_code, captures, *limit)?,
            Instr::Yield { dst, value } => self.exec_yield(*dst, *value)?,
            Instr::SeqOpen { dst, source } => self.exec_seq_open(*dst, *source)?,
            Instr::SeqNext { dst, iterator } => self.exec_seq_next(*dst, *iterator)?,
            Instr::SeqOfList { dst, list } => self.exec_seq_of_list(*dst, *list)?,
            Instr::SeqToList { dst, seq } => self.exec_seq_to_list(*dst, *seq)?,
            Instr::RefMake { dst, src } => self.exec_ref_make(*dst, *src)?,
            Instr::RefGet { dst, cell } => self.exec_ref_get(*dst, *cell)?,
            Instr::RefSet { dst, cell, value } => self.exec_ref_set(*dst, *cell, *value)?,
            Instr::RefModify { dst, cell, func } => self.exec_ref_modify(*dst, *cell, *func)?,
            Instr::RefSame { dst, left, right } => self.exec_ref_same(*dst, *left, *right)?,
            Instr::ArenaMake { dst, unit } => self.exec_arena_make(*dst, *unit)?,
            Instr::ArenaAlloc { dst, arena, value } => {
                self.exec_arena_alloc(*dst, *arena, *value)?;
            }
            Instr::ArenaGet { dst, view } => self.exec_arena_get(*dst, *view)?,
            Instr::LazyMake { dst, task, local } => self.exec_lazy_make(*dst, *task, *local)?,
            Instr::LazyForce { dst, lazy } => self.exec_lazy_force(*dst, *lazy)?,
            Instr::EffectExit { dst, task } => self.exec_effect_exit(*dst, *task)?,
            Instr::EffectCatchDefect { dst, handler, task } => {
                self.exec_effect_catch_defect(*dst, *handler, *task)?;
            }
            Instr::LayerSucceed {
                dst,
                tag,
                implementation,
            } => self.exec_layer_succeed(*dst, *tag, *implementation)?,
            Instr::LayerMerge { dst, left, right } => self.exec_layer_merge(*dst, *left, *right)?,
            Instr::LayerRun { dst, layer, body } => self.exec_layer_run(*dst, *layer, *body)?,
            Instr::AsyncOp { dst, op, args } => self.exec_async_op(*dst, *op, args)?,
            Instr::LocalArray { dst, op, args } => {
                self.stage_slots(args)?;
                let value = self.heap.local_array(
                    self.execution,
                    &mut self.cells,
                    *op,
                    &self.scratch,
                    &mut self.fuel,
                )?;
                self.finish_primitive(*dst, value)?;
            }
            Instr::Arena { dst, op, args } => self.exec_arena_block(*dst, *op, args)?,
            Instr::LayerOp { dst, op, args } => self.exec_layer_op(*dst, *op, args)?,
            Instr::FunctionBoundary {
                dst,
                code: body_code,
                args,
            } => self.exec_function_boundary(*dst, *body_code, args)?,
            Instr::UnwrapOption { dst, option } => self.exec_unwrap_option(*dst, *option)?,
            Instr::Try {
                dst,
                body,
                selector,
            } => self.exec_try(*dst, *body, *selector)?,
            Instr::TryCall(op) => self.exec_try_call(
                op.dst,
                op.callee_code,
                op.callee_captures,
                &op.guard_globals,
                &op.args,
                op.sel_code,
                &op.sel_captures,
                op.hit_pc,
            )?,
            Instr::Handle {
                dst,
                body,
                operations,
                ret,
                errors,
            } => self.exec_handle(*dst, *body, operations, *ret, *errors)?,
            Instr::Perform {
                dst,
                op_id,
                dicts,
                args,
            } => {
                let span = self.image.span(code, pc);
                self.exec_perform(*dst, *op_id, dicts, args, span)?;
            }
            Instr::ScopeRun { dst, body } => self.exec_scope_run(*dst, *body)?,
            Instr::ScopeCurrent { dst, unit } => self.exec_scope_current(*dst, *unit)?,
            Instr::ScopeAddFinalizer { dst, task } => self.exec_scope_add_finalizer(*dst, *task)?,
            Instr::ScopeAddFinalizerExit { dst, func } => {
                self.exec_scope_add_finalizer_exit(*dst, *func)?;
            }
            Instr::ScopeAddClose { dst, func } => self.exec_scope_add_close(*dst, *func)?,
            Instr::AcquireRelease {
                dst,
                acquire,
                release,
            } => self.exec_acquire_release(*dst, *acquire, *release)?,
            Instr::Bracket {
                dst,
                acquire,
                use_fn,
                release,
            } => self.exec_bracket(*dst, *acquire, *use_fn, *release)?,
            Instr::Uninterruptible { dst, task } => self.exec_uninterruptible(*dst, *task)?,
            Instr::Recovery { dst, selected } => self.exec_recovery(*dst, *selected)?,
            Instr::FromResult { dst, src } => self.exec_from_result(*dst, *src)?,
            Instr::Raise { src } => {
                self.stage_slots(&[*src])?;
                self.raise_ordinary()?;
            }
            Instr::Die { src } => self.exec_die(*src)?,
            Instr::FailureRethrow { src } => self.exec_failure_rethrow(*src)?,
            Instr::MatchFail => {
                // nothing of a program whose code is gone may run on
                let lost = self.image.functions.lost();
                return Err(lost.map_or(Error::NoMatch, |why| {
                    Error::VerificationFailed(why.to_owned())
                }));
            }

            // All hot opcodes are handled directly in `step_at` / `exec_batch_instr`.
            Instr::Literal { .. }
            | Instr::Move { .. }
            | Instr::Dup { .. }
            | Instr::Drop { .. }
            | Instr::Binary { .. }
            | Instr::Compute { .. }
            | Instr::Not { .. }
            | Instr::Neg { .. }
            | Instr::IntBit { .. }
            | Instr::Construct { .. }
            | Instr::DropReuse { .. }
            | Instr::Reuse { .. }
            | Instr::Project { .. }
            | Instr::ProjectOwned { .. }
            | Instr::Record { .. }
            | Instr::Field { .. }
            | Instr::FieldSlot { .. }
            | Instr::Closure { .. }
            | Instr::ReadCell { .. }
            | Instr::WriteCell { .. }
            | Instr::UpdateCell { .. }
            | Instr::Jump { .. }
            | Instr::Branch { .. }
            | Instr::CompareBranch { .. }
            | Instr::GuardInlined { .. }
            | Instr::Call { .. }
            | Instr::TailCall { .. }
            | Instr::CallDirect(_)
            | Instr::TailCallDirect(_)
            | Instr::Apply { .. }
            | Instr::TailApply { .. }
            | Instr::Return { .. }
            | Instr::ReturnUnit
            | Instr::ReturnMulti { .. }
            | Instr::Global { .. }
            | Instr::MatchFlag { .. }
            | Instr::MatchBranch { .. }
            | Instr::UnpackOwned { .. }
            | Instr::LoadPool { .. }
            | Instr::ClosureSpec(_)
            | Instr::Method { .. }
            | Instr::Primitive { .. }
            | Instr::Loop { .. }
            | Instr::LoopExit { .. }
            | Instr::PerformScalar { .. }
            | Instr::PerformUnitMemo { .. }
            | Instr::Await { .. }
            | Instr::ListGetBranch { .. }
            | Instr::StringCharCodeAtBranch { .. }
            | Instr::CompareOrdBranch { .. }
            | Instr::SeqNextBranch { .. }
            | Instr::HamtGetBranch { .. }
            | Instr::SwitchTag(_) => {
                unreachable!("hot instruction handled before step_cold")
            }
        }
        Ok(())
    }
}
