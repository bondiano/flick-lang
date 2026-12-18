//! Engine adapters for `flick-vm-kernel` strict/lazy generators and sequence iterators.

use std::mem;

use flick_core::ir::memory;
use flick_vm_core::Error;
use flick_vm_core::flat::cold::FlatSeqData;
use flick_vm_core::flat::{FlatListIterBranch, FlatVal, TAG_LIST, TAG_NONE, TAG_SOME};
use flick_vm_kernel::generators::{
    SeqNextStep, SeqSourceKind, advance_iterator, inspect_seq_source, mark_generator_done,
    open_iterator, suspend_yield_slot,
};

use super::machine::{ColdEnd, Discard, End, GeneratorRun, GuardMode, Machine, TransferNext};

impl Machine<'_, '_> {
    pub(super) fn exec_generate_strict(
        &mut self,
        dst: usize,
        code: usize,
        args: &[usize],
    ) -> Result<(), Error> {
        let mut vals = Vec::with_capacity(args.len());
        for &slot in args {
            vals.push(self.take_reg(slot)?);
        }
        self.push_call(
            code,
            vals,
            End::cold(ColdEnd::GenerateStrict {
                items: Vec::new(),
                remaining: None,
                dst,
            }),
        )
    }

    pub(super) fn exec_generate_lazy(
        &mut self,
        dst: usize,
        code: usize,
        captures: &[usize],
        limit: Option<usize>,
    ) -> Result<(), Error> {
        self.stage_slots(captures)?;
        if let Some(lim_slot) = limit {
            self.stage_slots(&[lim_slot])?;
        }
        let parsed_limit = if limit.is_some() {
            let lim_val = self.scratch.pop().expect("generator limit");
            let Some(n) = lim_val.as_int() else {
                self.scratch.push(lim_val);
                return Err(Error::ExpectedInt);
            };
            Some(usize::try_from(n.max(0)).unwrap_or(0))
        } else {
            None
        };
        self.heap.admit_ordinary_slice(&self.scratch)?;
        let captures_owned = mem::take(&mut self.scratch);
        let value = self.heap.alloc_seq(FlatSeqData::Generator {
            execution: self.execution,
            code: self.image.ir_codes[code],
            captures: captures_owned,
            limit: parsed_limit,
        });
        self.store_value(dst, value)
    }

    pub(super) fn exec_yield(&mut self, dst: usize, value_slot: usize) -> Result<(), Error> {
        self.stage_slots(&[value_slot])?;
        let yielded = self.scratch.pop().expect("yielded element");
        let Some(at) = self.frames.iter().rposition(|frame| {
            matches!(frame.end, End::GeneratorStep { .. })
                || matches!(&frame.end, End::Cold(c) if matches!(c.as_ref(), ColdEnd::GenerateStrict { .. }))
        }) else {
            self.scratch.push(yielded);
            return Err(Error::MissingGeneratorBoundary);
        };
        match &mut self.frames[at].end {
            End::Cold(cold) if matches!(cold.as_ref(), ColdEnd::GenerateStrict { .. }) => {
                let ColdEnd::GenerateStrict {
                    items,
                    remaining,
                    dst: strict_dst,
                } = cold.as_mut()
                else {
                    unreachable!("matched strict generator");
                };
                if let Some(rem) = remaining {
                    if *rem == 0 {
                        let strict_dst = *strict_dst;
                        let collected = mem::take(items);
                        self.scratch.push(yielded);
                        self.release_operands()?;
                        let frames = self.split_frames(at);
                        self.bump_handler_epoch();
                        self.restore_evidence();
                        self.attn.set_discard(Discard {
                            frames,
                            owner: None,
                            next: TransferNext::FinishGenerateStrict {
                                binding: strict_dst,
                                items: collected,
                            },
                            aborted: false,
                        });
                        return Ok(());
                    }
                    *rem -= 1;
                }
                items.push(yielded);
                self.store_reg(dst, FlatVal::UNIT)
            }
            End::GeneratorStep {
                gen_id,
                dst: caller_dst,
            } => {
                let gen_id = *gen_id;
                let caller_dst = *caller_dst;
                let old_owner = self.current_owner;
                let captured = self.split_frames(at);
                self.bump_handler_epoch();
                self.restore_evidence();
                let exhausted = suspend_yield_slot(&mut self.generators, gen_id, old_owner, dst);
                if exhausted {
                    self.scratch.push(yielded);
                    self.release_operands()?;
                    self.attn.set_discard(Discard {
                        frames: captured,
                        owner: Some(self.current_owner),
                        next: TransferNext::DeliverNone {
                            binding: caller_dst,
                        },
                        aborted: false,
                    });
                    return Ok(());
                }
                if let Some(slot) = self.generators.get_mut(&gen_id)
                    && let GeneratorRun::Suspended {
                        frames: saved_frames,
                        ..
                    } = &mut slot.run
                {
                    *saved_frames = captured;
                }
                let some = self.heap.construct_tagged(TAG_SOME, 1, &[yielded]);
                self.store_value(caller_dst, some)
            }
            _ => unreachable!("matched generator boundary"),
        }
    }

    pub(super) fn exec_seq_open(&mut self, dst: usize, source_slot: usize) -> Result<(), Error> {
        self.stage_slots(&[source_slot])?;
        let source = self.scratch.pop().expect("seq source");
        let id = self.handler_identity()?;
        let image = self.image;
        let (handle, root) = open_iterator(
            self.heap,
            self.execution,
            source,
            id,
            &mut self.generators,
            |code| {
                image
                    .code_indices
                    .get(&code)
                    .copied()
                    .ok_or(Error::InvalidProgram(memory::Error::UnknownCode(code)))
            },
        )?;
        self.frame_mut().push_iterator(root);
        self.store_value(dst, handle)
    }

    pub(super) fn exec_seq_next(&mut self, dst: usize, iter_slot: usize) -> Result<(), Error> {
        self.stage_slots(&[iter_slot])?;
        let step = advance_iterator(self.heap, self.execution, &self.scratch[0]);
        self.release_operands()?;
        match step? {
            SeqNextStep::Element(elem) => {
                let some = self.heap.construct_tagged(TAG_SOME, 1, &[elem]);
                self.store_value(dst, some)
            }
            SeqNextStep::Exhausted => {
                let none = self.heap.construct_tagged(TAG_NONE, 0, &[]);
                self.store_value(dst, none)
            }
            SeqNextStep::DriveGenerator(gen_id) => self.drive_generator_next(gen_id, dst),
        }
    }

    pub(super) fn exec_seq_next_branch(
        &mut self,
        base: usize,
        dst: Option<usize>,
        iter_slot: usize,
        some_pc: usize,
        none_pc: usize,
        fallback_pc: usize,
    ) -> Result<usize, Error> {
        if self.guard_mode != GuardMode::Normal {
            self.record_guard_fallback();
            return Ok(fallback_pc);
        }
        let iter_val = self.peek_reg_at(base, iter_slot)?;
        match self
            .heap
            .advance_list_iter_branch(self.execution, iter_val, dst.is_some())?
        {
            FlatListIterBranch::Element(elem) => {
                let taken = self.take_reg_at(base, iter_slot)?;
                self.heap.drop_val(taken)?;
                if let (Some(d), Some(val)) = (dst, elem) {
                    self.store_reg_at(base, d, val)?;
                }
                Ok(some_pc)
            }
            FlatListIterBranch::Exhausted => {
                let taken = self.take_reg_at(base, iter_slot)?;
                self.heap.drop_val(taken)?;
                Ok(none_pc)
            }
            FlatListIterBranch::Fallback => Ok(fallback_pc),
        }
    }

    fn drive_generator_next(&mut self, gen_id: usize, dst: usize) -> Result<(), Error> {
        let Some(slot) = self.generators.get_mut(&gen_id) else {
            let none = self.heap.construct_tagged(TAG_NONE, 0, &[]);
            return self.store_value(dst, none);
        };
        let run = mem::replace(&mut slot.run, GeneratorRun::Running);
        match run {
            GeneratorRun::Fresh { seq, code } => {
                if let Some(0) = slot.remaining {
                    slot.run = GeneratorRun::Done;
                    self.heap.drop_val(seq)?;
                    let none = self.heap.construct_tagged(TAG_NONE, 0, &[]);
                    return self.store_value(dst, none);
                }
                if let Some(rem) = &mut slot.remaining {
                    *rem -= 1;
                }
                self.push_call(
                    code,
                    [seq, FlatVal::UNIT],
                    End::GeneratorStep { gen_id, dst },
                )
            }
            GeneratorRun::Suspended {
                mut frames,
                owner,
                yield_binding,
            } => {
                if let Some(0) = slot.remaining {
                    slot.run = GeneratorRun::Done;
                    self.bump_handler_epoch();
                    self.attn.set_discard(Discard {
                        frames,
                        owner: Some(self.current_owner),
                        next: TransferNext::DeliverNone { binding: dst },
                        aborted: false,
                    });
                    return Ok(());
                }
                if let Some(rem) = &mut slot.remaining {
                    *rem -= 1;
                }
                self.current_owner = owner;
                let mut rest = mem::take(&mut frames.frames);
                if let Some(first) = rest.first_mut() {
                    first.end = End::GeneratorStep { gen_id, dst };
                }
                let reg_base = self.registers.len();
                self.registers.extend(frames.registers);
                for f in &mut rest {
                    f.base += reg_base;
                }
                self.frames.extend(rest);
                self.bump_handler_epoch();
                self.restore_evidence();
                self.store_reg(yield_binding, FlatVal::UNIT)
            }
            GeneratorRun::Running | GeneratorRun::Done => {
                slot.run = GeneratorRun::Done;
                let none = self.heap.construct_tagged(TAG_NONE, 0, &[]);
                self.store_value(dst, none)
            }
        }
    }

    pub(super) fn exec_seq_of_list(&mut self, dst: usize, list_slot: usize) -> Result<(), Error> {
        self.stage_slots(&[list_slot])?;
        let list = self.scratch.pop().expect("list for Seq.of_list");
        if let Err(err) = self.heap.admit_ordinary(list) {
            self.heap.drop_val(list)?;
            return Err(err);
        }
        let value = self.heap.alloc_seq(FlatSeqData::FromList(list));
        self.store_value(dst, value)
    }

    pub(super) fn exec_seq_to_list(&mut self, dst: usize, seq_slot: usize) -> Result<(), Error> {
        self.stage_slots(&[seq_slot])?;
        let source = self.scratch.pop().expect("seq for Seq.to_list");
        if self.heap.list_view(source).is_ok() {
            return self.store_value(dst, source);
        }
        let image = self.image;
        let kind = match inspect_seq_source(self.heap, self.execution, &source, |c| {
            image
                .code_indices
                .get(&c)
                .copied()
                .ok_or(Error::InvalidProgram(memory::Error::UnknownCode(c)))
        }) {
            Ok(kind) => kind,
            Err(Err(err) | Ok(err)) => {
                self.scratch.push(source);
                return Err(err);
            }
        };
        match kind {
            SeqSourceKind::ListBacking(owned) => {
                self.heap.drop_val(source)?;
                self.store_value(dst, owned)
            }
            SeqSourceKind::Generator { code, limit } => self.push_call(
                code,
                [source, FlatVal::UNIT],
                End::cold(ColdEnd::GenerateStrict {
                    items: Vec::new(),
                    remaining: limit,
                    dst,
                }),
            ),
        }
    }

    pub(super) fn finish_generate_strict(
        &mut self,
        dst: usize,
        items: &[FlatVal],
    ) -> Result<(), Error> {
        let list = self.heap.construct_tagged(TAG_LIST, items.len(), items);
        self.store_value(dst, list)
    }

    pub(super) fn finish_lazy_generator_eof(
        &mut self,
        gen_id: usize,
        dst: usize,
    ) -> Result<(), Error> {
        mark_generator_done(&mut self.generators, gen_id);
        let none = self.heap.construct_tagged(TAG_NONE, 0, &[]);
        self.store_value(dst, none)
    }

    pub(super) fn unwind_lazy_generator(&mut self, gen_id: usize) {
        mark_generator_done(&mut self.generators, gen_id);
    }
}
