//! Instruction dispatch and intrinsic Wasm codegen for native pure regions.

#![cfg(feature = "wasm-region-emit")]

use flick_core::ir::memory::{Intrinsic, ValueRep};
use wasm_encoder::{BlockType, Instruction};

use super::arena::{GL_BAILOUT_CODE, mem0};
use super::emit::emit_fuel_tick;
use super::emit_calls::FnEmitter;
use super::emit_list_cb::emit_list_cb;
use super::emit_ops_arith::{
    IMP_PRIM_INTRINSIC, IMP_PRIM_MATCH, IMP_PRIM_RECORD_UPDATE, emit_binary_compute,
    emit_binary_compute_into, emit_box_i64, emit_expect_tag_ptr_kind, emit_load_immediate,
    emit_unbox_i64,
};
use super::emit_ops_bits::emit_int_bit_into;
use super::emit_ops_cmp::{emit_compare_branch, emit_neg_or_not};
use super::emit_ops_conv::{emit_fixed_width_intrinsic, is_inline_fixed_width};
use super::emit_ops_data::{
    emit_construct, emit_field, emit_field_slot, emit_project, emit_record,
};
use super::emit_ops_match::{emit_dictionary, emit_match_flag, emit_method};
use super::emit_ops_seq::{emit_list_get_branch, emit_seq_next, emit_seq_open};
use super::emit_ops_seq_branch::emit_seq_next_branch;
use super::emit_ops_str_read::emit_string_read_branch;
#[cfg(all(
    feature = "vm-plugins",
    feature = "native-regions",
    not(target_arch = "wasm32")
))]
use super::hot::emit_call as emit_hot_call;
use super::layout::{
    BAILOUT_CELL_IDENTITY, BAILOUT_GUARD, OBJ_BOXED_AGG, OBJ_FLAG_AGGREGATE, OBJ_VAR_CELL,
    RegionIntrinsic, SCRATCH_ARGS_ADDR, TAG_BOOL, TAG_EXTERNAL_CELL, TAG_MASK, TAG_PTR, TAG_SHIFT,
    val_reuse_null, val_unit,
};
use crate::opcode::{Immediate, Instr, ValueSource};

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive Engine opcode dispatch for Wasm region emission"
)]
pub(crate) fn emit_op_instr(em: &mut FnEmitter<'_, '_>, pc: usize, instr: &Instr) {
    match instr {
        Instr::Literal { dst, value } => {
            if em.ctx.facts.is_unboxed_i64(em.code, *dst)
                && let Immediate::Int64(v) = *value
            {
                em.f.instruction(&Instruction::I64Const(v));
            } else {
                emit_load_immediate(em, *value);
            }
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::String { dst, value } => {
            let idx = em
                .ctx
                .tables
                .string_index(value)
                .expect("interned string literal");
            let off = em.ctx.tables.string_offsets[idx];
            let v = TAG_MASK | (TAG_PTR << TAG_SHIFT) | u64::from(off);
            em.f.instruction(&Instruction::I64Const(v as i64));
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::Dup { src, dst } | Instr::Move { src, dst } => {
            let s = em.slot(*src);
            let d = em.slot(*dst);
            match (
                em.ctx.facts.is_unboxed_i64(em.code, *src),
                em.ctx.facts.is_unboxed_i64(em.code, *dst),
            ) {
                (true, false) => {
                    em.f.instruction(&Instruction::LocalGet(s));
                    emit_box_i64(em);
                    em.f.instruction(&Instruction::LocalSet(d));
                }
                (false, true) => {
                    em.f.instruction(&Instruction::LocalGet(s));
                    emit_unbox_i64(em);
                    em.f.instruction(&Instruction::LocalSet(d));
                }
                _ => {
                    em.f.instruction(&Instruction::LocalGet(s));
                    em.f.instruction(&Instruction::LocalSet(d));
                }
            }
        }
        Instr::Drop { .. }
        | Instr::LoadPool { .. }
        | Instr::UnpackOwned { .. }
        | Instr::CallDirect(_)
        | Instr::TailCallDirect(_) => {}
        Instr::Binary {
            dst,
            op,
            left,
            right,
        } => {
            let unboxed = em.ctx.facts.is_unboxed_i64(em.code, *dst);
            emit_binary_compute_into(
                em,
                *op,
                ValueSource::Slot(*left),
                ValueSource::Slot(*right),
                unboxed,
            );
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::Compute {
            dst,
            op,
            left,
            right,
        } => {
            let unboxed = em.ctx.facts.is_unboxed_i64(em.code, *dst);
            emit_binary_compute_into(em, *op, *left, *right, unboxed);
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::IntBit {
            dst,
            op,
            left,
            right,
        } => {
            let unboxed = em.ctx.facts.is_unboxed_i64(em.code, *dst);
            emit_int_bit_into(em, *op, *left, *right, unboxed);
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::CompareBranch {
            op,
            left,
            right,
            then_pc,
            else_pc,
        } => emit_compare_branch(em, *op, *left, *right, *then_pc, *else_pc),
        Instr::ListGetBranch {
            dst,
            index,
            list,
            some_pc,
            none_pc,
        } => emit_list_get_branch(em, *dst, *index, *list, *some_pc, *none_pc),
        Instr::StringCharCodeAtBranch {
            kind,
            dst,
            index,
            string,
            some_pc,
            none_pc,
        } => emit_string_read_branch(em, *kind, *dst, *index, *string, *some_pc, *none_pc),
        Instr::CompareOrdBranch {
            left,
            right,
            lt_pc,
            eq_pc,
            gt_pc,
        } => {
            super::emit_ops_seq::emit_compare_ord_branch(em, *left, *right, *lt_pc, *eq_pc, *gt_pc);
        }
        Instr::SeqNextBranch {
            dst,
            iterator,
            some_pc,
            none_pc,
            ..
        } => emit_seq_next_branch(em, *dst, *iterator, *some_pc, *none_pc),
        Instr::SwitchTag(op) => super::emit_ops_switch::emit_switch_tag(em, op),
        Instr::Not { .. } | Instr::Neg { .. } => emit_neg_or_not(em, instr),
        Instr::Construct {
            dst,
            tag,
            fields,
            dicts,
            rep,
            ..
        } => emit_construct(em, *dst, *tag, fields, dicts, *rep),
        Instr::DropReuse { dst, object } => {
            let s = em.slot(*object);
            // Bail Guard if object is an Aggregate (matches Reference admit_reuse_candidate).
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::I64Const(46));
            em.f.instruction(&Instruction::I64ShrU);
            em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_PTR) as i64));
            em.f.instruction(&Instruction::I64Eq);
            em.push_if(BlockType::Empty);
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::I32WrapI64);
            em.f.instruction(&Instruction::I32Load(mem0(0, 2)));
            em.f.instruction(&Instruction::I32Const(OBJ_FLAG_AGGREGATE as i32));
            em.f.instruction(&Instruction::I32And);
            em.push_if(BlockType::Empty);
            em.emit_bail(BAILOUT_GUARD);
            em.pop_end();
            em.pop_end();
            em.f.instruction(&Instruction::I64Const(val_reuse_null() as i64));
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::Reuse {
            dst,
            tag,
            fields,
            dicts,
            ..
        } => emit_construct(em, *dst, *tag, fields, dicts, ValueRep::Cell),
        Instr::Record { dst, fields, .. } | Instr::ReuseRecord { dst, fields, .. } => {
            emit_record(em, *dst, fields);
        }
        Instr::BoxAggregate { dst, value, .. } => {
            let s = em.slot(*value);
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::LocalTee(em.s_i64_0));
            em.f.instruction(&Instruction::I64Const(46));
            em.f.instruction(&Instruction::I64ShrU);
            em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_PTR) as i64));
            em.f.instruction(&Instruction::I64Ne);
            em.push_if(BlockType::Empty);
            em.emit_bail(BAILOUT_GUARD);
            em.pop_end();
            em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
            em.f.instruction(&Instruction::I32WrapI64);
            em.f.instruction(&Instruction::I32Load(mem0(0, 2)));
            em.f.instruction(&Instruction::I32Const(OBJ_FLAG_AGGREGATE as i32));
            em.f.instruction(&Instruction::I32And);
            em.f.instruction(&Instruction::I32Eqz);
            em.push_if(BlockType::Empty);
            em.emit_bail(BAILOUT_GUARD);
            em.pop_end();
            super::emit_ops_arith::emit_alloc_word_obj(em, OBJ_BOXED_AGG, 0);
            // Store actual Val64 at +8
            em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
            em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
            em.f.instruction(&Instruction::I64Store(mem0(8, 3)));
            // Keep ptr Val64 on stack? emit_alloc_word_obj left Val64 on stack!
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::UnboxBorrow { dst, object } | Instr::UnboxConsume { dst, object } => {
            let s = em.slot(*object);
            em.f.instruction(&Instruction::LocalGet(s));
            emit_expect_tag_ptr_kind(em, OBJ_BOXED_AGG);
            em.f.instruction(&Instruction::I64Load(mem0(8, 3)));
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::Project { dst, object, field } | Instr::ProjectOwned { dst, object, field } => {
            emit_project(em, *dst, *object, *field);
        }
        Instr::Field {
            dst, object, field, ..
        } => emit_field(em, *dst, *object, field),
        Instr::FieldSlot {
            dst,
            object,
            field,
            slot,
        } => emit_field_slot(em, *dst, *object, field, *slot),
        Instr::Update {
            dst,
            object,
            labels,
            values,
        } => {
            let uid = em.ctx.tables.intern_record_update(labels);
            for (i, &slot) in values.iter().enumerate() {
                let s = em.slot(slot);
                em.f.instruction(&Instruction::I32Const(
                    SCRATCH_ARGS_ADDR + i32::try_from(i * 8).expect("off"),
                ));
                em.f.instruction(&Instruction::LocalGet(s));
                em.f.instruction(&Instruction::I64Store(mem0(0, 3)));
            }
            em.f.instruction(&Instruction::I32Const(uid));
            let o = em.slot(*object);
            em.f.instruction(&Instruction::LocalGet(o));
            em.f.instruction(&Instruction::I32Const(
                i32::try_from(values.len()).expect("len"),
            ));
            em.f.instruction(&Instruction::Call(IMP_PRIM_RECORD_UPDATE));
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
            emit_check_bail(em);
        }
        Instr::Match {
            dst,
            object,
            pattern,
        } => {
            let pid = em.ctx.tables.intern_pattern(pattern);
            em.f.instruction(&Instruction::I32Const(pid));
            let o = em.slot(*object);
            em.f.instruction(&Instruction::LocalGet(o));
            em.f.instruction(&Instruction::I32Const(0));
            em.f.instruction(&Instruction::Call(IMP_PRIM_MATCH));
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
            emit_check_bail(em);
        }
        Instr::MatchFlag {
            dst,
            object,
            pattern,
        } => {
            emit_match_flag(em, *object, pattern);
            em.f.instruction(&Instruction::I64ExtendI32U);
            em.f.instruction(&Instruction::I64Const(
                (TAG_MASK | (TAG_BOOL << TAG_SHIFT)) as i64,
            ));
            em.f.instruction(&Instruction::I64Or);
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::MatchBranch {
            object,
            pattern,
            then_pc,
            else_pc,
        } => {
            emit_match_flag(em, *object, pattern);
            em.push_if(BlockType::Empty);
            emit_fuel_tick(&mut em.f);
            em.jump_to_pc(*then_pc);
            em.push_else();
            emit_fuel_tick(&mut em.f);
            em.jump_to_pc(*else_pc);
            em.pop_end();
        }
        Instr::Dictionary { dst, entries } => emit_dictionary(em, *dst, entries),
        Instr::Method {
            dst,
            dictionary,
            field,
        } => emit_method(em, pc, *dst, *dictionary, *field),
        Instr::VarMake { dst, src } => {
            let s = em.slot(*src);
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
            super::emit_ops_arith::emit_alloc_word_obj(em, OBJ_VAR_CELL, 0);
            em.f.instruction(&Instruction::LocalSet(em.s_i64_1));
            em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
            em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
            em.f.instruction(&Instruction::I64Store(mem0(8, 3)));
            em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::VarGet { dst, var } | Instr::ReadCell { dst, var } => {
            let v = em.slot(*var);
            em.f.instruction(&Instruction::LocalGet(v));
            emit_expect_tag_ptr_kind(em, OBJ_VAR_CELL);
            em.f.instruction(&Instruction::I64Load(mem0(8, 3)));
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::VarSet { dst, var, value } => {
            let v = em.slot(*var);
            let val = em.slot(*value);
            em.f.instruction(&Instruction::LocalGet(v));
            emit_expect_tag_ptr_kind(em, OBJ_VAR_CELL);
            em.f.instruction(&Instruction::LocalGet(val));
            em.f.instruction(&Instruction::I64Store(mem0(8, 3)));
            em.f.instruction(&Instruction::I64Const(val_unit() as i64));
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::WriteCell { var, value } => {
            let v = em.slot(*var);
            let val = em.slot(*value);
            em.f.instruction(&Instruction::LocalGet(v));
            emit_expect_tag_ptr_kind(em, OBJ_VAR_CELL);
            em.f.instruction(&Instruction::LocalGet(val));
            em.f.instruction(&Instruction::I64Store(mem0(8, 3)));
        }
        Instr::UpdateCell { var, op, right } => {
            emit_binary_compute(em, *op, ValueSource::Cell(*var), *right);
            em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
            let v = em.slot(*var);
            em.f.instruction(&Instruction::LocalGet(v));
            emit_expect_tag_ptr_kind(em, OBJ_VAR_CELL);
            em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
            em.f.instruction(&Instruction::I64Store(mem0(8, 3)));
        }
        Instr::RefSame { dst, left, right } => {
            let l = em.slot(*left);
            let r = em.slot(*right);
            em.f.instruction(&Instruction::LocalGet(l));
            em.f.instruction(&Instruction::I64Const(46));
            em.f.instruction(&Instruction::I64ShrU);
            em.f.instruction(&Instruction::I64Const(
                ((0x3FFF << 4) | TAG_EXTERNAL_CELL) as i64,
            ));
            em.f.instruction(&Instruction::I64Ne);
            em.f.instruction(&Instruction::LocalGet(r));
            em.f.instruction(&Instruction::I64Const(46));
            em.f.instruction(&Instruction::I64ShrU);
            em.f.instruction(&Instruction::I64Const(
                ((0x3FFF << 4) | TAG_EXTERNAL_CELL) as i64,
            ));
            em.f.instruction(&Instruction::I64Ne);
            em.f.instruction(&Instruction::I32Or);
            em.push_if(BlockType::Empty);
            em.emit_bail(BAILOUT_CELL_IDENTITY);
            em.pop_end();
            em.f.instruction(&Instruction::LocalGet(l));
            em.f.instruction(&Instruction::LocalGet(r));
            em.f.instruction(&Instruction::I64Eq);
            em.f.instruction(&Instruction::I64ExtendI32U);
            em.f.instruction(&Instruction::I64Const(
                (TAG_MASK | (TAG_BOOL << TAG_SHIFT)) as i64,
            ));
            em.f.instruction(&Instruction::I64Or);
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::SeqOpen { dst, source } => emit_seq_open(em, *dst, *source),
        Instr::SeqNext { dst, iterator } => emit_seq_next(em, *dst, *iterator),
        Instr::StringPredicate {
            dst,
            kind,
            needle,
            subject,
        } => {
            emit_intrinsic_call(em, *dst, *kind, &[*needle, *subject]);
        }
        Instr::Primitive { dst, kind, args } => {
            if let Intrinsic::FixedWidth(fw) = *kind
                && is_inline_fixed_width(fw)
            {
                emit_fixed_width_intrinsic(em, *dst, fw, args);
            } else {
                emit_intrinsic_call(em, *dst, *kind, args);
            }
        }
        Instr::HostIntrinsic { dst, kind, src } => {
            emit_intrinsic_call(em, *dst, *kind, &[*src]);
        }
        #[cfg(all(
            feature = "vm-plugins",
            feature = "native-regions",
            not(target_arch = "wasm32")
        ))]
        Instr::Plugin {
            dst,
            plugin,
            name,
            args,
            ..
        } => emit_hot_call(em, *dst, plugin, name, args),
        Instr::ListCb { dst, op, args } => emit_list_cb(em, *dst, *op, args),
        _ => em.emit_bail(BAILOUT_GUARD),
    }
}

pub(crate) fn emit_check_bail(em: &mut FnEmitter<'_, '_>) {
    em.f.instruction(&Instruction::GlobalGet(GL_BAILOUT_CODE));
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();
}

fn emit_intrinsic_call(em: &mut FnEmitter<'_, '_>, dst: usize, kind: Intrinsic, args: &[usize]) {
    let kidx = em
        .ctx
        .tables
        .intern_intrinsic(RegionIntrinsic::Intrinsic(kind));
    for (i, &arg) in args.iter().enumerate() {
        let s = em.slot(arg);
        em.f.instruction(&Instruction::I32Const(
            SCRATCH_ARGS_ADDR + i32::try_from(i * 8).expect("off"),
        ));
        em.f.instruction(&Instruction::LocalGet(s));
        em.f.instruction(&Instruction::I64Store(mem0(0, 3)));
    }
    em.f.instruction(&Instruction::I32Const(kidx));
    em.f.instruction(&Instruction::I32Const(
        i32::try_from(args.len()).expect("argc"),
    ));
    em.f.instruction(&Instruction::Call(IMP_PRIM_INTRINSIC));
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
    emit_check_bail(em);
}
