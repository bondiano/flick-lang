//! The instructions whose code is the same for every kind of operand.

#![cfg(feature = "wasm-region-emit")]

use flick_core::ir::memory::Intrinsic;
use wasm_encoder::Instruction;

use super::emit_calls::FnEmitter;
use super::emit_ops_arith::{emit_binary_compute_into, emit_load_immediate};
use super::emit_ops_bits::emit_int_bit_into;
use super::emit_ops_cmp::{emit_compare_branch, emit_neg_or_not};
use super::emit_ops_conv::{emit_fixed_width_intrinsic, is_inline_fixed_width};
use super::emit_ops_ord::emit_compare_ord_branch;
use super::emit_ops_switch::emit_switch_tag;
#[cfg(all(
    feature = "vm-plugins",
    feature = "native-regions",
    not(target_arch = "wasm32")
))]
use super::hot::emit_call as emit_hot_call;
use super::layout::BAILOUT_GUARD;
use crate::opcode::{Immediate, Instr, ValueSource};

pub(crate) fn emit_op_instr(em: &mut FnEmitter<'_, '_>, instr: &Instr) {
    match instr {
        Instr::Literal { dst, value } => {
            if em.ctx.facts.is_unboxed_i64(em.code, *dst)
                && let Immediate::Int64(v) = *value
            {
                em.f.instruction(&Instruction::I64Const(v));
            } else {
                emit_load_immediate(em, *value);
            }
            set_slot(em, *dst);
        }
        Instr::Move { src, dst } => {
            em.f.instruction(&Instruction::LocalGet(em.slot(*src)));
            set_slot(em, *dst);
        }
        // the way after these does the same
        Instr::LoadPool { .. } | Instr::UnpackOwned { .. } => {}
        Instr::Binary {
            dst,
            op,
            left,
            right,
        } => {
            let unboxed = em.ctx.facts.is_unboxed_i64(em.code, *dst);
            let [left, right] = [left, right].map(|slot| ValueSource::Slot(*slot));
            emit_binary_compute_into(em, *op, left, right, unboxed);
            set_slot(em, *dst);
        }
        Instr::Compute {
            dst,
            op,
            left,
            right,
        } => {
            let unboxed = em.ctx.facts.is_unboxed_i64(em.code, *dst);
            emit_binary_compute_into(em, *op, *left, *right, unboxed);
            set_slot(em, *dst);
        }
        Instr::IntBit {
            dst,
            op,
            left,
            right,
        } => {
            let unboxed = em.ctx.facts.is_unboxed_i64(em.code, *dst);
            emit_int_bit_into(em, *op, *left, *right, unboxed);
            set_slot(em, *dst);
        }
        Instr::CompareBranch {
            op,
            left,
            right,
            then_pc,
            else_pc,
        } => emit_compare_branch(em, *op, *left, *right, *then_pc, *else_pc),
        Instr::CompareOrdBranch {
            left,
            right,
            lt_pc,
            eq_pc,
            gt_pc,
        } => emit_compare_ord_branch(em, *left, *right, *lt_pc, *eq_pc, *gt_pc),
        Instr::SwitchTag(op) => emit_switch_tag(em, op),
        Instr::Not { .. } | Instr::Neg { .. } => emit_neg_or_not(em, instr),
        Instr::Primitive {
            dst,
            kind: Intrinsic::FixedWidth(fw),
            args,
        } if is_inline_fixed_width(*fw) => emit_fixed_width_intrinsic(em, *dst, *fw, args),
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
        _ => em.emit_bail(BAILOUT_GUARD),
    }
}

fn set_slot(em: &mut FnEmitter<'_, '_>, slot: usize) {
    em.f.instruction(&Instruction::LocalSet(em.slot(slot)));
}
