//! Lean `Flick.Bytecode.BInstr` rendering for `#981` optimized instructions.

use super::lean_cert_ir::{LeanIds, list};
use super::opcode::{ClosureSpecOp, Instr, Prepared, TryCallOp};

#[allow(clippy::too_many_lines)]
pub(super) fn opt_instr(ids: &mut LeanIds, image: &Prepared, instr: &Instr) -> Option<String> {
    let rendered = match instr {
        Instr::LoadPool {
            dst,
            pool_id,
            hit_pc,
        } => format!(".loadPool {dst} {pool_id} {hit_pc}"),
        Instr::ClosureSpec(op) => {
            let ClosureSpecOp {
                dst,
                base_code,
                spec_code,
                captures,
                guard_globals,
                kept_captures,
                hoisted,
                hit_pc,
            } = op.as_ref();
            let b_ir = image.ir_codes[*base_code];
            let s_ir = image.ir_codes[*spec_code];
            let guards = list(guard_globals.iter().map(|&(g, init)| {
                format!(
                    "({}, {})",
                    ids.name(&image.global_names[g]),
                    image.ir_codes[init]
                )
            }));
            let hoist_list = list(hoisted.iter().map(|&(src, fid)| {
                let fid_lean = ids.id(image.dictionary_fields[fid].as_str());
                format!("({src}, {fid_lean})")
            }));
            format!(
                ".closureSpec {dst} {b_ir} {s_ir} {} {guards} {} {hoist_list} {hit_pc}",
                list(captures),
                list(kept_captures),
            )
        }
        Instr::Move { dst, src } => format!(".move {dst} {src}"),
        Instr::Jump { target } => format!(".jump {target}"),
        Instr::GuardInlined { callee, miss_pc } => match callee {
            Some((fn_slot, expected_code)) => {
                let ir_c = image.ir_codes[*expected_code];
                format!(".guardInlined (some ({fn_slot}, {ir_c})) {miss_pc}")
            }
            None => format!(".guardInlined none {miss_pc}"),
        },
        Instr::UnpackOwned {
            object,
            reuse_dst,
            dsts,
            hit_pc,
        } => {
            let r_str = reuse_dst.map_or_else(|| "none".to_owned(), |r| format!("(some {r})"));
            let dst_list = list(dsts.iter().map(|&(f, d)| format!("({f}, {d})")));
            format!(".unpackOwned {object} {r_str} {dst_list} {hit_pc}")
        }
        Instr::PerformScalar { dst, op_id, arg } => {
            let prepared = &image.operations[*op_id];
            format!(
                ".performScalar {dst} {} {} {arg}",
                ids.id(prepared.effect.as_str()),
                ids.id(prepared.op.as_str()),
            )
        }
        Instr::PerformUnitMemo { dst, op_id, unit } => {
            let prepared = &image.operations[*op_id];
            format!(
                ".performUnitMemo {dst} {} {} {unit}",
                ids.id(prepared.effect.as_str()),
                ids.id(prepared.op.as_str()),
            )
        }
        Instr::TryCall(op) => {
            let TryCallOp {
                dst,
                body_code,
                callee_code,
                callee_captures,
                guard_globals,
                args,
                sel_code,
                sel_captures,
                hit_pc,
            } = op.as_ref();
            let b_ir = image.ir_codes[*body_code];
            let c_ir = image.ir_codes[*callee_code];
            let s_ir = image.ir_codes[*sel_code];
            let prepend_self = *callee_captures == Some(0);
            let guards = list(guard_globals.iter().map(|&(g, init)| {
                format!(
                    "({}, {})",
                    ids.name(&image.global_names[g]),
                    image.ir_codes[init]
                )
            }));
            format!(
                ".tryCall {dst} {b_ir} {c_ir} {prepend_self} {guards} {} {s_ir} {} {hit_pc}",
                list(args),
                list(sel_captures),
            )
        }
        _ => return None,
    };
    Some(rendered)
}
