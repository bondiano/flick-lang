//! Disassembly formatting for `#981` preparation-optimized instructions.

use super::opcode::{Instr, Prepared};

pub(super) fn format_opt_instr(prepared: &Prepared, instr: &Instr) -> Option<String> {
    let text = match instr {
        Instr::LoadPool {
            dst,
            pool_id,
            hit_pc,
        } => format!("load_pool r{dst}, pool[{pool_id}], -> {hit_pc:04} ; [fused: closed-dict]"),
        Instr::ClosureSpec {
            dst,
            base_code,
            spec_code,
            captures,
            hoisted,
            ..
        } => {
            let caps = captures
                .iter()
                .map(|r| format!("r{r}"))
                .collect::<Vec<_>>()
                .join(", ");
            let hoist_desc = hoisted
                .iter()
                .map(|&(src, fid)| {
                    let fname = prepared
                        .dictionary_fields
                        .get(fid)
                        .map_or("?", String::as_str);
                    format!("{src}.{fname}")
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "closure_spec r{dst}, f{spec_code} (fallback f{base_code}), [{caps}], hoist=[{hoist_desc}] ; [fused: closure-spec]"
            )
        }
        Instr::Move { dst, src } => format!("move r{dst}, r{src} ; [fused: short-apply]"),
        Instr::Jump { target } => format!("jump -> {target:04}"),
        Instr::GuardInlined { callee, miss_pc } => match callee {
            Some((fn_slot, expected_code)) => format!(
                "guard_inlined r{fn_slot} == f{expected_code}, miss -> {miss_pc:04} ; [fused: short-apply]"
            ),
            None => format!("guard_inlined call, miss -> {miss_pc:04} ; [fused: short-apply]"),
        },
        Instr::UnpackOwned {
            object,
            reuse_dst,
            dsts,
            hit_pc,
        } => {
            let fields_str = dsts
                .iter()
                .map(|&(f, d)| format!("{f}->r{d}"))
                .collect::<Vec<_>>()
                .join(", ");
            let reuse_str = reuse_dst.map_or_else(String::new, |r| format!(", reuse=r{r}"));
            format!(
                "unpack_owned r{object}, [{fields_str}]{reuse_str}, -> {hit_pc:04} ; [fused: owned-proj]"
            )
        }
        Instr::PerformScalar { dst, op_id, arg } => {
            let op_desc = prepared.operations.get(*op_id).map_or_else(
                || format!("op#{op_id}"),
                |o| format!("{}.{}", o.effect, o.op),
            );
            format!("perform_scalar r{dst}, {op_desc}(r{arg}) ; [fused: scalar-handler]")
        }
        _ => return None,
    };
    Some(text)
}
