//! Disassembly formatting for `#981` preparation-optimized instructions.

use super::opcode::{Instr, Prepared};

pub(super) fn format_opt_instr(_prepared: &Prepared, instr: &Instr) -> Option<String> {
    let text = match instr {
        Instr::LoadPool {
            dst,
            pool_id,
            hit_pc,
        } => format!("load_pool r{dst}, pool[{pool_id}], -> {hit_pc:04} ; [fused: closed-dict]"),
        _ => return None,
    };
    Some(text)
}
