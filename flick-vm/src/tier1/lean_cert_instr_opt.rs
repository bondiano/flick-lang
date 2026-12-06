//! Lean `Flick.Bytecode.BInstr` rendering for `#981` optimized instructions.

use super::lean_cert_ir::LeanIds;
use super::opcode::{Instr, Prepared};

pub(super) fn opt_instr(_ids: &mut LeanIds, _image: &Prepared, instr: &Instr) -> Option<String> {
    let rendered = match instr {
        Instr::LoadPool {
            dst,
            pool_id,
            hit_pc,
        } => format!(".loadPool {dst} {pool_id} {hit_pc}"),
        _ => return None,
    };
    Some(rendered)
}
