//! Register-slot and relative-PC remapping for spliced bytecode templates (`#981`),
//! delegated to [`Instr::remap_slots_and_pcs`].

use super::opcode::Instr;

pub(super) fn remap_tpl_instr(instr: &Instr, m: &[usize], pc_offset: usize) -> Instr {
    instr.remap_slots_and_pcs(|s| m[s], |pc| pc + pc_offset)
}
