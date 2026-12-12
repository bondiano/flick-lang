//! Lean-modeled `engine::Instr` sample list derived from [`ALL_KINDS`].

use super::opcode::Instr;
use super::opcode_meta::ALL_KINDS;

/// One sample instruction for every [`InstrKind`] modeled in Lean's `BInstr`.
pub(super) fn samples() -> Vec<Instr> {
    ALL_KINDS
        .iter()
        .copied()
        .filter(|kind| kind.meta().lean_ctor.is_some())
        .map(|kind| kind.sample(0))
        .collect()
}
