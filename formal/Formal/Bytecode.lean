import Formal.Bytecode.Syntax
import Formal.Bytecode.Step
import Formal.Bytecode.Translate
import Formal.Bytecode.Run

/-!
# Tier 1 register bytecode

The Lean model of `flick-vm`'s tier 1 bytecode on the memory machine of
`Formal.MemoryMachine`: the instruction set with its fused instructions
(`Syntax`) and its step relation (`Step`).
-/
