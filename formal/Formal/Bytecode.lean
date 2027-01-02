import Formal.Bytecode.Syntax
import Formal.Bytecode.Step
import Formal.Bytecode.Translate
import Formal.Bytecode.Run
import Formal.Bytecode.Sim.Correct
import Formal.Bytecode.Contract
import Formal.Bytecode.Opt.Sim
import Formal.Bytecode.Opt.SafePcs
import Formal.Bytecode.Opt.ClosedDict
import Formal.Bytecode.Opt.ClosureSpec
import Formal.Bytecode.Opt.ShortApply
import Formal.Bytecode.Opt.OwnedProj
import Formal.Bytecode.Opt.ScalarHandlers
import Formal.Bytecode.Opt.TryUnitArm
import Formal.Bytecode.Opt.DirectCall
import Formal.Bytecode.Opt.ScalarizeCall
import Formal.Bytecode.Opt.JoinCalls
import Formal.Bytecode.Opt.ListGet
import Formal.Bytecode.Opt.CompareOrdBranch
import Formal.Bytecode.Opt.CharCodeAt
import Formal.Bytecode.Opt.SeqNext
import Formal.Bytecode.Opt.AdtFuse
import Formal.Bytecode.Opt.HamtGet
import Formal.Bytecode.Opt.SwitchTag
import Formal.Bytecode.Opt.TaggedSumReturn
import Formal.Bytecode.Opt.Pipeline

/-!
# Tier 1 register bytecode

The Lean model of `flick-vm`'s tier 1 bytecode on the memory machine of
`Formal.MemoryMachine`: the instruction set with its fused instructions
(`Syntax`), its step relation (`Step`), the base translation from memory IR
programs (`Translate`), runs with their host-call traces (`Run`), and the proof
that the translation is correct (`Sim`, ending in `translate_correct`).
`Contract` joins it with the contracts of source functions.
-/
