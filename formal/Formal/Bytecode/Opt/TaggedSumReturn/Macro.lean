import Formal.Bytecode.Opt.TaggedSumReturn.MacroNone

/-!
# Entry Macro-Step Dispatcher for 2-Tag Sum Multi-Register Returns (`#2117`)

Dispatches `taggedSumReturn_entry_macro` across the three cases proved in
`MacroTrue` (true payload arm), `MacroFalse` (false payload arm), and
`MacroNone` (0-arity no-payload arm).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem taggedSumReturn_entry_macro {bp : BProgram}
    {vT : LitVal} {vF : Option LitVal}
    (hcan : canTaggedSumReturn bp = true)
    (hpay : firstTaggedSumPayloads bp = some (vT, vF))
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : TaggedSumCand}
    (hs : StateSafe (BadTaggedSum bp vT vF) s)
    (hrest_s : FramesSafe (BadTaggedSum bp vT vF) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hmatch : taggedSumMatch bp vT vF bf = some cand) :
    MacroCase bp (optimizeTaggedSumReturn bp)
      (fun x y => x = y ∧ StateSafe (BadTaggedSum bp vT vF) x) s s := by
  cases hdst : cand.dst with
  | some d =>
      cases hsel : cand.sel with
      | true =>
          exact taggedSumReturn_entry_macro_true hcan hpay hs hrest_s hnt hm hfr hpc hfn
            hmatch hdst hsel
      | false =>
          exact taggedSumReturn_entry_macro_false hcan hpay hs hrest_s hnt hm hfr hpc hfn
            hmatch hdst hsel
  | none =>
      exact taggedSumReturn_entry_macro_none hcan hpay hs hrest_s hnt hm hfr hpc hfn hmatch hdst

end Flick.Bytecode
