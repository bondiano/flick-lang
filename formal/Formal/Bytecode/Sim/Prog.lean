import Formal.Bytecode.Sim.Rel

/-!
# What a successful translation says about functions and globals

`translate p = .ok bp` gives every function of `p` a prepared function under
the same code identity and keeps the globals, so the memory program and the
image's program form `bp.shell` find the same functions and globals; a
function's parameters become slots `0 … n-1` and its code starts with the
translation of its body.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem transFunctions_find {p : Program} :
    ∀ {fs : List (CodeId × Function)} {site : Nat} {bfs : List (CodeId × BFunction)},
      transFunctions p fs site = .ok bfs → ∀ c,
        match (fs.find? fun q => q.1 == c).map Prod.snd,
            (bfs.find? fun q => q.1 == c).map Prod.snd with
        | none, none => True
        | some fn, some bf => ∃ site site', transFunction p fn site = .ok (bf, site')
        | _, _ => False
  | [], _, bfs, h, c => by
      simp only [transFunctions, Except.ok.injEq] at h; subst h; simp
  | (c0, fn) :: fs, site, bfs, h, c => by
      simp only [transFunctions, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨⟨bf, site1⟩, hf, bfs', hrest, rfl⟩ := h
      by_cases hc : c0 = c
      · subst hc; simp only [List.find?_cons, beq_self_eq_true, Option.map_some]
        exact ⟨site, site1, hf⟩
      · have hb : (c0 == c) = false := by simp [hc]
        simp only [List.find?_cons, hb]
        exact transFunctions_find hrest c

theorem translate_getFunction {p : Program} {bp : BProgram} (h : translate p = .ok bp)
    (c : CodeId) :
    match p.getFunction c, bp.getFunction c with
    | none, none => True
    | some fn, some bf => ∃ site site', transFunction p fn site = .ok (bf, site')
    | _, _ => False := by
  simp only [translate, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨bfs, hfs, rfl⟩ := h
  exact transFunctions_find hfs c

theorem translate_globals {p : Program} {bp : BProgram} (h : translate p = .ok bp) :
    bp.globals = p.globals := by
  simp only [translate, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨bfs, _, rfl⟩ := h
  rfl

theorem shell_getFunction (bp : BProgram) (c : CodeId) :
    bp.shell.getFunction c =
      (bp.getFunction c).map fun bf => { params := List.range bf.params, body := default } := by
  simp only [BProgram.shell, Program.getFunction, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨c0, f0⟩ := hd
      by_cases hc : c0 = c
      · subst hc; simp
      · have hb : (c0 == c) = false := by simp [hc]
        simp only [List.map_cons, List.find?_cons, hb]
        exact ih

theorem shell_getGlobal {p : Program} {bp : BProgram} (h : translate p = .ok bp) (n : Nat) :
    bp.shell.getGlobal n = p.getGlobal n := by
  simp only [BProgram.shell, Program.getGlobal, translate_globals h]

theorem nodupB_iff {xs : List Nat} : nodupB xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [nodupB]
  | cons x xs ih => simp [nodupB, ih]

/-- A prepared function: its parameter slots and its code at the body. -/
theorem transFunction_ok {p : Program} {fn : Function} {site site' : Nat} {bf : BFunction}
    (h : transFunction p fn site = .ok (bf, site')) :
    fn.params.Nodup ∧ bf.params = fn.params.length ∧
      CodeAt p bf.code 0 fn.body.instrs fn.body.exit
        (fn.params.zip (List.range fn.params.length)) fn.params.length site := by
  unfold transFunction at h
  split at h
  · rename_i hnd
    simp only [bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨⟨code, slots, s2⟩, hb, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨nodupB_iff.mp hnd, rfl, code, slots, s2, ?_, List.prefix_refl _⟩
    rw [Block.eta]; exact hb
  · simp at h

theorem fresh_params {params : List Local} :
    Fresh (params.zip (List.range params.length)) params.length := by
  have hmap : (params.zip (List.range params.length)).map Prod.snd = List.range params.length := by
    rw [List.map_snd_zip]; simp
  refine ⟨by rw [hmap]; exact List.nodup_range, ?_⟩
  intro s hs; rw [hmap] at hs; exact List.mem_range.mp hs

end Flick.Bytecode
