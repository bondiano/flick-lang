import Formal.Bytecode.Sim.Take

/-!
# The context of one translated operation

`OpCtx` collects what holds when the running frames reach a `let`: they are
advanced past it, their locals line up under the tokens `T` the translation
used for the operation, and after it they await the binding `x` in slot `y`
under the tokens `T1` the translation continued with.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

structure OpCtx (p : Program) (bp : BProgram) (s b : State) (f g : Frame) (rest grest : List Frame)
    (T T1 : Tokens) (x : Local) (y : Nat) : Prop where
  out : Outside p bp s b
  mode : s.mode = .running
  mode' : b.mode = .running
  locals : LocalsRel T f.locals g.locals
  nodup : (T.map Prod.snd).Nodup
  /-- The code after the operation, once its operands are taken from `T`. -/
  code : (∀ z ∈ T1.map Prod.snd, z ∈ T.map Prod.snd) → (T1.map Prod.snd).Nodup →
    CodePart p bp ((x, y) :: T1) f g
  below : ∃ aw', DestRel f.dest g.dest aw' ∧ StackRel p bp aw' rest grest

variable {p : Program} {bp : BProgram}

/-- The frames after the operation's operands are taken await its binding. -/
theorem OpCtx.hole {s b : State} {f g : Frame} {rest grest : List Frame} {T T1 : Tokens}
    {x : Local} {y : Nat} (hc : OpCtx p bp s b f g rest grest T T1 x y) {f1 g1 : Frame}
    (hl : LocalsRel T1 f1.locals g1.locals) (hnd : (T1.map Prod.snd).Nodup)
    (hsub : ∀ z ∈ T1.map Prod.snd, z ∈ T.map Prod.snd) (hf : f1 = { f with locals := f1.locals })
    (hg : g1 = { g with locals := g1.locals }) :
    StackRel p bp (some (x, y)) (f1 :: rest) (g1 :: grest) := by
  obtain ⟨aw', hd, hrest⟩ := hc.below
  refine ⟨⟨T1, ?_, hl⟩, aw', ?_, hrest⟩
  · rw [hf, hg]; exact hc.code hsub hnd
  · rw [hf, hg]; exact hd

/-- Without operands taken, the frames themselves await the binding. -/
theorem OpCtx.hole_same {s b : State} {f g : Frame} {rest grest : List Frame} {T : Tokens}
    {x : Local} {y : Nat} (hc : OpCtx p bp s b f g rest grest T T x y) :
    StackRel p bp (some (x, y)) (f :: rest) (g :: grest) :=
  hc.hole hc.locals hc.nodup (fun _ h => h) rfl rfl

theorem takeToks_length {T : Tokens} :
    ∀ {ls : List Local} {ss : List Nat} {T' : Tokens}, takeToks T ls = .ok (ss, T') →
      ss.length = ls.length := by
  intro ls
  induction ls generalizing T with
  | nil => intro ss T' h; simp only [takeToks, Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
  | cons l ls ih =>
      intro ss T' h
      simp only [takeToks, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨⟨s, Ta⟩, _, ⟨ss', Tb⟩, hb, h⟩ := h
      simp only [Prod.mk.injEq] at h
      rw [← h.1]; simp [ih hb]

end Flick.Bytecode

namespace Flick.Bytecode

/-- Name the relation's pieces and make the bytecode state the memory state
with other frame-holding parts. -/
syntax "op_setup" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| op_setup) =>
    `(tactic| (
      have ho := hc.out
      have hm := hc.mode
      obtain ⟨FB, MB, CB, FIB, rfl⟩ := ho.parts
      have hm' := hc.mode'
      simp only at hm'
      subst hm'))

end Flick.Bytecode

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Relate the two machines' call pushes `pushCallFrame p S c vs d` and
`pushCallFrame bp.shell B c vs d'` in the goal and close it. -/
syntax "push_tac" "(" term ")" "(" term ")" "(" term ")" "(" term ")" "(" term ")" "(" term ")" :
  tactic
set_option hygiene false in
macro_rules
  | `(tactic| push_tac ($S) ($B) ($c) ($vs) ($d) ($d')) =>
    `(tactic| (
      have hp := pushCallFrame_rel htr (s := $S) (b := $B) (by parts_tac) hh
        (d := $d) (d' := $d') ⟨rfl, rfl⟩ $c $vs
      cases h1 : pushCallFrame p $S $c $vs $d <;> cases h2 : pushCallFrame bp.shell $B $c $vs $d' <;>
        simp only [h1, h2, OptRel, ActRel] at hp ⊢ <;> (try exact hp) <;> (try exact hp.elim)))

theorem takeFields_ok {T T1 : Tokens} {fields : List (Nat × Local)} {fs : List (Nat × Nat)}
    (h : takeFields T fields = .ok (fs, T1)) :
    ∃ ss, takeToks T (fields.map Prod.snd) = .ok (ss, T1) ∧ fs.map Prod.snd = ss ∧
      fs.map Prod.fst = fields.map Prod.fst := by
  simp only [takeFields, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨⟨ss, T2⟩, h1, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hlen := takeToks_length h1
  refine ⟨ss, h1, ?_, ?_⟩
  · rw [List.map_snd_zip]; simp [hlen]
  · rw [List.map_fst_zip]; simp [hlen]

end Flick.Bytecode

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem act_of_pair {p : Program} {bp : BProgram} {X Y : RuleName × State}
    (h : StateRel p bp X.2 Y.2) :
    ActRel p bp (match X with | (r, s) => .pure r s) (match Y with | (r, s) => .pure r s) := by
  obtain ⟨r, s⟩ := X
  obtain ⟨r', s'⟩ := Y
  exact h

end Flick.Bytecode

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem StackRel.with_vars {p : Program} {bp : BProgram} {aw : Option (Local × Nat)}
    {f g : Frame} {rest grest : List Frame} (h : StackRel p bp aw (f :: rest) (g :: grest))
    (vs : List VarId) :
    StackRel p bp aw ({ f with vars := vs } :: rest) ({ g with vars := vs } :: grest) := by
  obtain ⟨⟨T, ⟨_, hi, he, hcode⟩, hl⟩, aw', hd, hrest⟩ := h
  exact ⟨⟨T, ⟨rfl, hi, he, hcode⟩, hl⟩, aw', hd, hrest⟩

theorem StackRel.with_iters {p : Program} {bp : BProgram} {aw : Option (Local × Nat)}
    {f g : Frame} {rest grest : List Frame} (h : StackRel p bp aw (f :: rest) (g :: grest))
    (is : List IterId) :
    StackRel p bp aw ({ f with iters := is } :: rest) ({ g with iters := is } :: grest) := by
  obtain ⟨⟨T, ⟨hv, _, he, hcode⟩, hl⟩, aw', hd, hrest⟩ := h
  exact ⟨⟨T, ⟨hv, rfl, he, hcode⟩, hl⟩, aw', hd, hrest⟩

end Flick.Bytecode
