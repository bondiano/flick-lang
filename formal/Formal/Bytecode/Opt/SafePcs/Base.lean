import Formal.Bytecode.Opt.Sim

/-!
# Interior-PC Exclusion Predicates and Base Helpers (#981)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

def FrameSafe (Bad : CodeId → Nat → Prop) (f : Frame) : Prop :=
  ∀ c pc, f.pc = some (c, pc) → ¬ Bad c pc

def FramesSafe (Bad : CodeId → Nat → Prop) (fs : List Frame) : Prop :=
  ∀ f ∈ fs, FrameSafe Bad f

def ContSafe (Bad : CodeId → Nat → Prop) : ContState → Prop
  | .live fs _ _ => FramesSafe Bad fs
  | .consumed | .discontinued => True

def ModeSafe (Bad : CodeId → Nat → Prop) : Mode → Prop
  | .discarding fs _ _ => FramesSafe Bad fs
  | .closing _ _ _ (.continueDiscard _ fs _ _) => FramesSafe Bad fs
  | _ => True

/-- Global invariant: no frame anywhere in `s` rests at a `Bad` PC. -/
structure StateSafe (Bad : CodeId → Nat → Prop) (s : State) : Prop where
  frames : FramesSafe Bad s.frames
  mode : ModeSafe Bad s.mode
  conts : ∀ p ∈ s.continuations, ContSafe Bad p.2
  fibers : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames

/-- Safety predicate on a single-step `StepAction`. -/
def ActionSafe (Bad : CodeId → Nat → Prop) : StepAction → Prop
  | .stuck => True
  | .pure _ s' => StateSafe Bad s'
  | .host _ _ k => ∀ resp w, StateSafe Bad (k resp w)

theorem actionSafe_stuck {Bad : CodeId → Nat → Prop} : ActionSafe Bad .stuck := trivial

theorem actionSafe_pure {Bad : CodeId → Nat → Prop} {ev : RuleName} {s' : State}
    (h : StateSafe Bad s') : ActionSafe Bad (.pure ev s') := h

theorem actionSafe_host {Bad : CodeId → Nat → Prop} {call w}
    {k : HostResp → HostWorld → State} (h : ∀ resp w', StateSafe Bad (k resp w')) :
    ActionSafe Bad (.host call w k) := h

theorem StateSafe.with_fuel {Bad : CodeId → Nat → Prop} {s : State} (f : Nat) (hs : StateSafe Bad s) :
    StateSafe Bad { s with fuel := f } :=
  ⟨hs.frames, hs.mode, hs.conts, hs.fibers⟩

theorem enterFrame_safe_at {Bad : CodeId → Nat → Prop}
    {prog : Program} (hbc : prog.bytecode = true)
    (code : CodeId) (h0 : ¬ Bad code 0) (fn : Function) (locals : List (Local × Val))
    (dest : Dest) (ev : Option OwnerId) :
    FrameSafe Bad (prog.enterFrame code fn locals dest ev) := by
  intro c pc hpc
  simp [Program.enterFrame, hbc] at hpc
  obtain ⟨rfl, rfl⟩ := hpc
  exact h0

theorem enterFrame_safe {Bad : CodeId → Nat → Prop} (h0 : ∀ c, ¬ Bad c 0)
    {prog : Program} (hbc : prog.bytecode = true)
    (code : CodeId) (fn : Function) (locals : List (Local × Val))
    (dest : Dest) (ev : Option OwnerId) :
    FrameSafe Bad (prog.enterFrame code fn locals dest ev) :=
  enterFrame_safe_at hbc code (h0 code) fn locals dest ev

theorem pushCallFrame_safe_in {Bad : CodeId → Nat → Prop}
    {prog : Program} (h0 : ∀ c, (prog.getFunction c).isSome = true → ¬ Bad c 0)
    (hbc : prog.bytecode = true)
    {s s' : State} {code : CodeId} {args : List Val} {dest : Dest}
    (hp : pushCallFrame prog s code args dest = some s')
    (hfs : FramesSafe Bad s.frames)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    StateSafe Bad s' := by
  unfold pushCallFrame at hp
  cases hfn : prog.getFunction code with
  | none => rw [hfn] at hp; nomatch hp
  | some fn =>
      rw [hfn] at hp; dsimp only at hp
      cases hc : (fn.params.length != args.length) with
      | true => rw [hc] at hp; nomatch hp
      | false =>
          rw [hc] at hp; simp at hp; subst hp
          refine ⟨?_, trivial, hcs, hfbs⟩
          intro g hg; simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · exact enterFrame_safe_at hbc code (h0 code (by rw [hfn]; rfl)) fn _ _ _
          · exact hfs g hg

theorem pushCallFrame_safe {Bad : CodeId → Nat → Prop} (h0 : ∀ c, ¬ Bad c 0)
    {prog : Program} (hbc : prog.bytecode = true)
    {s s' : State} {code : CodeId} {args : List Val} {dest : Dest}
    (hp : pushCallFrame prog s code args dest = some s')
    (hfs : FramesSafe Bad s.frames)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    StateSafe Bad s' :=
  pushCallFrame_safe_in (fun c _ => h0 c) hbc hp hfs hcs hfbs

theorem retargetHandle_safe {Bad : CodeId → Nat → Prop} (b : Local) :
    ∀ {fs : List Frame}, FramesSafe Bad fs → FramesSafe Bad (retargetHandle b fs) := by
  intro fs
  induction fs with
  | nil => exact fun _ _ h => nomatch h
  | cons f0 rest ih =>
      intro hfs
      cases rest with
      | nil =>
          dsimp only [retargetHandle]
          cases f0.dest <;> (
            dsimp only
            intro g hg; simp only [List.mem_singleton] at hg; subst g
            intro c pc hpc; exact hfs f0 List.mem_cons_self c pc hpc)
      | cons f2 rest2 =>
          intro g hg; simp only [retargetHandle, List.mem_cons] at hg
          rcases hg with rfl | hg
          · exact hfs g List.mem_cons_self
          · exact ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx)) g hg

theorem deliverToFrame_safe {Bad : CodeId → Nat → Prop} (s : State)
    (b : Option Local) (v : Val)
    (hfs : FramesSafe Bad s.frames)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    StateSafe Bad (deliverToFrame s b v) := by
  unfold deliverToFrame
  cases b with
  | none =>
      cases hfr : s.frames <;> (dsimp only; exact ⟨hfr ▸ hfs, trivial, hcs, hfbs⟩)
  | some loc =>
      cases hfr : s.frames with
      | nil => dsimp only; exact ⟨hfr ▸ hfs, trivial, hcs, hfbs⟩
      | cons top rest =>
          dsimp only
          refine ⟨?_, trivial, hcs, hfbs⟩
          intro g hg; simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · intro c pc hpc; exact hfs top (hfr ▸ List.mem_cons_self) c pc hpc
          · exact hfs g (hfr ▸ List.mem_cons_of_mem _ hg)

theorem cont_lookup_safe {Bad : CodeId → Nat → Prop} {s : State} {cid : ContId}
    {cst : ContState} (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hget : s.getCont cid = some cst) : ContSafe Bad cst := by
  unfold State.getCont at hget
  cases hf : s.continuations.find? (fun p => p.1 == cid) with
  | none => rw [hf] at hget; nomatch hget
  | some p =>
      rw [hf] at hget; injection hget with hEq; subst hEq
      exact hcs p (List.mem_of_find?_eq_some hf)

theorem setCont_safe {Bad : CodeId → Nat → Prop} {s : State} {cid : ContId}
    {cst : ContState} (hcst : ContSafe Bad cst)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2) :
    ∀ p ∈ (s.setCont cid cst).continuations, ContSafe Bad p.2 := by
  intro p hp; simp only [State.setCont, List.mem_cons, List.mem_filter] at hp
  rcases hp with rfl | ⟨hp, _⟩
  · exact hcst
  · exact hcs p hp

theorem start_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} (h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ Bad c 0)
    {s b : State} {code : CodeId} {args : List Val}
    (hb : start bp.shell s code args = some b) : StateSafe Bad b := by
  unfold start at hb
  exact pushCallFrame_safe_in h0 rfl hb
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)

theorem start_safe {Bad : CodeId → Nat → Prop} (h0 : ∀ c, ¬ Bad c 0)
    {bp : BProgram} {s b : State} {code : CodeId} {args : List Val}
    (hb : start bp.shell s code args = some b) : StateSafe Bad b :=
  start_safe_in (fun c _ => h0 c) hb

theorem applyClosureVal_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} (h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ Bad c 0)
    (s : State) (fnVal argVal : Val)
    (dest : Dest) (hfs : FramesSafe Bad s.frames)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    StateSafe Bad (applyClosureVal bp.shell s fnVal argVal dest).2 := by
  cases fnVal with
  | cont cid =>
      dsimp only [applyClosureVal]
      cases hget : s.getCont cid with
      | none => exact ⟨hfs, trivial, hcs, hfbs⟩
      | some cst =>
          have hcst := cont_lookup_safe hcs hget
          cases cst with
          | consumed | discontinued => exact ⟨hfs, trivial, hcs, hfbs⟩
          | live capFrames _ capBind =>
              dsimp only
              cases dest with
              | bind b =>
                  cases capFrames with
                  | nil =>
                      dsimp only [retargetHandle]
                      exact ⟨hfs, trivial, setCont_safe trivial hcs, hfbs⟩
                  | cons top rest =>
                      dsimp only
                      refine ⟨?_, trivial, setCont_safe trivial hcs, hfbs⟩
                      have hrestored : FramesSafe Bad (top.setLocal capBind argVal :: rest) := by
                        intro g hg; simp only [List.mem_cons] at hg
                        rcases hg with rfl | hg
                        · exact hcst top List.mem_cons_self
                        · exact hcst g (List.mem_cons_of_mem _ hg)
                      intro g hg; rw [List.mem_append] at hg
                      rcases hg with hg | hg
                      · exact retargetHandle_safe b hrestored g hg
                      · exact hfs g hg
              | _ => exact ⟨hfs, trivial, hcs, hfbs⟩
  | obj cid =>
      dsimp only [applyClosureVal]
      cases s.heap.get cid with
      | none => exact ⟨hfs, trivial, hcs, hfbs⟩
      | some e =>
          rcases e with ⟨_, obj⟩
          cases obj with
          | closure code _ =>
              dsimp only
              cases hp : pushCallFrame bp.shell s code [_, argVal] dest with
              | some s' => exact pushCallFrame_safe_in h0 rfl hp hfs hcs hfbs
              | none => exact ⟨hfs, trivial, hcs, hfbs⟩
          | _ => exact ⟨hfs, trivial, hcs, hfbs⟩
  | _ => exact ⟨hfs, trivial, hcs, hfbs⟩

theorem applyClosureVal_safe {Bad : CodeId → Nat → Prop} (h0 : ∀ c, ¬ Bad c 0)
    {bp : BProgram} (s : State) (fnVal argVal : Val)
    (dest : Dest) (hfs : FramesSafe Bad s.frames)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    StateSafe Bad (applyClosureVal bp.shell s fnVal argVal dest).2 :=
  applyClosureVal_safe_in (fun c _ => h0 c) s fnVal argVal dest hfs hcs hfbs

theorem awaitTaskVal_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} (h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ Bad c 0)
    (s : State) (tVal : Val) (dest : Dest)
    (hfs : FramesSafe Bad s.frames)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    StateSafe Bad (awaitTaskVal bp.shell s tVal dest).2 := by
  cases tVal with
  | obj cid =>
      dsimp only [awaitTaskVal]
      cases s.heap.get cid with
      | none => exact ⟨hfs, trivial, hcs, hfbs⟩
      | some e =>
          rcases e with ⟨_, obj⟩
          cases obj with
          | task code _ =>
              dsimp only
              cases hp : pushCallFrame bp.shell s code [_, .unit] dest with
              | some s' => exact pushCallFrame_safe_in h0 rfl hp hfs hcs hfbs
              | none => exact ⟨hfs, trivial, hcs, hfbs⟩
          | _ => exact ⟨hfs, trivial, hcs, hfbs⟩
  | _ => exact ⟨hfs, trivial, hcs, hfbs⟩

theorem awaitTaskVal_safe {Bad : CodeId → Nat → Prop} (h0 : ∀ c, ¬ Bad c 0)
    {bp : BProgram} (s : State) (tVal : Val) (dest : Dest)
    (hfs : FramesSafe Bad s.frames)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    StateSafe Bad (awaitTaskVal bp.shell s tVal dest).2 :=
  awaitTaskVal_safe_in (fun c _ => h0 c) s tVal dest hfs hcs hfbs

theorem stepReturn_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} (h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ Bad c 0)
    (s : State) (dest : Dest) (val : Val)
    (hfs : FramesSafe Bad s.frames)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    StateSafe Bad (stepReturn bp.shell s dest val).2 := by
  cases dest with
  | top | bindMulti _ | closeScope _ _ _ | layerRun _ _ _ =>
      dsimp only [stepReturn]; exact ⟨hfs, trivial, hcs, hfbs⟩
  | bind b | initGlobal _ b | catch_ _ b | catchDefect _ b | captureExit b
  | restoreOwner _ b | restoreEvidence _ b | fnBoundary b | genStrict _ b
  | lazyComplete _ b =>
      dsimp only [stepReturn]; exact deliverToFrame_safe _ _ _ hfs hcs hfbs
  | handle actId b =>
      dsimp only [stepReturn]
      cases s.getAct actId with
      | none => exact deliverToFrame_safe _ (some b) val hfs hcs hfbs
      | some act =>
          dsimp only
          cases act.retFn with
          | none => exact deliverToFrame_safe _ (some b) val hfs hcs hfbs
          | some retFn => exact applyClosureVal_safe_in h0 _ retFn val (.bind b) hfs hcs hfbs
  | discontinue contId b =>
      dsimp only [stepReturn]
      cases hget : s.getCont contId with
      | some cst =>
          have hc := cont_lookup_safe hcs hget
          cases cst with
          | live _ _ _ => exact ⟨hfs, hc, setCont_safe trivial hcs, hfbs⟩
          | _ => exact deliverToFrame_safe _ (some b) val hfs hcs hfbs
      | none => exact deliverToFrame_safe _ (some b) val hfs hcs hfbs
  | loop_ id code savedArgs b =>
      dsimp only [stepReturn]
      cases hp : pushCallFrame bp.shell _ code savedArgs (.loop_ id code savedArgs b) with
      | some s' => exact pushCallFrame_safe_in h0 rfl hp hfs hcs hfbs
      | none => exact ⟨hfs, trivial, hcs, hfbs⟩
  | modifyCell _ b =>
      dsimp only [stepReturn]
      repeat' (first | exact deliverToFrame_safe _ (some b) _ hfs hcs hfbs
                     | exact ⟨hfs, trivial, hcs, hfbs⟩ | split)

theorem stepReturn_safe {Bad : CodeId → Nat → Prop} (h0 : ∀ c, ¬ Bad c 0)
    {bp : BProgram} (s : State) (dest : Dest) (val : Val)
    (hfs : FramesSafe Bad s.frames)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    StateSafe Bad (stepReturn bp.shell s dest val).2 :=
  stepReturn_safe_in (fun c _ => h0 c) s dest val hfs hcs hfbs

theorem splitAtDest_safe {Bad : CodeId → Nat → Prop} {α : Type} {sel : Dest → Option α} :
    ∀ {xs above : List Frame} {t : Frame} {a : α} {below : List Frame},
      splitAtDest sel xs = some (above, t, a, below) →
      FramesSafe Bad xs →
      FramesSafe Bad (above ++ [t]) ∧ FramesSafe Bad below := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ h _; nomatch h
  | cons x0 xs ih =>
      intro above t a below h hxs
      unfold splitAtDest at h
      cases hsel : sel x0.dest with
      | some a0 =>
          rw [hsel] at h; injection h with hEq
          rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
          rcases Prod.mk.inj hEq2 with ⟨rfl, hEq3⟩
          rcases Prod.mk.inj hEq3 with ⟨_, rfl⟩
          exact ⟨fun g hg => by simp at hg; subst g; exact hxs x0 List.mem_cons_self,
                 fun g hg => hxs g (List.mem_cons_of_mem _ hg)⟩
      | none =>
          rw [hsel] at h
          cases hs2 : splitAtDest sel xs with
          | none => rw [hs2] at h; nomatch h
          | some r =>
              rw [hs2] at h; simp only [Option.map_some, Option.some.injEq] at h
              rcases Prod.mk.inj h with ⟨rfl, hEq2⟩
              rcases Prod.mk.inj hEq2 with ⟨rfl, hEq3⟩
              rcases Prod.mk.inj hEq3 with ⟨_, rfl⟩
              obtain ⟨ha, hb0⟩ := ih hs2 (fun g hg => hxs g (List.mem_cons_of_mem _ hg))
              refine ⟨?_, hb0⟩
              intro g hg; simp only [List.cons_append, List.mem_cons] at hg
              rcases hg with rfl | hg
              · exact hxs g List.mem_cons_self
              · exact ha g hg

theorem findHandlerFrame_safe {Bad : CodeId → Nat → Prop} {s : State} {eff op : Nat} :
    ∀ {acc fs above below : List Frame} {hFrame : Frame} {act : Activation} {iop : InstalledOp},
      FramesSafe Bad acc → FramesSafe Bad fs →
      findHandlerFrame s eff op acc fs = some (above, hFrame, below, act, iop) →
      FramesSafe Bad (above ++ [hFrame]) ∧ FramesSafe Bad below := by
  intro acc fs
  induction fs generalizing acc with
  | nil => intro _ _ _ _ _ _ _ hf; nomatch hf
  | cons f rest ih =>
      intro above below hFrame act iop hacc hfs hf
      simp only [findHandlerFrame] at hf
      have hf_s := hfs f List.mem_cons_self
      have hrest_s : FramesSafe Bad rest := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
      have hacc' : FramesSafe Bad (acc ++ [f]) := by
        intro g hg; rw [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact hacc g hg
        · exact hf_s
      cases hdest : f.dest with
      | handle aid _ =>
          rw [hdest] at hf; dsimp only at hf
          cases hact : s.getAct aid with
          | none => rw [hact] at hf; exact ih hacc' hrest_s hf
          | some a =>
              rw [hact] at hf; dsimp only at hf
              cases hop : a.ops.find? (fun o => o.effect == eff && o.name == op) with
              | none => rw [hop] at hf; exact ih hacc' hrest_s hf
              | some _ =>
                  rw [hop] at hf; injection hf with hEq
                  rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
                  rcases Prod.mk.inj hEq2 with ⟨rfl, hEq3⟩
                  rcases Prod.mk.inj hEq3 with ⟨rfl, _⟩
                  exact ⟨hacc', hrest_s⟩
      | _ => rw [hdest] at hf; exact ih hacc' hrest_s hf

theorem takeLocals_pc : ∀ {f0 f1 : Frame} {ls : List Local} {vs : List Val},
    takeLocals f0 ls = some (vs, f1) → f1.pc = f0.pc := by
  intro f0 f1 ls
  induction ls generalizing f0 f1 with
  | nil => intro vs h; simp [takeLocals] at h; obtain ⟨_, rfl⟩ := h; rfl
  | cons l ls ih =>
      intro vs h; simp only [takeLocals] at h
      cases ht : f0.takeLocal l with
      | none => rw [ht] at h; nomatch h
      | some pv =>
          rw [ht] at h; dsimp only at h
          cases ht2 : takeLocals pv.2 ls with
          | none => rw [ht2] at h; nomatch h
          | some pvs =>
              rw [ht2] at h; simp only [Option.some.injEq] at h
              obtain ⟨_, rfl⟩ := Prod.mk.inj h
              have hpc0 : pv.2.pc = f0.pc := by
                unfold Frame.takeLocal at ht
                cases hfnd : f0.locals.find? (fun p => p.1 == l) with
                | none => rw [hfnd] at ht; nomatch ht
                | some kv =>
                    rw [hfnd] at ht; simp only [Option.some.injEq] at ht
                    rw [← (Prod.mk.inj ht).2]
              exact (ih ht2).trans hpc0

theorem takeLocal_pc {f0 f1 : Frame} {l : Local} {v : Val}
    (ht : f0.takeLocal l = some (v, f1)) : f1.pc = f0.pc :=
  takeLocals_pc (f0 := f0) (f1 := f1) (ls := [l]) (vs := [v]) (by simp [takeLocals, ht])

end Flick.Bytecode
