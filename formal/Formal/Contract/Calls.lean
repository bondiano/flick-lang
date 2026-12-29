import Formal.Contract.Branch

/-!
# Calls of functions with a contract

`Known.Of P K`: what the checker knows is so of the program, and each contract it may use is met.
`callWith_sound` is the rule for a call under that assumption: the arguments are of the parameters'
types, each `require` is shown true of them, so the body has a value of the result's type of
which each `ensure` is true. Nothing else is known of it.

An argument of a contract is an `Int`. A body has shown that for each number it computes; a
clause computes over the integers, so there the call takes one more range certificate for each
number it passes (`takeRanges`). Without them a clause could use a contract where the program
never can, and conclude anything.
-/

namespace Flick.Contract

open Flick.Omega Flick.FixedWidth Paths

/-- What the checker knows is so of the program. -/
structure Known.Of (ρ : Rules) (P : Program) (K : Known) : Prop where
  rules : ρ.Sound
  data : ∀ d, K.data d = P.decl? d
  defs : ∀ d, K.defs d = P.def? d
  contracted : ∀ f, K.contracted f = false → P.fn? f = none
  spec : ∀ f g, K.spec f = some g → ∃ G, P.fn? f = some G ∧ G.toSpec = g ∧ MeetsWith ρ P G

variable {ρ : Rules} {P : Program} {W V : World} {st : State} {k : Kind} {K : Known} {ev : Eval}

/-! ## The types of a contract -/

mutual
/-- A value of the shape of the type is one of the type. -/
theorem Den.hasTy (hdata : ∀ d, K.data d = P.decl? d) (hk : k.ranged = true) : (v : Sym) →
    (u : Val) → (t : Ty) → Den P W k v u → v.fits K.data t = true → HasTy P u t
  | _, _, .rigid _, _, _ => hasTy_any
  | _, _, .fn .., _, _ => hasTy_fn
  | _, _, .refused, _, _ => hasTy_refused
  | .int _, .int _, .int, h, _ => by simp only [Den] at h; simp only [HasTy]; exact h.2.2 hk
  | .bool _, .bool _, .bool, _, _ | .expr _, .bool _, .bool, _, _ | .unit, .unit, .unit, _, _ => by
    simp only [HasTy]
  | .con c vs, .con d us, .tuple ts, h, hf => by
    simp only [Den] at h
    simp only [Sym.fits, Bool.and_eq_true, beq_iff_eq] at hf
    simp only [HasTy]
    exact ⟨h.1.trans hf.1, Dens.hasTys hdata hk vs us ts h.2 hf.2⟩
  | .con (.data e x n) vs, .con d us, .data ty args, h, hf => by
    simp only [Den] at h
    simp only [Sym.fits, hdata] at hf
    split at hf
    · simp at hf
    · next decl hdecl =>
      split at hf
      · simp at hf
      · next ts hts =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hf
        obtain ⟨⟨rfl, rfl⟩, hf⟩ := hf
        simp only [HasTy]
        exact ⟨decl, x, ts, hdecl, mem_of_lookup hts, h.1, Dens.hasTys hdata hk vs us _ h.2 hf⟩
  | .sym _ s, u, .int, h, hf | .sym _ s, u, .bool, h, hf | .sym _ s, u, .unit, h, hf
  | .sym _ s, u, .tuple _, h, hf | .sym _ s, u, .data .., h, hf => by
    simp only [Den] at h
    exact HasTy.le u s _ h.2.2 (by simpa only [Sym.fits] using hf)
  | .int _, .bool _, .int, h, _ | .int _, .unit, .int, h, _ | .int _, .con .., .int, h, _
  | .int _, .clo .., .int, h, _ | .int _, .fn .., .int, h, _ | .bool _, .int _, .bool, h, _
  | .bool _, .unit, .bool, h, _ | .bool _, .con .., .bool, h, _ | .bool _, .clo .., .bool, h, _
  | .bool _, .fn .., .bool, h, _ | .expr _, .int _, .bool, h, _ | .expr _, .unit, .bool, h, _
  | .expr _, .con .., .bool, h, _ | .expr _, .clo .., .bool, h, _ | .expr _, .fn .., .bool, h, _
  | .unit, .int _, .unit, h, _ | .unit, .bool _, .unit, h, _ | .unit, .con .., .unit, h, _
  | .unit, .clo .., .unit, h, _ | .unit, .fn .., .unit, h, _
  | .con .., .int _, .tuple _, h, _ | .con .., .bool _, .tuple _, h, _
  | .con .., .unit, .tuple _, h, _ | .con .., .clo .., .tuple _, h, _
  | .con .., .fn .., .tuple _, h, _ | .con .., .int _, .data .., h, _
  | .con .., .bool _, .data .., h, _ | .con .., .unit, .data .., h, _
  | .con .., .clo .., .data .., h, _ | .con .., .fn .., .data .., h, _ => by
    simp only [Den] at h
  | .con (.tuple _) _, .con .., .data .., _, hf => by simp [Sym.fits] at hf
  | .int _, _, .bool, _, hf | .int _, _, .unit, _, hf | .int _, _, .tuple _, _, hf
  | .int _, _, .data .., _, hf | .bool _, _, .int, _, hf | .bool _, _, .unit, _, hf
  | .bool _, _, .tuple _, _, hf | .bool _, _, .data .., _, hf | .expr _, _, .int, _, hf
  | .expr _, _, .unit, _, hf | .expr _, _, .tuple _, _, hf | .expr _, _, .data .., _, hf
  | .unit, _, .int, _, hf | .unit, _, .bool, _, hf | .unit, _, .tuple _, _, hf
  | .unit, _, .data .., _, hf | .con .., _, .int, _, hf | .con .., _, .bool, _, hf
  | .con .., _, .unit, _, hf | .clo .., _, .int, _, hf | .clo .., _, .bool, _, hf
  | .clo .., _, .unit, _, hf | .clo .., _, .tuple _, _, hf | .clo .., _, .data .., _, hf
  | .fn .., _, .int, _, hf | .fn .., _, .bool, _, hf | .fn .., _, .unit, _, hf
  | .fn .., _, .tuple _, _, hf | .fn .., _, .data .., _, hf => by simp [Sym.fits] at hf
theorem Dens.hasTys (hdata : ∀ d, K.data d = P.decl? d) (hk : k.ranged = true) :
    (vs : List Sym) → (us : List Val) → (ts : List Ty) → Dens P W k vs us →
    Sym.fitAll K.data vs ts = true → HasTys P us ts
  | [], [], [], _, _ => by simp only [HasTys]
  | v :: vs, u :: us, t :: ts, h, hf => by
    simp only [Dens] at h
    simp only [Sym.fitAll, Bool.and_eq_true] at hf
    simp only [HasTys]
    exact ⟨Den.hasTy hdata hk v u t h.1 hf.1, Dens.hasTys hdata hk vs us ts h.2 hf.2⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp only [Dens] at h
  | [], _, _ :: _, _, hf | _ :: _, _, [], _, hf => by simp [Sym.fitAll] at hf
end

/-! ## Application -/

/-- The value of the function at all its arguments. -/
def CallSound (ρ : Rules) (P : Program) (K : Known) (call : Call) : Prop :=
  ∀ {f : Name} {g : Spec} {G : Fn} {args : List Sym} {vals : List Val} {m : Mode} {st : State}
    {cert : Cert} {W : World}, K.spec f = some g → P.fn? f = some G → At P W st →
    Dens P W m.kind args vals → (call f g args m st cert).Hits
      (Gives ρ P W m.kind (.term ρ.code (bindAll (G.params.map (·.1)) vals []) G.body))

theorem Den.ofClo {helper : Bool} {env : Env} {x : Name} {t : Term} {u : Val}
    (h : Den P W k (.clo helper env x t) u) : ∃ a venv, u = .clo a venv x t ∧
      (k.strict = true → helper = false → a = .exact) ∧ (k.ranged = true → a.codes) ∧
      DenEnv P W k env venv := by
  cases u <;> simp only [Den] at h
  obtain ⟨rfl, rfl, h⟩ := h
  exact ⟨_, _, rfl, h⟩

theorem apply_sound (hK : K.Of ρ P) (hev : EvalSound ρ P ev) {call : Call}
    (hcall : CallSound ρ P K call)
    {f arg : Sym} {u v : Val} {m : Mode} {cert : Cert} (h : At P W st)
    (hf : Den P W m.kind f u) (ha : Den P W m.kind arg v) :
    (apply K ev call f arg m st cert).Hits (Gives ρ P W m.kind (.apply u v)) := by
  have hf := h.toKnows.head hf
  unfold apply
  split
  · next helper env x t hs =>
    rw [hs] at hf
    obtain ⟨a, venv, rfl, hstrict, hcodes, henv⟩ := hf.ofClo
    have hkind : (if helper = true ∧ m = .clause then Mode.helper else m).kind = m.kind := by
      split
      · next hm => rw [hm.2]; rfl
      · rfl
    have hreads : (if helper = true ∧ m = .clause then Mode.helper else m).Reads a := by
      split
      · trivial
      · next hn =>
        cases m
        · exact hcodes rfl
        · exact hstrict rfl (by simpa using hn)
        · trivial
    have := hev (t := t) (cert := cert) hreads h (env := (x, arg) :: env) (venv := (x, v) :: venv)
      (by rw [hkind]; simp only [DenEnv]; exact ⟨trivial, ha, henv⟩)
    rw [hkind] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact this.imp fun o ho => ho.mono (.refl W) fun _ h => .beta h
  · next c args hs =>
    rw [hs] at hf
    cases u <;> simp only [Den] at hf
    obtain ⟨rfl, hd⟩ := hf
    split
    · next hlen =>
      refine .pure ⟨W, _, .refl W, h, ?_, .fill (by rw [hd.length]; exact hlen)⟩
      simp only [Den]
      exact ⟨trivial, hd.append (by simp only [Dens]; exact ⟨ha, trivial⟩)⟩
    · exact .fail
  · next g args hs =>
    rw [hs] at hf
    cases u <;> simp only [Den] at hf
    obtain ⟨rfl, hd⟩ := hf
    split
    · exact .fail
    · next s hs =>
      obtain ⟨G, hG, rfl, -⟩ := hK.spec _ _ hs
      have hd' := hd.append (ws := [arg]) (xs := [v])
        (by simp only [Dens]; exact ⟨ha, trivial⟩)
      split
      · next hlen =>
        refine .pure ⟨W, _, .refl W, h, ?_, .more hG (by rw [hd.length]; exact hlen)⟩
        simp only [Den]
        exact ⟨trivial, hd'⟩
      · next hlen =>
        exact (hcall hs hG h hd').imp fun o ho => ho.mono (.refl W) fun _ h =>
          .call hG (by rw [hd.length]; exact hlen) h
  · exact .fail

/-! ## What a contract says of the result -/

theorem assumeResult_sound (hK : K.Of ρ P) (hev : EvalSound ρ P ev) {call : Call}
    (hcall : CallSound ρ P K call) {env : Env} {venv : ValEnv} {r : Sym} {v : Val} :
    (ts : List Term) → {W : World} → {st : State} → {cert : Cert} → At P W st →
    DenEnv P W .clause env venv → Den P W .clause r v → (∀ t ∈ ts, HoldsOfWith ρ P venv v t) →
    (assumeResult K ev call env r ts st cert).Hits (Goes P W)
  | [], W, st, cert, h, _, _, _ => by unfold assumeResult; exact .pure ⟨W, .refl W, h⟩
  | t :: ts, W, st, cert, h, henv, hr, ht => by
    obtain ⟨f, hf, hv⟩ := ht t (by simp)
    have rest : ∀ {V : World} {st : State} {cert : Cert}, W.le V → At P V st →
        (assumeResult K ev call env r ts st cert).Hits (Goes P W) := fun hle hat =>
      (assumeResult_sound hK hev hcall ts hat (henv.grow hle) (hr.grow hle)
        fun t h => ht t (by simp [h])).imp fun n hn => hn.trans hle
    unfold assumeResult
    split
    · next heq => cases heq
    · next x b _ heq =>
      cases heq
      cases hf
      cases hv with | beta hv =>
      refine .bind (assumeClause_sound hev b h
        (by simp only [DenEnv]; exact ⟨trivial, hr, henv⟩) hv) fun n hn => ?_
      obtain ⟨V, hle, hat⟩ := hn
      exact rest hle hat
    · next heq =>
      cases heq
      refine .bind (hev (m := .clause) (a := .exact) rfl h henv) fun ⟨s, st, cert⟩ ho => ?_
      obtain ⟨V, u, hle, hat, hd, hrun⟩ := ho
      have := hrun.det hf
      subst this
      refine .bind (apply_sound hK hev hcall (m := .clause) hat hd (hr.grow hle))
        fun ⟨s, st, cert⟩ ho => ?_
      obtain ⟨U, hle', hat', hd'⟩ := ho.true hv
      refine .bind (.of fun f hf => formula_sound hat'.toKnows hd' hf) fun f hf => ?_
      obtain ⟨b, hb, hf⟩ := hf
      simp only [Val.bool.injEq] at hb
      subst hb
      exact .bind (assume_sound K f hat' hf cert) fun n hn => rest (hle.trans hle') hn

theorem goalResult_sound (hK : K.Of ρ P) (hev : EvalSound ρ P ev) {call : Call}
    (hcall : CallSound ρ P K call) {env : Env} {venv : ValEnv} {r : Sym} {v : Val} {t : Term}
    {cert : Cert} (h : At P W st) (henv : DenEnv P W .clause env venv)
    (hr : Den P W .clause r v) (hok : (goalResult K ev call env r st t cert).Ok) :
    HoldsOfWith ρ P venv v t := by
  obtain ⟨h1, h2⟩ := ok_bind hok
  obtain ⟨⟨f, st, cert⟩, ho, V, u, hle, hat, hd, hrun⟩ :=
    hev (m := .clause) (a := .exact) rfl h henv h1
  exact ⟨u, hrun, goal_of (apply_sound hK hev hcall (m := .clause) hat hd (hr.grow hle))
    (h2 _ ho)⟩

/-- **The rule for a call.** -/
theorem callWith_sound (hK : K.Of ρ P) (hev : EvalSound ρ P ev) {inner : Call}
    (hinner : CallSound ρ P K inner) : CallSound ρ P K (callWith K ev inner) := by
  intro f g G args vals m st cert W hg hG h hd
  obtain ⟨G', hG', hspec, hmeets⟩ := hK.spec f g hg
  rw [hG, Option.some.injEq] at hG'
  subst hG'
  subst hspec
  unfold callWith
  split
  · exact .fail
  · next hesc =>
    split
    · exact .fail
    · next hfit =>
      simp only [Bool.not_eq_true] at hesc
      have hfit : Sym.fitAll K.data args (G.params.map (·.2)) = true := by simpa using hfit
      split
      · split
        · next hname =>
          refine .bind (.of (Q := fun _ => Dens P W .data args vals) fun pre' hpre => ?_)
            fun pre' hd => ?_
          · split at hpre
            · next hm => subst hm; exact Dens.outside args vals hd hesc (by simp [Mode.kind])
            · next hm =>
              exact Dens.outside args vals hd hesc fun _ => takeRanges_sound K h.toKnows hpre
          · have henv : DenEnv P W .data (bindAll (G.params.map (·.1)) args [])
                (bindAll (G.params.map (·.1)) vals []) := .bindAll hd .nil
            refine .bind (.of (Q := fun _ => ∀ r ∈ G.requires, HoldsWith ρ P _ r) fun _ hr =>
              each_sound (fun t cert hok =>
                goalClause_sound hev h (henv.weaken (Kind.data_le _)) hok) hr) fun _ hreq => ?_
            obtain ⟨v, hrun, hty, hens⟩ :=
              hmeets vals (Dens.hasTys hK.data rfl args vals _ hd hfit) hreq
            refine .bind (.of (Q := fun r => FreshAt P W r.2 r.1 v) fun ⟨s, st'⟩ hs =>
              fresh_sound _ v h hty hs) fun ⟨s, st'⟩ hs => ?_
            obtain ⟨V, hle, hat, hv⟩ := hs
            refine .bind (assumeResult_sound hK hev hinner _ hat
              ((henv.weaken (Kind.data_le _)).grow hle) (hv.weaken (Kind.data_le _)) hens)
              fun n hn => ?_
            obtain ⟨U, hle', hat'⟩ := hn
            exact .pure ⟨U, v, hle.trans hle', hat', (hv.weaken (Kind.data_le _)).grow hle', hrun⟩
        · exact .fail
      · exact .fail

theorem call_sound (hK : K.Of ρ P) (hev : EvalSound ρ P ev) :
    (fuel : Nat) → CallSound ρ P K (call K ev fuel)
  | 0 => fun _ _ _ _ => .fail
  | fuel + 1 => callWith_sound hK hev (call_sound hK hev fuel)

end Flick.Contract
