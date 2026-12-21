import Formal.LetMut.Lazy
import Formal.Semantics

/-!
# Returning a Result from the nearest function (elaboration.md §3.3)

In evaluation order the continuation `k` follows a successful operand. The
other arm returns `Err` with its field unchanged, or applies the selected
pure conversion once. Both arms are written under their one pattern binder.
The runtime error-row rule in Comprehension.lean is separate.
-/

namespace Flick

def convertedError : Option Tm → Tm
  | none => .var 0
  | some f => .app f (.var 0)

def returnResult (operand k : Tm) (f : Option Tm) : Tm :=
  .match_ operand (.acons (pvars "Ok" 1) k
    (.acons (pvars "Err" 1) (lzErr (convertedError f)) .anil))

/-- The selected conversion has a pure arrow. In its absence the two
error types coincide. No relation between the two success types is needed. -/
theorem typ_returnResult {S : Sig} (h : LzSig S) {Ψ Θ Γ φ e k f src dst a b}
    (he : Typ S Ψ Θ Γ e (.ex (resT src a) φ))
    (hk : Typ S Ψ Θ (.mono a :: Γ) k (.ex (resT dst b) φ))
    (hf : match f with
      | none => src = dst
      | some g => ∃ C, Typ S Ψ Θ (.mono src :: Γ) g (.ex (.arrow src .pure dst C) φ)) :
    Typ S Ψ Θ Γ (returnResult e k f) (.ex (resT dst b) φ) := by
  have hall : ∀ K n ts, S.ctor K = some (n, ts, "Result") →
      pvars K ts.length ∈ [pvars "Ok" 1, pvars "Err" 1] := by
    intro K n ts hK
    rcases h.result K n ts hK with rfl | rfl
    · rw [h.ctorOk] at hK; cases hK; simp
    · rw [h.ctorErr] at hK; cases hK; simp
  have herr : Typ S Ψ Θ (.mono src :: Γ) (convertedError f) (.ex dst φ) := by
    cases f with
    | none =>
      change src = dst at hf
      subst dst
      exact Typ.var_mono rfl
    | some g =>
      obtain ⟨C, hg⟩ := hf
      exact .app hg (Typ.var_mono rfl) (Stage.pure_le _) LeLive.refl
  exact .match_ he
    (.acons (pat_one h.ctorOk h.resOk rfl (by simp [Ty.substT, instT])) hk
      (.acons (pat_one h.ctorErr h.resErr rfl (by simp [Ty.substT, instT]))
        (h.typ_err herr) .anil))
    (.inl (exh_ctors (S.lease_free _ _ _ _ h.ctorOk) hall _))

/-- Only the success arm enters the continuation. -/
theorem returnResult_ok {v : Tm} (hv : Value v) (k : Tm) (f : Option Tm) :
    PHead (returnResult (lzOk v) k f) (k.subst (inst [v])) :=
  .matchYes (.ctorApp .ctor rfl hv) (δ := [v]) rfl

/-- Skip the Ok pattern and select the error arm. Its term contains no
copy of the continuation, even when the latter has further question marks. -/
theorem returnResult_err {v : Tm} (hv : Value v) (k : Tm) (f : Option Tm) :
    ∃ t, PHead (returnResult (lzErr v) k f) t ∧
      PHead t ((lzErr (convertedError f)).subst (inst [v])) :=
  ⟨_, .matchNo (.ctorApp .ctor rfl hv) rfl, .matchYes (.ctorApp .ctor rfl hv) (δ := [v]) rfl⟩

end Flick
