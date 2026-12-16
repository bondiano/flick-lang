import Formal.Elab.CoreDict
import Formal.Elab.CoreEval

/-!
# λFlick⁺ core typing and reduction of quantified superclass dictionary slots

A quantified superclass constraint `∀ᾱ. P̄ ⇒ H` on a class `C` (such as
`class (forall m. Monad m => Monad (t m)) => MonadTrans t`) elaborates in λFlick⁺ to a
polymorphic dictionary record field of scheme `∀ᾱ. D_{P̄} →P D_H`:

- **Introduction** (`quantSuper_dcons`): an instance fills the slot with `lamsC |P̄| b`
  (`Dict::Lambda`), checked by `Typ.dcons` under `|ᾱ|` lifted binders and the premise
  dictionaries `dctx N P̄`.
- **Elimination** (`quantSuper_elim`): a use site projects the slot at type arguments `ts`
  via `Typ.dproj` and applies the solved premise dictionaries via `appsC` (`Dict::Apply`),
  obtaining `D_{H[ᾱ := ts]}`.
- **Transitive superclasses** (`quantSuper_transitive`): projecting a plain superclass slot
  from the resulting dictionary (for example `$Applicative` or `$Functor` from `Monad (t m)`)
  yields the transitive superclass dictionary without extending the core calculus.
- **Reduction** (`quantSuper_eval`): projecting a `lamsC` slot from `drec c r` and applying
  evaluated premise dictionaries `vs` reduces via `PStep` and `beta_chain` to the slot body
  instantiated with `vs`.

Full generalization of `Formal/Elab/Coherence.lean` to quantified givens and transitive
quantified entailment is recorded as follow-up work in `docs/formal/elaboration.md`.
-/

namespace Flick.Elab

variable {S : Sig} {N : Names}

/-- The core polymorphic scheme of a quantified superclass slot `∀ᾱ. D_{P̄} →P D_H`:
`q` quantified type binders, no side facts, and a pure dictionary arrow from `premises`
to `head`. -/
def quantSuperScheme (N : Names) (q : Nat) (premises : List Cn) (head : Cn) : Flick.Scheme :=
  ⟨q, Facts.none, trTT N (dicts .cnil premises (.dict head))⟩

/-- Pure `lamsC` typing over zero or more premise dictionaries `premises`, subsumed to any
ambient stage `φ`. -/
theorem lamsC_pure_typ {Ψ Θ Γc} {T : TTy} {b' : Flick.Tm} {premises : List Cn}
    (hb : Typ S Ψ Θ (dctx N premises ++ Γc) b' (.ex (trTT N T) .pure))
    (hns : premises ≠ [] → ∀ s, ¬ b'.Has s) (φ : Flick.Stage) :
    Typ S Ψ Θ Γc (lamsC premises.length b') (.ex (trTT N (dicts .cnil premises T)) φ) := by
  cases premises with
  | nil =>
    exact hb.sub ⟨.refl, Stage.pure_le φ⟩
  | cons c cs =>
    exact lams_typ (hns (List.cons_ne_nil c cs)) (c :: cs) Γc (List.cons_ne_nil c cs) hb φ

/-- **Quantified superclass slot introduction** (`Dict::Lambda` inside `Typ.drec`):
a slot body `b'` that produces `D_head` purely under `q` skolemized quantified binders and
premise dictionaries `dctx N premises` satisfies `Typ.dcons` at
`quantSuperScheme N q premises head`. -/
theorem quantSuper_dcons {Ψ Θ Γc} {q : Nat} {premises : List Cn} {head : Cn}
    {l : Label} {b' r : Flick.Tm} {fs : List (Label × Flick.Scheme)}
    (hb : Typ S (Ψ.map (Ty.up q)) (Facts.union (Θ.substT (shiftV q)) Facts.none)
      (dctx N premises ++ Γc.map (Scheme.up q)) b' (.ex (trD N head) .pure))
    (hns : premises ≠ [] → ∀ s, ¬ b'.Has s)
    (hr : Typ S Ψ Θ Γc r (.dfs fs)) :
    Typ S Ψ Θ Γc (.rcons l (lamsC premises.length b') r)
      (.dfs ((l, quantSuperScheme N q premises head) :: fs)) := by
  exact .dcons (lamsC_pure_typ (T := .dict head) hb hns .pure) hr

/-- Pure dictionary application spine (`appsC`) over `dicts .cnil premises T`:
applying a pure dictionary arrow `D_{P₁} →P … →P D_{Pₙ} →P T` to dictionaries typed at
`D_{P₁}, …, D_{Pₙ}` produces a term of type `T` at the ambient stage `φ`. -/
theorem appsC_typ {Ψ Θ Γc φ} {T : TTy} {f : Flick.Tm} {args : List Flick.Tm} {premises : List Cn}
    (hf : Typ S Ψ Θ Γc f (.ex (trTT N (dicts .cnil premises T)) φ))
    (hargs : All2 (fun a p => Typ S Ψ Θ Γc a (.ex (trD N p) φ)) args premises) :
    Typ S Ψ Θ Γc (appsC f args) (.ex (trTT N T) φ) := by
  induction hargs generalizing f with
  | nil => exact hf
  | @cons a p rest ps ha _ ih =>
    have hstep : Typ S Ψ Θ Γc (.app f a) (.ex (trTT N (dicts .cnil ps T)) φ) :=
      .app hf ha (by simpa [Stage.use, Caps.none, trStageT, trT, Ty.asStage] using Stage.pure_le φ) .refl
    exact ih hstep

/-- **Quantified superclass slot elimination** (`Dict::Apply` over `Dict::Super`):
projecting a quantified superclass slot `l` from a dictionary `e : D_{C us}` at type
arguments `ts` via `Typ.dproj` and applying solved premise dictionaries `args` via `appsC`
yields a core term of type `D_head`. -/
theorem quantSuper_elim {Ψ Θ Γc φ} {c k : Nat} {e : Flick.Tm}
    {us ts : List Flick.Ty} {fs : List (Label × Flick.Scheme)} {s : Flick.Scheme} {l : Label}
    {premises : List Cn} {head : Cn} {args : List Flick.Tm}
    (he : Typ S Ψ Θ Γc e (.ex (.dict c (Flick.Ty.spine us)) φ))
    (hdict : S.dict c = some (k, fs))
    (hus : us.length = k)
    (hl : fs.lookup l = some s)
    (hts : ts.length = s.k)
    (hholds : (s.substT (instT us)).Holds Θ ts)
    (hinst : (s.substT (instT us)).inst ts = trTT N (dicts .cnil premises (.dict head)))
    (hargs : All2 (fun a p => Typ S Ψ Θ Γc a (.ex (trD N p) φ)) args premises) :
    Typ S Ψ Θ Γc (appsC (.proj e l) args) (.ex (trD N head) φ) := by
  have hproj : Typ S Ψ Θ Γc (.proj e l)
      (.ex (trTT N (dicts .cnil premises (.dict head))) φ) :=
    .dproj he hdict hus hl hts hholds (by rw [hinst]; exact .refl)
  exact appsC_typ hproj hargs

/-- **Transitive superclass projection after quantified elimination**:
if `head` itself has a plain superclass slot `l'` (for example projecting `$Applicative` or
`$Functor` from `Monad (t m)` obtained via `MonadTrans t`), projecting `l'` from
`appsC (.proj e l) args` yields the transitive superclass dictionary `D_sup`. -/
theorem quantSuper_transitive {Ψ Θ Γc φ} {c k k' : Nat} {e : Flick.Tm}
    {us ts : List Flick.Ty} {fs fs' : List (Label × Flick.Scheme)}
    {s s' : Flick.Scheme} {l l' : Label}
    {premises : List Cn} {head sup : Cn} {args : List Flick.Tm}
    (he : Typ S Ψ Θ Γc e (.ex (.dict c (Flick.Ty.spine us)) φ))
    (hdict : S.dict c = some (k, fs))
    (hus : us.length = k)
    (hl : fs.lookup l = some s)
    (hts : ts.length = s.k)
    (hholds : (s.substT (instT us)).Holds Θ ts)
    (hinst : (s.substT (instT us)).inst ts = trTT N (dicts .cnil premises (.dict head)))
    (hargs : All2 (fun a p => Typ S Ψ Θ Γc a (.ex (trD N p) φ)) args premises)
    (hdict' : S.dict (N.cls head.cls head.args.length) = some (k', fs'))
    (hus' : head.args.length = k')
    (hl' : fs'.lookup l' = some s')
    (hk' : s'.k = 0)
    (hholds' : (s'.substT (instT (head.args.map (trT N)))).Holds Θ [])
    (hinst' : (s'.substT (instT (head.args.map (trT N)))).inst [] = trD N sup) :
    Typ S Ψ Θ Γc (.proj (appsC (.proj e l) args) l') (.ex (trD N sup) φ) := by
  have hhead : Typ S Ψ Θ Γc (appsC (.proj e l) args)
      (.ex (.dict (N.cls head.cls head.args.length) (Flick.Ty.spine (head.args.map (trT N)))) φ) :=
    quantSuper_elim he hdict hus hl hts hholds hinst hargs
  exact .dproj hhead hdict' (by simp [hus']) hl' (ts := []) (by simp [hk']) hholds'
    (by rw [hinst']; exact .refl)

/-- **Operational reduction of a quantified superclass slot**:
projecting a quantified superclass field `lamsC |args| D` from `drec c r` and applying
arguments `args` that evaluate to values `vs` reduces to `D[vs.reverse]`. -/
theorem quantSuper_eval {root : Roots} {c : Nat} {r D : Flick.Tm} {l : Label}
    {args vs : List Flick.Tm}
    (hfield : r.field l = some (lamsC args.length D))
    (hargs : All2 (fun a v => Star (PStep root) a v ∧ Value v) args vs) :
    Star (PStep root) (appsC (.proj (.drec c r) l) args) (D.subst (Flick.inst vs.reverse)) := by
  have hproj : PStep root (.proj (.drec c r) l) (lamsC args.length D) :=
    PStep.head (E := []) OkE.nil (.proj .drec hfield)
  exact .step (hproj.apps args) (beta_chain hargs D)

/-- **Quantified constraint parameter introduction** (`Dict::Lambda` as a first-class
polymorphic dictionary argument): for non-empty premises `premises`, `lamsC |premises| b'`
is a syntactic value (lambda), so `Typ.allI` gives it the polymorphic arrow type
`∀q. D_{P̄} →P D_H` for passing into a function or instance parameterized by a quantified
constraint such as `forall a. Eq a => Eq (f a)`. -/
theorem quantParam_intro {Ψ Θ Γc φ} {q : Nat} {premises : List Cn} {head : Cn}
    {b' : Flick.Tm}
    (hne : premises ≠ [])
    (hb : Typ S (Ψ.map (Ty.up q)) (Θ.substT (shiftV q))
      (dctx N premises ++ Γc.map (Scheme.up q)) b' (.ex (trD N head) .pure))
    (hns : ∀ s, ¬ b'.Has s) :
    Typ S Ψ Θ Γc (lamsC premises.length b')
      (.ex (.all q (trTT N (dicts .cnil premises (.dict head)))) φ) := by
  have hval : Value (lamsC premises.length b') := by
    cases premises with
    | nil => exact (hne rfl).elim
    | cons _ _ => exact .lam
  have hbody : Typ S (Ψ.map (Ty.up q)) (Θ.substT (shiftV q)) (Γc.map (Scheme.up q))
      (lamsC premises.length b') (.ex (trTT N (dicts .cnil premises (.dict head))) .pure) :=
    lamsC_pure_typ (T := .dict head) hb (fun _ => hns) .pure
  exact .allI hval hbody

/-- **Quantified constraint parameter elimination** (`Dict::Apply` over `Dict::Given`):
instantiating a quantified constraint parameter `Γc[i]? = some s` at type arguments `ts`
via `Typ.var` and applying solved premise dictionaries `args` via `appsC` yields a core
term of type `D_head`. -/
theorem quantParam_elim {Ψ Θ Γc φ} {i : Nat} {s : Flick.Scheme} {ts : List Flick.Ty}
    {premises : List Cn} {head : Cn} {args : List Flick.Tm}
    (hi : Γc[i]? = some s)
    (hts : ts.length = s.k)
    (hholds : s.Holds Θ ts)
    (hinst : s.inst ts = trTT N (dicts .cnil premises (.dict head)))
    (hargs : All2 (fun a p => Typ S Ψ Θ Γc a (.ex (trD N p) φ)) args premises) :
    Typ S Ψ Θ Γc (appsC (.var i) args) (.ex (trD N head) φ) := by
  have hvar : Typ S Ψ Θ Γc (.var i)
      (.ex (trTT N (dicts .cnil premises (.dict head))) φ) :=
    .var hi hts hholds (by rw [hinst]; exact .refl)
  exact appsC_typ hvar hargs

/-- **Transitive superclass projection from a quantified constraint parameter**:
projecting a plain superclass slot `l'` (for example `$Eq` from `Ord (f b)` or `$Functor`
from `Monad (t m)`) after eliminating a quantified constraint parameter yields `D_sup`. -/
theorem quantParam_transitive {Ψ Θ Γc φ} {i k' : Nat} {s s' : Flick.Scheme}
    {ts : List Flick.Ty} {fs' : List (Label × Flick.Scheme)} {l' : Label}
    {premises : List Cn} {head sup : Cn} {args : List Flick.Tm}
    (hi : Γc[i]? = some s)
    (hts : ts.length = s.k)
    (hholds : s.Holds Θ ts)
    (hinst : s.inst ts = trTT N (dicts .cnil premises (.dict head)))
    (hargs : All2 (fun a p => Typ S Ψ Θ Γc a (.ex (trD N p) φ)) args premises)
    (hdict' : S.dict (N.cls head.cls head.args.length) = some (k', fs'))
    (hus' : head.args.length = k')
    (hl' : fs'.lookup l' = some s')
    (hk' : s'.k = 0)
    (hholds' : (s'.substT (instT (head.args.map (trT N)))).Holds Θ [])
    (hinst' : (s'.substT (instT (head.args.map (trT N)))).inst [] = trD N sup) :
    Typ S Ψ Θ Γc (.proj (appsC (.var i) args) l') (.ex (trD N sup) φ) := by
  have hhead : Typ S Ψ Θ Γc (appsC (.var i) args)
      (.ex (.dict (N.cls head.cls head.args.length) (Flick.Ty.spine (head.args.map (trT N)))) φ) :=
    quantParam_elim hi hts hholds hinst hargs
  exact .dproj hhead hdict' (by simp [hus']) hl' (ts := []) (by simp [hk']) hholds'
    (by rw [hinst']; exact .refl)

/-- **Operational reduction of a quantified constraint dictionary function**:
applying `lamsC |args| D` directly to premise dictionaries `args` that evaluate to values
`vs` reduces to `D[vs.reverse]`. -/
theorem quantParam_eval {root : Roots} {D : Flick.Tm} {args vs : List Flick.Tm}
    (hargs : All2 (fun a v => Star (PStep root) a v ∧ Value v) args vs) :
    Star (PStep root) (appsC (lamsC args.length D) args) (D.subst (Flick.inst vs.reverse)) :=
  beta_chain hargs D

end Flick.Elab
