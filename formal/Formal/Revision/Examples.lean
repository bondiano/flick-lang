import Formal.Omega.Range
import Formal.Revision.Bools
import Formal.Revision.Decide
import Formal.Revision.Inhabited

/-!
# What each obligation finds alone

Pairs that fail one obligation and pass others, so that none can stand for another. The values
are found by evaluation (`compute`), which knows nothing of certificates. Each statement about a
contract holds in every arithmetic a clause may be read in: no clause here computes.
-/

namespace Flick.Contract.Examples

open Flick.FixedWidth Flick.Omega Flick.Refine

/-- A function whose parameters are the names 0, 1, … -/
def func (params : List Ty) (req ens : List Term) (body : Term) : Fn where
  params := (List.range params.length).zip params
  result := .int
  requires := req
  ensures := ens
  body := body

/-- `fn r -> 0 <= r` -/
def nonnegative : Term := .lam 9 (.cmp .le (.int 0) (.var 9))

variable {a : Arith}

/-- `compute` has fuel enough for every call here. -/
theorem run {P : Program} {j : Job} {v : Val} (h : compute P 9 j = some v) : Run P j v :=
  compute_sound h

theorem not_run {P : Program} {j : Job} {v w : Val} (h : compute P 9 j = some v) (hne : v ≠ w) :
    ¬ Run P j w := fun h' => hne ((run h).det h')

theorem hasTy_int {P : Program} {n : Int} (h : -2147483648 ≤ n ∧ n ≤ 2147483647) :
    HasTy P (.int n) .int := by simp only [HasTy]; exact inRange_iff.mpr h

theorem bool_args {P : Program} {vals : List Val} (h : HasTys P vals [.bool]) :
    vals = [.bool true] ∨ vals = [.bool false] := by
  simpa [bools] using mem_bools 1 h

theorem bool_arg {P : Program} {b : Bool} : HasTys P [.bool b] [.bool] := by simp [HasTys, HasTy]

theorem int_arg {P : Program} {vals : List Val} (h : HasTys P vals [.int]) :
    ∃ n, vals = [.int n] ∧ inRange 32 true n := by
  rcases vals with _ | ⟨v, _ | _⟩ <;> simp only [HasTys, and_false] at h
  cases v <;> simp only [HasTy, false_and] at h
  exact ⟨_, rfl, h.1⟩

/-! ## A weak promise does not say which value -/

/-- `if b then 1 else 2`, and it promises a result that is not negative. -/
def one : Fn := func [.bool] [] [nonnegative] (.ite (.var 0) (.int 1) (.int 2))
/-- `3`, with the same promise. -/
def three : Fn := func [.bool] [] [nonnegative] (.int 3)

theorem promised {vals : List Val} {v : Val} {f : List Val → Term} (h : ∀ c,
    Run {} (.apply (.clo a c 9 (.cmp .le (.int 0) (.var 9))) v) (.bool true)) :
    Promises a {} (func [.bool] [] [nonnegative] (f vals)).toSpec vals v := fun e he => by
  obtain rfl := List.mem_singleton.mp he
  exact ⟨_, .lam, h _⟩

theorem weak_own : Own a {} one ∧ Own a {} three := by
  constructor <;> intro vals h
  · rcases bool_args h.1 with rfl | rfl
    · exact ⟨.int 1, run rfl, hasTy_int (by decide), promised (f := fun _ => _) fun _ => run rfl⟩
    · exact ⟨.int 2, run rfl, hasTy_int (by decide), promised (f := fun _ => _) fun _ => run rfl⟩
  · exact ⟨.int 3, .int, hasTy_int (by decide), promised (f := fun _ => _) fun _ => run rfl⟩

theorem one_allows {b : Bool} : Allows a {} one.toSpec [.bool b] :=
  ⟨bool_arg, fun _ h => absurd h List.not_mem_nil⟩

/-- **Both keep their contracts, the contracts are the same, and the values differ.** So **body**
has to look at the bodies. -/
theorem weak_promise : (Own a {} one ∧ Own a {} three) ∧ Domain a {} {} one.toSpec three.toSpec ∧
    Guarantee a {} {} one.toSpec three.toSpec ∧ ¬ SameBody a {} {} one three :=
  ⟨weak_own, fun _ h => h, fun _ _ _ _ h => h, fun h =>
    not_run (v := .int 3) rfl (by simp) (h [.bool true] (.int 1) one_allows (run rfl))⟩

/-! ## Equal bodies do not keep a contract -/

/-- The same body for `b` alone. -/
def narrow : Fn := { one with requires := [.var 0] }
/-- The same body, and it promises nothing. -/
def silent : Fn := { one with ensures := [] }

/-- **An input is lost though the bodies are equal.** -/
theorem narrowed : SameBody a {} {} one narrow ∧ ¬ Domain a {} {} one.toSpec narrow.toSpec :=
  ⟨fun _ _ _ h => h, fun h => by
    have := (h [.bool false] one_allows).2 (.var 0) (by simp [narrow])
    exact not_run (v := .bool false) rfl (by simp) this⟩

/-- **A promise is lost though the bodies are equal.** The new contract allows `-1`, which no body
returns: the witness is one of the contract. -/
theorem weakened : SameBody a {} {} one silent ∧ Domain a {} {} one.toSpec silent.toSpec ∧
    ¬ Guarantee a {} {} one.toSpec silent.toSpec :=
  ⟨fun _ _ _ h => h, fun _ h => h, fun h => by
    obtain ⟨f, hf, h⟩ := h [.bool true] (.int (-1)) one_allows (hasTy_int (by decide))
      (fun _ h => absurd h List.not_mem_nil) nonnegative (by simp [one, func])
    cases hf
    exact not_run (v := .bool false) rfl (by simp) h⟩

/-! ## Another result, found by evaluation -/

/-- `0 <= used && used <= available`, for `available` 0 and `used` 1. -/
def guard : Term := .and (.cmp .le (.int 0) (.var 1)) (.cmp .le (.var 1) (.var 0))
/-- `if used == available then 0 else available - used` -/
def consume : Fn := func [.int, .int] [guard] [nonnegative]
  (.ite (.cmp .eq (.var 1) (.var 0)) (.int 0) (.sub (.var 0) (.var 1)))
/-- `available` -/
def ignored : Fn := func [.int, .int] [guard] [nonnegative] (.var 0)
/-- `if available <= used then 1 else available - used` -/
def moved : Fn := func [.int, .int] [guard] [nonnegative]
  (.ite (.cmp .le (.var 0) (.var 1)) (.int 1) (.sub (.var 0) (.var 1)))

theorem consume_allows {n : Int} (hn : 0 ≤ n ∧ n ≤ 9)
    (h : compute {} 9 (.term a (consume.env [.int n, .int n]) guard) = some (.bool true)) :
    Allows a {} consume.toSpec [.int n, .int n] := by
  refine ⟨?_, fun r hr => ?_⟩
  · have : HasTy {} (.int n) .int := hasTy_int (by omega)
    exact show HasTys {} [.int n, .int n] [.int, .int] by simp only [HasTys, this, and_self]
  · obtain rfl := List.mem_singleton.mp hr; exact run h

/-- At `(1, 1)` it gave `0` and gives `1`. -/
theorem changed_result : ¬ SameBody a {} {} consume ignored := fun h =>
  not_run (v := .int 1) rfl (by simp)
    (h [.int 1, .int 1] (.int 0) (consume_allows (by decide) rfl) (run rfl))

/-- At `(0, 0)` it gave `0` and gives `1`. -/
theorem moved_boundary : ¬ SameBody a {} {} consume moved := fun h =>
  not_run (v := .int 1) rfl (by simp)
    (h [.int 0, .int 0] (.int 0) (consume_allows (by decide) rfl) (run rfl))

/-! ## Whether any arguments are allowed -/

/-- Some stock and a part of it. -/
theorem consume_inhabited : Inhabited .exact {} consume.toSpec :=
  .of_allowed (fuel := 9) (vals := [.int 1, .int 1]) rfl

/-- `x`, for `4 <= x` and `x <= 2`. -/
def nobody : Fn := func [.int] [.cmp .le (.int 4) (.var 0), .cmp .le (.var 0) (.int 2)]
  [nonnegative] (.var 0)

/-- The two clauses contradict each other. -/
def clash : Leaf := .omega (.derive [.comb [(2, 1), (3, 1)]] (.absurd 4))

/-- **No path reaches the body**, so no arguments are allowed. -/
theorem nobody_vacuous : checkFn (Program.known {} 9 []) 9 nobody (.dead clash) = .ok .vacuous ∧
    ¬ Inhabited .exact {} nobody.toSpec :=
  have h : checkFn (Program.known {} 9 []) 9 nobody (.dead clash) = .ok .vacuous := rfl
  ⟨h, not_inhabited_of_vacuous (known_of Rules.program_sound (by simp)) h⟩

/-- **The question of the compiler shows it too**, also where the certificate finds the
contradiction only behind the body and the answer is not `vacuous`. -/
theorem nobody_never : checkFn (Program.known {} 9 []) 9 nobody.never (.leaf clash) = .ok .reached ∧
    ¬ Inhabited .exact {} nobody.toSpec :=
  have h : checkFn (Program.known {} 9 []) 9 nobody.never (.leaf clash) = .ok .reached := rfl
  ⟨h, not_inhabited_of_never (known_of Rules.program_sound (by simp)) h⟩

/-! ## Equal results hide a range that was left -/

/-- `x` -/
def plain : Fn := func [.int] [] [] (.var 0)
/-- `x + 1 - 1` -/
def detour : Fn := func [.int] [] [] (.sub (.add (.var 0) (.int 1)) (.int 1))

/-- **The bodies agree at every `Int`, and one has no value where each result must be an `Int`.**
So the ranges are an obligation of their own, of each body. -/
theorem hidden_range : SameBody a {} {} plain detour ∧
    ∀ v, ¬ Run {} (.term .ranged (detour.env [.int 2147483647]) detour.body) v := by
  constructor
  · intro vals v h hv
    obtain ⟨n, rfl, hn⟩ := int_arg h.1
    cases hv with | var hx =>
    obtain rfl := Option.some.inj hx
    have := looks_right (σ := fun _ => n) hn
    exact .sub (.add (.var rfl) .int rfl) .int (congrArg some this)
  · intro v h
    cases h with | sub h _ _ =>
    cases h with | add hx h₁ hr =>
    cases hx with | var hx =>
    cases h₁
    cases hx
    simp [Arith.result] at hr

/-! ## The definitions under a name count -/

/-- Two helpers, 1 and 2, and a function 3 that calls the first. -/
def helpers (m n : Int) : Program where
  defs := [(.value 1, .int m), (.value 2, .int n), (.value 3, .ref (.value 1))]

/-- **The helpers swap their names, and a caller that nobody touched returns another value.** Its
own code is the same, so that alone does not make it unchanged, and the search refuses it. -/
theorem swapped_helpers : (∀ t, (helpers 10 20).code? (.value 3) = some t →
      (helpers 20 10).code? (.value 3) = some t) ∧
    Returns (helpers 10 20) (.value 3) [] (.int 10) ∧
    Returns (helpers 20 10) (.value 3) [] (.int 20) ∧
    ∀ fuel, unchanged (helpers 10 20) (helpers 20 10) fuel (.value 3) = false := by
  refine ⟨fun _ h => h, ⟨_, run rfl, rfl⟩, ⟨_, run rfl, rfl⟩, fun fuel => ?_⟩
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨S, T, h3, h⟩ := unchanged_sound h
  have hr : Returns (helpers 10 20) (.value 3) [] (.int 10) := ⟨_, run rfl, rfl⟩
  obtain ⟨_, hf, rfl⟩ := (h.returns h3 rfl rfl).mp hr
  exact not_run (v := .int 20) rfl (by simp) hf

/-- A function 1 that calls itself: `fn x -> if x == 0 then 0 else f (x - 1)`, where the parameter
has the name `x`. -/
def loop (x : Name) : Program where
  defs := [(.value 1, .lam x (.ite (.cmp .eq (.var x) (.int 0)) (.int 0)
    (.app (.ref (.value 1)) (.sub (.var x) (.int 1)) false)))]

/-- **A recursive function is unchanged when its parameter gets another name**: it is compared
with itself taken as the same. -/
theorem renamed_loop : unchanged (loop 5) (loop 8) 9 (.value 1) = true := by decide

/-- So it returns the same: at `3`, `0`. -/
theorem renamed_loop_returns : Returns (loop 8) (.value 1) [.int 3] (.int 0) :=
  have ⟨_, _, h1, h⟩ := unchanged_sound renamed_loop
  (h.returns h1 rfl rfl).mp ⟨_, run rfl, _, compute_sound (fuel := 30) rfl, rfl⟩

/-- A function with a contract of a data type with a parameter: `match` takes its one constructor
apart. -/
def generic (p a c : Name) (field : Ty) : Program where
  data := [(7, { params := [c], ctors := [(1, [.rigid c, field])] })]
  fns := [(1, func [.data 7 [.rigid a]] [.bool true] [nonnegative]
    (.case (.var 0) [(.con (.data 7 1 2) [.bind p, .wild], .int 1)]))]

/-- The names of type parameters, of the parameters of a data type and of what a pattern binds do
not count. The field of a data type does. -/
theorem renamed_types : unchanged (generic 1 2 3 .int) (generic 4 5 6 .int) 9 (.value 1) = true ∧
    unchanged (generic 1 2 3 .int) (generic 1 2 3 .bool) 9 (.value 1) = false := by decide

/-! ## Every `Bool` -/

/-- `if x && y then 0 else 1` -/
def both : Fn := func [.bool, .bool] [] [] (.ite (.and (.var 0) (.var 1)) (.int 0) (.int 1))
/-- `if not x || not y then 1 else 0` -/
def either : Fn := func [.bool, .bool] [] []
  (.ite (.or (.not (.var 0)) (.not (.var 1))) (.int 1) (.int 0))

/-- **Two bodies that agree at every `Bool`**, so a caller of the one may call the other. -/
theorem de_morgan : Kept a { fns := [(1, both)] } { fns := [(1, either)] } 1 :=
  .of_agree (fuel := 9) (n := 2) rfl rfl rfl rfl (by decide)

/-- `f true false == 1`, for the function 1. -/
def call : Term :=
  .cmp .eq (.app (.app (.ref (.value 1)) (.bool true) false) (.bool false) false) (.int 1)

/-- The old program evaluates it, and calls the function as its contract allows. -/
theorem call_within : Within (InContract a { fns := [(1, both)] } (· = 1)) { fns := [(1, both)] }
    (.term .wraps [] call) (.bool true) := by
  have hall : InContract a { fns := [(1, both)] } (· = 1) 1 [.bool true, .bool false] := by
    refine fun _ => ⟨rfl, fun g hg => ?_⟩
    obtain rfl := Option.some.inj hg
    exact ⟨show HasTys _ [.bool true, .bool false] [.bool, .bool] by simp [HasTys, HasTy],
      fun _ h => absurd h List.not_mem_nil⟩
  have hbody : Within (InContract a { fns := [(1, both)] } (· = 1)) { fns := [(1, both)] }
      (.term .wraps (both.env [.bool true, .bool false]) both.body) (.int 1) :=
    .ite (b := false) (.and (.ite (b := true) (.var rfl) (.var rfl))) .int
  exact .cmp (.app (.app (.fn (g := both) rfl (by simp [both, func])) .bool
    (.more (g := both) rfl (by decide))) .bool (.call (g := both) rfl (by decide) hall hbody)) .int

/-- **So it has the same value after the change.** -/
theorem call_kept : Run { fns := [(1, either)] } (.term .wraps [] call) (.bool true) :=
  Run.kept (S := (· = .value 1)) (R := (· = 1)) (fun _ hd h => absurd rfl (h 1 hd))
    (fun _ hf => by cases hf; exact de_morgan (a := .exact)) (by simp [call, Term.refs]) rfl
    call_within

end Flick.Contract.Examples
