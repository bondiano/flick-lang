import Formal.TypeIndex.Reduce.Domain

namespace Flick.TypeIndex

/-! ## Fuel-Bounded Traced Evaluator and Deep Normalizer -/

/-- One observable reduction event recorded in a conversion certificate trace. -/
inductive TraceStep where
  | call (name : String)
  | arm (idx : Nat)
  | branch (yes : Bool)
  | prim (op : PrimOp)
  deriving DecidableEq, Repr

/-- Evaluation outcome, keeping domain errors and budget exhaustion distinct from
waiting neutrals (`docs/formal/type-level.md`). -/
inductive EvalResult (α : Type) where
  | ok (val : α) (trace : List TraceStep)
  | domainErr
  | budgetErr
  deriving DecidableEq, Repr

def EvalResult.map (f : α → β) : EvalResult α → EvalResult β
  | .ok v tr => .ok (f v) tr
  | .domainErr => .domainErr
  | .budgetErr => .budgetErr

mutual
  /-- Evaluates `t` in thunk environment `env` to weak-head normal form (`Val`). -/
  def evalCore : Nat → Env → List ThunkVal → Term → EvalResult Val
    | 0, _, _, _ => .budgetErr
    | fuel + 1, E, env, t =>
      match t with
      | .var i =>
        match env[i]? with
        | some th => forceCore fuel E th
        | none => .ok (.neu (.var (i - env.length))) []
      | .lam hint dom body =>
        .ok (.lam hint dom body env) []
      | .ctor c args =>
        .ok (.ctor c (suspendList env args)) []
      | .sym s => .ok (.sym s) []
      | .chr c => .ok (.chr c) []
      | .int n => .ok (.int n) []
      | .recClosed fs => .ok (.recClosed (suspendFields env fs)) []
      | .letIn _ val body =>
        evalCore fuel E (.delayed val env :: env) body
      | .app fn arg =>
        let thArg := ThunkVal.delayed arg env
        match evalCore fuel E env fn with
        | .ok vf trFn =>
          match evalAppCore fuel E vf thArg with
          | .ok vr trApp => .ok vr (trFn ++ trApp)
          | .domainErr => .domainErr
          | .budgetErr => .budgetErr
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
      | .call name args =>
        let ths := suspendList env args
        match E.lookupEq name with
        | none => .ok (.neu (.callWait name ths)) []
        | some eq =>
          let arity := eq.paramKinds.length
          if ths.length < arity then
            .ok (.partialCall name ths) []
          else if ths.length == arity then
            evalCallCore fuel E name eq ths
          else
            .domainErr
      | .prim op args =>
        let ths := suspendList env args
        if ths.length < op.arity then
          .ok (.partialPrim op ths) []
        else if ths.length == op.arity then
          evalPrimCore fuel E op ths
        else
          .domainErr
      | .if_ cond yes no =>
        let thYes := ThunkVal.delayed yes env
        let thNo := ThunkVal.delayed no env
        match evalCore fuel E env cond with
        | .ok vc trC =>
          match vc with
          | .ctor .yes [] =>
            match forceCore fuel E thYes with
            | .ok vy trY => .ok vy (trC ++ [.branch true] ++ trY)
            | .domainErr => .domainErr
            | .budgetErr => .budgetErr
          | .ctor .no [] =>
            match forceCore fuel E thNo with
            | .ok vn trN => .ok vn (trC ++ [.branch false] ++ trN)
            | .domainErr => .domainErr
            | .budgetErr => .budgetErr
          | .neu nc => .ok (.neu (.ifWait nc thYes thNo)) trC
          | .partialCall n a => .ok (.neu (.ifWait (.callWait n a) thYes thNo)) trC
          | .partialPrim o a => .ok (.neu (.ifWait (.primWait o a) thYes thNo)) trC
          | _ => .domainErr
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
      | .match_ scrut arms =>
        match evalCore fuel E env scrut with
        | .ok vs trS =>
          match evalArmsCore fuel E env 0 vs arms with
          | .ok vm trM => .ok vm (trS ++ trM)
          | .domainErr => .domainErr
          | .budgetErr => .budgetErr
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
  termination_by structural fuel => fuel

  /-- Forces a lazy `ThunkVal` to a `Val`. -/
  def forceCore : Nat → Env → ThunkVal → EvalResult Val
    | 0, _, _ => .budgetErr
    | fuel + 1, E, th =>
      match th with
      | .ready v => .ok v []
      | .delayed expr env => evalCore fuel E env expr
  termination_by structural fuel => fuel

  /-- Applies an evaluated function `vf` to a lazy argument `thArg`. -/
  def evalAppCore : Nat → Env → Val → ThunkVal → EvalResult Val
    | 0, _, _, _ => .budgetErr
    | fuel + 1, E, vf, thArg =>
      match vf with
      | .lam _ _ body closEnv =>
        evalCore fuel E (thArg :: closEnv) body
      | .ctor c args =>
        match ctorSig E c with
        | some (fks, _) =>
          if args.length < fks.length then
            .ok (.ctor c (args ++ [thArg])) []
          else
            .domainErr
        | none => .domainErr
      | .partialCall name args =>
        match E.lookupEq name with
        | none => .domainErr
        | some eq =>
          let arity := eq.paramKinds.length
          if args.length < arity then
            let args' := args ++ [thArg]
            if args'.length < arity then
              .ok (.partialCall name args') []
            else if args'.length == arity then
              evalCallCore fuel E name eq args'
            else
              .domainErr
          else
            .domainErr
      | .partialPrim op args =>
        if args.length < op.arity then
          let args' := args ++ [thArg]
          if args'.length < op.arity then
            .ok (.partialPrim op args') []
          else if args'.length == op.arity then
            evalPrimCore fuel E op args'
          else
            .domainErr
        else
          .domainErr
      | .neu n => .ok (.neu (.app n thArg)) []
      | .sym _ | .chr _ | .int _ | .recClosed _ => .domainErr
  termination_by structural fuel => fuel

  /-- Evaluates a saturated `type let` call. -/
  def evalCallCore : Nat → Env → String → Equation → List ThunkVal → EvalResult Val
    | 0, _, _, _, _ => .budgetErr
    | fuel + 1, E, name, eq, ths =>
      match matchThunkListCore fuel E eq.params ths with
      | .ok (_ths', .yes bThs) trM =>
        match evalCore fuel E bThs.reverse eq.body with
        | .ok vr trB => .ok vr (trM ++ [.call name] ++ trB)
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
      | .ok (ths', _) trM =>
        .ok (.neu (.callWait name ths')) trM
      | .domainErr => .domainErr
      | .budgetErr => .budgetErr
  termination_by structural fuel => fuel

  /-- Evaluates a saturated core-library primitive call. -/
  def evalPrimCore : Nat → Env → PrimOp → List ThunkVal → EvalResult Val
    | 0, _, _, _ => .budgetErr
    | fuel + 1, E, op, ths =>
      if op == .rowMapTypes then
        match ths with
        | [thFn, thRec] =>
          match forceCore fuel E thRec with
          | .ok vRec trRec =>
            let normArgs := [quoteThunk thFn, quoteVal vRec]
            match evalPrimStep .rowMapTypes normArgs with
            | .ok resTerm =>
              match evalCore fuel E [] resTerm with
              | .ok vr trRes => .ok vr (trRec ++ [.prim .rowMapTypes] ++ trRes)
              | .domainErr => .domainErr
              | .budgetErr => .budgetErr
            | .stuck => .ok (.neu (.primWait .rowMapTypes [thFn, .ready vRec])) trRec
            | .domainErr => .domainErr
          | .domainErr => .domainErr
          | .budgetErr => .budgetErr
        | _ => .domainErr
      else
        match normThunkListCore fuel E ths with
        | .ok normArgs trArgs =>
          match evalPrimStep op normArgs with
          | .ok resTerm =>
            match evalCore fuel E [] resTerm with
            | .ok vr trRes => .ok vr (trArgs ++ [.prim op] ++ trRes)
            | .domainErr => .domainErr
            | .budgetErr => .budgetErr
          | .stuck =>
            .ok (.neu (.primWait op (suspendList [] normArgs))) trArgs
          | .domainErr => .domainErr
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
  termination_by structural fuel => fuel

  /-- Tries `arms` in source order against single-forced scrutinee `vs`. -/
  def evalArmsCore : Nat → Env → List ThunkVal → Nat → Val → List (Pat × Term) → EvalResult Val
    | 0, _, _, _, _, _ => .budgetErr
    | fuel + 1, E, env, idx, vs, arms =>
      match arms with
      | [] => .domainErr
      | (p, b) :: rest =>
        match matchValCore fuel E p vs with
        | .ok (_vs', .yes bThs) trM =>
          match evalCore fuel E (bThs.reverse ++ env) b with
          | .ok vr trB => .ok vr (trM ++ [.arm idx] ++ trB)
          | .domainErr => .domainErr
          | .budgetErr => .budgetErr
        | .ok (vs', .apart) trM =>
          match evalArmsCore fuel E env (idx + 1) vs' rest with
          | .ok vr trR => .ok vr (trM ++ trR)
          | .domainErr => .domainErr
          | .budgetErr => .budgetErr
        | .ok (vs', .unknown) trM =>
          .ok (.neu (.matchWait vs' ((p, b) :: rest) env)) trM
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
  termination_by structural fuel => fuel

  /-- Ordered three-valued pattern matching on a forced `Val`, returning the
  refined `Val` (with any newly forced sub-thunks cached as `.ready`). -/
  def matchValCore : Nat → Env → Pat → Val → EvalResult (Val × Matched (List ThunkVal))
    | 0, _, _, _ => .budgetErr
    | fuel + 1, E, pat, v =>
      match pat with
      | .any => .ok (v, .yes []) []
      | .var _ => .ok (v, .yes [.ready v]) []
      | .or p₁ p₂ =>
        match matchValCore fuel E p₁ v with
        | .ok (v₁, .yes _) tr₁ => .ok (v₁, .yes []) tr₁
        | .ok (v₁, .apart) tr₁ =>
          match matchValCore fuel E p₂ v₁ with
          | .ok (v₂, .yes _) tr₂ => .ok (v₂, .yes []) (tr₁ ++ tr₂)
          | .ok (v₂, .apart) tr₂ => .ok (v₂, .apart) (tr₁ ++ tr₂)
          | .ok (v₂, .unknown) tr₂ => .ok (v₂, .unknown) (tr₁ ++ tr₂)
          | .domainErr => .domainErr
          | .budgetErr => .budgetErr
        | .ok (v₁, .unknown) tr₁ =>
          match matchValCore fuel E p₂ v₁ with
          | .ok (v₂, .yes _) tr₂ => .ok (v₂, .yes []) (tr₁ ++ tr₂)
          | .ok (v₂, _) tr₂ => .ok (v₂, .unknown) (tr₁ ++ tr₂)
          | .domainErr => .domainErr
          | .budgetErr => .budgetErr
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
      | .ctor tag fs =>
        match v with
        | .ctor c ths =>
          if c.tag == tag && fs.length == ths.length then
            match matchThunkListCore fuel E fs ths with
            | .ok (ths', res) tr => .ok (.ctor c ths', res) tr
            | .domainErr => .domainErr
            | .budgetErr => .budgetErr
          else
            .ok (.ctor c ths, .apart) []
        | .sym _ | .chr _ | .int _ | .recClosed _ | .lam _ _ _ _ =>
          .ok (v, .apart) []
        | .partialCall _ _ | .partialPrim _ _ | .neu _ =>
          .ok (v, .unknown) []
      | .sym s =>
        match v with
        | .sym s' => if s == s' then .ok (v, .yes []) [] else .ok (v, .apart) []
        | .ctor _ _ | .chr _ | .int _ | .recClosed _ | .lam _ _ _ _ => .ok (v, .apart) []
        | .partialCall _ _ | .partialPrim _ _ | .neu _ => .ok (v, .unknown) []
      | .chr c =>
        match v with
        | .chr c' => if c == c' then .ok (v, .yes []) [] else .ok (v, .apart) []
        | .ctor _ _ | .sym _ | .int _ | .recClosed _ | .lam _ _ _ _ => .ok (v, .apart) []
        | .partialCall _ _ | .partialPrim _ _ | .neu _ => .ok (v, .unknown) []
      | .int n =>
        match v with
        | .int n' => if n == n' then .ok (v, .yes []) [] else .ok (v, .apart) []
        | .ctor _ _ | .sym _ | .chr _ | .recClosed _ | .lam _ _ _ _ => .ok (v, .apart) []
        | .partialCall _ _ | .partialPrim _ _ | .neu _ => .ok (v, .unknown) []
  termination_by structural fuel => fuel

  /-- Matches `ps` against lazy thunks `ths`, forcing only positions where a
  pattern inspects a rigid constructor or literal. -/
  def matchThunkListCore :
      Nat → Env → List Pat → List ThunkVal → EvalResult (List ThunkVal × Matched (List ThunkVal))
    | 0, _, _, _ => .budgetErr
    | fuel + 1, E, ps, ths =>
      match ps, ths with
      | [], [] => .ok ([], .yes []) []
      | .any :: psRest, th :: thsRest =>
        match matchThunkListCore fuel E psRest thsRest with
        | .ok (ths', res) tr => .ok (th :: ths', res) tr
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
      | .var _ :: psRest, th :: thsRest =>
        match matchThunkListCore fuel E psRest thsRest with
        | .ok (ths', .apart) tr => .ok (th :: ths', .apart) tr
        | .ok (ths', .yes b₂) tr => .ok (th :: ths', .yes (th :: b₂)) tr
        | .ok (ths', .unknown) tr => .ok (th :: ths', .unknown) tr
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
      | p :: psRest, th :: thsRest =>
        match forceCore fuel E th with
        | .ok v₁ tr₁ =>
          match matchValCore fuel E p v₁ with
          | .ok (v₁', .apart) tr₂ =>
            .ok (.ready v₁' :: thsRest, .apart) (tr₁ ++ tr₂)
          | .ok (v₁', .yes b₁) tr₂ =>
            match matchThunkListCore fuel E psRest thsRest with
            | .ok (ths', .apart) tr₃ =>
              .ok (.ready v₁' :: ths', .apart) (tr₁ ++ tr₂ ++ tr₃)
            | .ok (ths', .yes b₂) tr₃ =>
              .ok (.ready v₁' :: ths', .yes (b₁ ++ b₂)) (tr₁ ++ tr₂ ++ tr₃)
            | .ok (ths', .unknown) tr₃ =>
              .ok (.ready v₁' :: ths', .unknown) (tr₁ ++ tr₂ ++ tr₃)
            | .domainErr => .domainErr
            | .budgetErr => .budgetErr
          | .ok (v₁', .unknown) tr₂ =>
            match matchThunkListCore fuel E psRest thsRest with
            | .ok (ths', .apart) tr₃ =>
              .ok (.ready v₁' :: ths', .apart) (tr₁ ++ tr₂ ++ tr₃)
            | .ok (ths', _) tr₃ =>
              .ok (.ready v₁' :: ths', .unknown) (tr₁ ++ tr₂ ++ tr₃)
            | .domainErr => .domainErr
            | .budgetErr => .budgetErr
          | .domainErr => .domainErr
          | .budgetErr => .budgetErr
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
      | _, _ => .ok (ths, .apart) []
  termination_by structural fuel => fuel

  /-- Deeply normalizes data constructors and closed record fields of `v`, while
  quoting closures, partial applications, and waiting neutrals as values. -/
  def normValCore : Nat → Env → Val → EvalResult Term
    | 0, _, _ => .budgetErr
    | fuel + 1, E, v =>
      match v with
      | .ctor c ths =>
        match normThunkListCore fuel E ths with
        | .ok args tr => .ok (.ctor c args) tr
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
      | .recClosed fs =>
        match normThunkFieldsCore fuel E fs with
        | .ok fields tr => .ok (.recClosed fields) tr
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
      | other => .ok (quoteVal other) []
  termination_by structural fuel => fuel

  /-- Forces and deeply normalizes a single `ThunkVal`. -/
  def normThunkCore : Nat → Env → ThunkVal → EvalResult Term
    | 0, _, _ => .budgetErr
    | fuel + 1, E, th =>
      match forceCore fuel E th with
      | .ok v tr₁ =>
        match normValCore fuel E v with
        | .ok nf tr₂ => .ok nf (tr₁ ++ tr₂)
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
      | .domainErr => .domainErr
      | .budgetErr => .budgetErr
  termination_by structural fuel => fuel

  /-- Forces and deeply normalizes a list of `ThunkVal`s left-to-right. -/
  def normThunkListCore : Nat → Env → List ThunkVal → EvalResult (List Term)
    | 0, _, _ => .budgetErr
    | fuel + 1, E, ths =>
      match ths with
      | [] => .ok [] []
      | th :: rest =>
        match normThunkCore fuel E th with
        | .ok nf tr₁ =>
          match normThunkListCore fuel E rest with
          | .ok nfs tr₂ => .ok (nf :: nfs) (tr₁ ++ tr₂)
          | .domainErr => .domainErr
          | .budgetErr => .budgetErr
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
  termination_by structural fuel => fuel

  /-- Forces and deeply normalizes closed record fields left-to-right. -/
  def normThunkFieldsCore :
      Nat → Env → List (String × ThunkVal) → EvalResult (List (String × Term))
    | 0, _, _ => .budgetErr
    | fuel + 1, E, fs =>
      match fs with
      | [] => .ok [] []
      | (l, th) :: rest =>
        match normThunkCore fuel E th with
        | .ok nf tr₁ =>
          match normThunkFieldsCore fuel E rest with
          | .ok nfs tr₂ => .ok ((l, nf) :: nfs) (tr₁ ++ tr₂)
          | .domainErr => .domainErr
          | .budgetErr => .budgetErr
        | .domainErr => .domainErr
        | .budgetErr => .budgetErr
  termination_by structural fuel => fuel
end

/-- Evaluates `t` in thunk environment `env` under fuel `fuel`. -/
def evalTraced (E : Env) (fuel : Nat) (env : List ThunkVal) (t : Term) : EvalResult Val :=
  evalCore fuel E env t

/-- Deeply normalizes `t` in the empty local environment under fuel `fuel`. -/
def normTraced (E : Env) (fuel : Nat) (t : Term) : EvalResult Term :=
  normThunkCore fuel E (.delayed t [])

/-- Extracts only the normalized `Term` when `normTraced` succeeds. -/
def evalNorm (E : Env) (fuel : Nat) (t : Term) : Option Term :=
  match normTraced E fuel t with
  | .ok nf _ => some nf
  | _ => none


end Flick.TypeIndex
