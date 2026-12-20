//! End-to-end Go codegen and runtime tests for boxed `flickrt.Value` slots in
//! closed ADTs (by-value `A_...`, recursive `*AR_...`, >128B promoted `*AR_...`)
//! and concrete tuples (`Tup_...`), `#2246`.

use flick_backend_go::specialize::SpecializeConfig;

use super::specialize_tests::{build_go_with, find_go_file, run_emitted_go};

const VALUE_SLOT_SRC: &str = r#"module App.Main exposing (main, step_once, run_steps, read_oversized, pair_with_map)

import EqHash
import HashMap
import Host
import List
import Platform

type alias Store = {
  root : HashMap.HashMap EqHash.Canonical String Int;
  cells : HashMap.HashMap EqHash.Canonical Int Int;
  rev : Int
}

type Val =
  | VNil
  | VInt Int
  | VClosure EnvRef Int
  | VPair Val Val
  deriving Show

type EnvRef =
  | ERoot (HashMap.HashMap EqHash.Canonical String Val)
  | EFrame EnvRef Int Val
  deriving Show

type PureRes =
  | POk Val EnvRef Store
  | PErr String Store

type XStep =
  | XTail EnvRef Int Store Bool
  | XRes PureRes

type Oversized =
  | ONone
  | OBig String String String String String String String String String

type DerivedBox =
  | DItem (HashMap.HashMap EqHash.Canonical String Int) String
  | DEmpty
  deriving Show

eval_pair : EnvRef -> Int -> (Val, EnvRef, Int)
let eval_pair env n =
  match env with
  | ERoot _ -> (VInt n, env, n + 1)
  | EFrame p k v ->
      if n % 2 == 0 then (v, p, k + 1)
      else (VInt (n + k), env, n - 1)

step_once : EnvRef -> Int -> Store -> XStep
let step_once env n store =
  if n <= 0 then XRes (POk (VInt store.rev) env store)
  else
    let next_store = { ...store; rev = store.rev + 1 }
    let (v, e2, k) = eval_pair env n
    match v with
    | VInt x -> XTail e2 (n - 1) { ...next_store; rev = next_store.rev + x + k } true
    | VClosure ce tag -> XTail ce (n - 1) { ...next_store; rev = next_store.rev + tag } false
    | VPair _ _ -> XRes (PErr "pair" next_store)
    | VNil -> XRes (PErr "nil" next_store)

run_steps : EnvRef -> Int -> Store -> Int
let rec run_steps env n store =
  match step_once env n store with
  | XTail e k s _ -> run_steps e k s
  | XRes (POk (VInt x) _ _) -> x
  | XRes _ -> -1

poly_id : a -> a
let poly_id x = x

read_oversized : Oversized -> String
let read_oversized o =
  match o with
  | ONone -> "none"
  | OBig a _ _ _ _ _ _ _ i -> a ++ ":" ++ i

pair_with_map : HashMap.HashMap EqHash.Canonical String Int -> Int -> (HashMap.HashMap EqHash.Canonical String Int, Int)
let pair_with_map m n = (m, n + 1)

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let n = List.length (Platform.args ())
  let root_map = HashMap.empty |> HashMap.insert "a" (VInt (5 + n))
  let env = EFrame (ERoot root_map) 3 (VInt (5 + n))
  let st = { root = HashMap.empty |> HashMap.insert "k" 1; cells = HashMap.empty; rev = 0 }
  let res = run_steps env (4 + n) st
  // Generic round-trips through Box_* / As_* for recursive Value-slot ADTs, tuples, and >128B PtrTagged.
  let env_rt = poly_id env
  let eq_same = env == env_rt
  let eq_diff = env == ERoot HashMap.empty
  let tup = pair_with_map st.root (10 + n)
  let tup_rt = poly_id tup
  let eq_tup = tup == tup_rt
  let ov1 = poly_id (if n >= 0 then OBig "s1" "s2" "s3" "s4" "s5" "s6" "s7" "s8" "s9" else ONone)
  let ov0 = poly_id (if n < 0 then OBig "s1" "s2" "s3" "s4" "s5" "s6" "s7" "s8" "s9" else ONone)
  let shown_box = show (DItem st.root "hi")
  let shown_env = show env
  Platform.stdout_line (show (res, eq_same, eq_diff, eq_tup, read_oversized ov1, read_oversized ov0, shown_box, shown_env))
"#;

#[test]
fn adts_and_tuples_with_value_slots_stay_typed_and_roundtrip() {
    for release in [false, true] {
        let (art, diags, _) =
            build_go_with(VALUE_SLOT_SRC, &[], release, &SpecializeConfig::default());
        assert!(diags.is_empty(), "release={release}: {diags:#?}");

        let main_go = find_go_file(&art, "m_App_Main.go");
        let adt_go = find_go_file(&art, "adt_types.go");
        let tup_go = find_go_file(&art, "tuple_types.go");

        // Recursive Val/EnvRef stay *AR_..., PureRes (<=128B) stays A_...,
        // and >128B XStep/Oversized promote to PtrTagged *AR_...
        assert!(
            adt_go.contains("type AR_App_Main__Val struct")
                && adt_go.contains("type AR_App_Main__EnvRef struct")
                && adt_go.contains("type A_App_Main__PureRes struct")
                && adt_go.contains("type AR_App_Main__XStep struct")
                && adt_go.contains("type AR_App_Main__Oversized struct"),
            "release={release} expected typed ADTs (including >128B PtrTagged):\n{adt_go}"
        );
        // Tuples with HashMap or Value-slot ADTs compile to Tup_* structs without []flickrt.Value / flickrt.At.
        assert!(
            tup_go.contains("Tup_val_i32_") && tup_go.contains("Tup_adt_adt_i32_"),
            "release={release} expected typed Value-slot tuples:\n{tup_go}"
        );
        assert!(
            !main_go.contains("flickrt.At(")
                && main_go.contains("func F_App_Main__step_once(")
                && main_go.contains(") *AR_App_Main__XStep {"),
            "release={release} expected typed step_once and zero flickrt.At:\n{main_go}"
        );

        let out = run_emitted_go(&art);
        assert_eq!(
            out.trim(),
            "(28, true, false, true, \"s1:s9\", \"none\", \"DItem (HashMap [(\\\"k\\\", 1)]) \\\"hi\\\"\", \"EFrame (ERoot (HashMap [(\\\"a\\\", VInt 5)])) 3 (VInt 5)\")",
            "release={release}"
        );
    }
}
