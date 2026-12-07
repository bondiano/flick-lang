use std::slice;

use flick_core::diagnostics::{Code, codes};
use flick_core::iface;
use flick_core::types;

use super::check;

const HKT_COMPUTED_LIB: &str = r"module App.HktComputedLib exposing (
  File, Fs, Thunk(..), Identity(..), Truth(..), Verdict(..),
  Choose, Hold, Wrap, WrapF, yes, id_choose, run_thunk,
  wrap_yes, run_wrap, wrap_f, run_wrap_f,
  RunnerQ(..), BareId(..), IdQ(..), RunPick(..)
)

type File (s : Region)

service Fs =
  open : forall s. Unit ->{Scope s} File s
  read : forall s. File s ->{} String

type Thunk a = Thunk (Unit ->{Fs} a)
type Identity a = Identity a
kind Truth = Yes | No
type Verdict (b : Truth) = Verdict

type Choose : Truth -> Type -> Type
type let Choose b a = if b then Thunk a else Identity a

type Hold : Truth -> Type -> Type
type let Hold b x = if b then x else Int

// Opaque ADTs whose constructor fields are a waiting type let or HKT application
opaque type Wrap (b : Truth) a = Wrap (Choose b a)
opaque type WrapF (f : Type -> Type) a = WrapF (f a)

yes : Verdict Yes
let yes = Verdict

id_choose : Verdict b -> (Choose b a)^c -> (Choose b a)^c
let id_choose _ x = x

run_thunk : (Thunk a)^c ->{Fs} a
let run_thunk (Thunk g) = g ()

wrap_yes : (Thunk a)^c -> (Wrap Yes a)^c
let wrap_yes t = Wrap t

run_wrap : (Wrap Yes a)^c ->{Fs} a
let run_wrap (Wrap (Thunk g)) = g ()

wrap_f : (f a)^c -> (WrapF f a)^c
let wrap_f x = WrapF x

run_wrap_f : (WrapF Thunk a)^c ->{Fs} a
let run_wrap_f (WrapF (Thunk g)) = g ()

class RunnerQ (f : Type -> Type) =
  run_q : (f a)^c ->{Fs} a

instance RunnerQ Thunk =
  let run_q (Thunk g) = g ()

class BareId (f : Type -> Type) =
  bare_id : f a -> f a

instance BareId Thunk =
  let bare_id x = x

class IdQ (f : Type -> Type) =
  id_q : (f a)^c -> (f a)^c

instance IdQ Thunk =
  let id_q x = x

class RunPick (b : Truth) =
  run_pick : Verdict b -> (Choose b a)^c ->{Fs} a

instance RunPick Yes =
  let run_pick _ (Thunk g) = g ()
";

const HKT_PASS_CONSUMER: &str = r"module App.HktConsumerPass exposing (..)
import App.HktComputedLib exposing (..)

ok : Unit ->{Fs} String
let ok () =
  scope {
    let f = Fs.open ()
    let a = run_thunk (id_choose yes (Thunk (fun () -> Fs.read f)))
    let b = run_wrap (wrap_yes (Thunk (fun () -> Fs.read f)))
    let c = run_wrap_f (wrap_f (Thunk (fun () -> Fs.read f)))
    let d = run_q (Thunk (fun () -> Fs.read f))
    let e = run_pick yes (Thunk (fun () -> Fs.read f))
    a ++ b ++ c ++ d ++ e
  }
";

#[test]
fn hkt_and_computed_head_hidden_rows_round_trip_through_iface() {
    let (fresh, diagnostics) = check(HKT_COMPUTED_LIB, &[]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");

    // Opaque ADTs whose fields are a waiting `type let` or HKT application
    // must advertise `hidden: true` so importers preserve their hidden rows.
    for name in ["Wrap", "WrapF"] {
        let def = fresh
            .find(iface::Namespace::Type, name)
            .and_then(|e| e.definition.as_ref())
            .expect(name);
        let types::Form::Nominal { hidden, .. } = def.typing() else {
            panic!("expected {name} to export as Form::Nominal");
        };
        assert!(*hidden, "opaque {name} must export hidden = true");
    }

    let encoded = iface::write(&fresh).expect("publishable interface");
    let saved = iface::read(encoded.as_bytes(), "App.HktComputedLib").expect("round trip");
    assert_eq!(iface::write(&saved).expect("re-encode"), encoded);
    assert_eq!(
        iface::fingerprint(&saved).expect("saved fp"),
        iface::fingerprint(&fresh).expect("fresh fp")
    );

    let fail_cases: &[(&str, &[Code])] = &[
        (
            "drop_cap : Verdict b -> (Choose b a)^c -> (Choose b a)^{}\nlet drop_cap _ x = x\n",
            &[codes::G001],
        ),
        (
            "drop_hold : Verdict b -> Hold b (File s) -> (Hold b (File s))^{}\nlet drop_hold _ x = x\n",
            &[codes::G001],
        ),
        (
            "escape_wrap : Unit ->{Fs} Wrap Yes String\nlet escape_wrap () = scope {\n  let f = Fs.open ()\n  wrap_yes (Thunk (fun () -> Fs.read f))\n}\n",
            &[codes::G001],
        ),
        (
            "escape_wrap_f : Unit ->{Fs} WrapF Thunk String\nlet escape_wrap_f () = scope {\n  let f = Fs.open ()\n  wrap_f (Thunk (fun () -> Fs.read f))\n}\n",
            &[codes::G001],
        ),
        (
            "bare_hkt : Unit ->{Fs} String\nlet bare_hkt () = scope {\n  let f = Fs.open ()\n  let Thunk g = bare_id (Thunk (fun () -> Fs.read f))\n  g ()\n}\n",
            &[codes::G001],
        ),
        (
            "escape_hkt : Unit ->{Fs} Thunk String\nlet escape_hkt () = scope {\n  let f = Fs.open ()\n  id_q (Thunk (fun () -> Fs.read f))\n}\n",
            &[codes::G001],
        ),
        (
            "escape_pick : Unit ->{Fs} (Unit ->{Fs} String)\nlet escape_pick () = scope {\n  let f = Fs.open ()\n  let t = Thunk (fun () -> Fs.read f)\n  fun () -> run_pick yes t\n}\n",
            &[codes::G002],
        ),
    ];

    for (mode, imported) in [("fresh", &fresh), ("saved_iface", &saved)] {
        let (_, pass_diags) = check(HKT_PASS_CONSUMER, slice::from_ref(imported));
        assert!(pass_diags.is_empty(), "{mode}: {pass_diags:?}");
        for (snippet, expected) in fail_cases {
            let src = format!(
                "module App.HktConsumerFail exposing (..)\nimport App.HktComputedLib exposing (..)\n{snippet}"
            );
            let (_, diags) = check(&src, slice::from_ref(imported));
            assert!(
                diags.iter().any(|d| expected.contains(&d.code))
                    && diags.iter().all(|d| expected.contains(&d.code)),
                "{mode} mismatch on:\n{snippet}\ngot: {diags:?}"
            );
        }
    }
}
