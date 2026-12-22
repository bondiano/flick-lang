use std::sync::LazyLock;

use flick_core::diagnostics::{Code, Diagnostic, Severity, codes};
use flick_core::iface::{self, Interface};

use super::check;

#[path = "mtl_pass.rs"]
mod pass;

fn library() -> &'static [Interface] {
    static LIBRARY: LazyLock<Vec<Interface>> = LazyLock::new(|| {
        let mut interfaces = Vec::new();
        for (name, source) in [
            (
                "Mtl.Classes",
                include_str!("../../../examples/mtl/src/Mtl/Classes.fl"),
            ),
            (
                "Mtl.Identity",
                include_str!("../../../examples/mtl/src/Mtl/Identity.fl"),
            ),
            (
                "Mtl.MaybeT",
                include_str!("../../../examples/mtl/src/Mtl/MaybeT.fl"),
            ),
            (
                "Mtl.StateT",
                include_str!("../../../examples/mtl/src/Mtl/StateT.fl"),
            ),
            (
                "Mtl.ReaderT",
                include_str!("../../../examples/mtl/src/Mtl/ReaderT.fl"),
            ),
            (
                "Mtl.WriterT",
                include_str!("../../../examples/mtl/src/Mtl/WriterT.fl"),
            ),
            (
                "Mtl.ExceptT",
                include_str!("../../../examples/mtl/src/Mtl/ExceptT.fl"),
            ),
        ] {
            let (interface, diagnostics) = check(source, &interfaces);
            assert!(diagnostics.is_empty(), "{name}: {diagnostics:?}");
            let encoded = iface::write(&interface).expect("publishable interface");
            let decoded = iface::read(encoded.as_bytes(), name).expect("MTL interface round trip");
            assert_eq!(
                iface::write(&decoded).expect("publishable interface"),
                encoded,
                "{name}"
            );
            assert_eq!(
                iface::fingerprint(&decoded).expect("publishable fingerprint"),
                iface::fingerprint(&interface).expect("publishable fingerprint")
            );
            interfaces.push(decoded);
        }
        interfaces
    });
    &LIBRARY
}

const CONSUMER: &str = r"module App.Consumer exposing (..)
import Mtl.Classes exposing (..)
import Mtl.Identity as Identity exposing (Identity(..))
import Mtl.MaybeT as MaybeT exposing (MaybeT(..))
import Mtl.StateT as StateT exposing (StateT(..))
import Mtl.ReaderT as ReaderT exposing (ReaderT(..))
import Mtl.WriterT as WriterT exposing (WriterT(..))
import Mtl.ExceptT as ExceptT exposing (ExceptT(..))
import Ref
type alias Log = List (Unit -> Float)
type alias HeldLog (c : CaptureRow) = List ((Unit -> Float)^c)
type Handle (s : Region)
type error OpenError = OpenError String
service Files =
  open_scoped : forall s. Unit ->{Scope s; OpenError} Handle s
touch : forall s. Handle s -> Float
let touch handle =
  ignore handle
  1
consume_log : forall c. HeldLog c -> Float
let consume_log output =
  apply : (Unit -> Float)^c -> Float
  let apply read = read ()
  List.sum (List.map apply output)

";

fn consumer(body: &str) -> Vec<Diagnostic> {
    let mut diagnostics = check(&format!("{CONSUMER}{body}"), library()).1;
    // T097 would shorten the callbacks whose captures are the subject
    diagnostics.retain(|d| d.code != codes::T097);
    diagnostics
}

fn accepts(body: &str) {
    // a lint on how the body is written is not a rejection
    let errors: Vec<_> = consumer(body)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "{body}\n{errors:?}");
}

fn rejects(body: &str, allowed: &[Code]) -> Vec<Diagnostic> {
    let diagnostics = consumer(body);
    assert!(
        diagnostics.iter().any(|d| allowed.contains(&d.code)),
        "{body}\n{diagnostics:?}"
    );
    assert!(
        diagnostics.iter().all(|d| allowed.contains(&d.code)),
        "unexpected diagnostic in {body}\n{diagnostics:?}"
    );
    diagnostics
}

#[test]
fn actual_mtl_interfaces_allow_construction_run_and_consumption_within_scope() {
    accepts(
        r"inside : Unit ->{Files; OpenError} Float
let inside () =
  scope resource {
    let handle = Files.open_scoped ()
    optional : MaybeT Identity Float
    let optional = map (fun _ -> touch handle) (pure ())
    transition : StateT Float Identity Float
    let transition = state (fun old -> (touch handle, old + 1))
    projection : ReaderT Float Identity Float
    let projection = reader (fun environment -> environment + touch handle)
    output : WriterT (HeldLog {resource}) Identity Float
    let output = writer (2, [fun () -> touch handle])
    failed : ExceptT ((Unit -> Float)^{resource}) Identity Float
    let failed = throw_error (fun () -> touch handle)
    let recovered = catch_error (fun read -> pure (read ())) failed
    let maybe_value = match Identity.run (MaybeT.run optional) with
      | None -> 0
      | Some value -> value
    let (state_value, final_state) = Identity.run (StateT.run transition 3)
    let reader_value = Identity.run (ReaderT.run projection 5)
    let ((writer_value, heard), emitted) = Identity.run (WriterT.run (listen output))
    let error_value = match Identity.run (ExceptT.run recovered) with
      | Err read -> read ()
      | Ok value -> value
    let heard_value = match heard with
      | [] -> 0
      | [read, ..._] -> read ()
    let emitted_value = match emitted with
      | [] -> 0
      | [read, ..._] -> read ()
    maybe_value + state_value + final_state + reader_value + writer_value + error_value +
      heard_value + emitted_value
  }
",
    );
}

#[test]
fn a_written_pure_callback_finds_the_writer_instance() {
    // `f` is written `->`; the instance's `w` is bound to it and to `Log`
    accepts(
        "f : Unit -> Float\nlet f = fun () -> 1\n\
         action : WriterT Log Identity Unit\nlet action = tell [f]\n",
    );
}

#[test]
fn a_pure_callback_under_a_capture_row_finds_the_writer_instance() {
    accepts(
        r"inside : Unit ->{Files; OpenError} Float
let inside () =
  scope resource {
    let handle = Files.open_scoped ()
    output : WriterT (HeldLog {resource}) Identity Unit
    let output = tell [fun () -> touch handle]
    ignore output
    0
  }
",
    );
}

#[test]
fn writer_output_of_pure_callbacks_may_leave() {
    for (result, projection) in [
        ("WriterT Log Identity Unit", "action"),
        (
            "Log",
            "let (_, output) = Identity.run (WriterT.run action)\n    output",
        ),
    ] {
        accepts(&format!(
            r"leak : Unit ->{{Files; OpenError}} {result}
let leak () =
  scope {{
    let handle = Files.open_scoped ()
    action : WriterT Log Identity Unit
    let action = tell [fun () -> touch handle]
    {projection}
  }}
"
        ));
    }
}

#[test]
fn except_errors_of_pure_callbacks_may_leave() {
    for (result, projection) in [
        ("ExceptT (Unit -> Float) Identity Unit", "action"),
        (
            "Result (Unit -> Float) Unit",
            "Identity.run (ExceptT.run action)",
        ),
    ] {
        accepts(&format!(
            r"leak : Unit ->{{Files; OpenError}} {result}
let leak () =
  scope {{
    let handle = Files.open_scoped ()
    action : ExceptT (Unit -> Float) Identity Unit
    let action = throw_error (fun () -> touch handle)
    {projection}
  }}
"
        ));
    }
}

/// A runtime error fixes `e` with the `Live` typing by use records in its
/// row; that picks no instance, so `MonadError (ExceptT e m) e` applies.
#[test]
fn except_errors_of_runtime_callbacks_find_their_instance() {
    for error in ["quiet", "fun () -> quiet ()"] {
        accepts(&format!(
            "quiet : Unit ->{{IO}} Float\nlet quiet () = 1\nthrown : Unit ->{{}} Float\n\
             let thrown () =\n  action : ExceptT (Unit ->{{IO}} Float) Identity Float\n  \
             let action = throw_error ({error})\n  ignore action\n  0\n"
        ));
    }
}

#[test]
fn returned_computations_may_hold_pure_callbacks() {
    for (result, action) in [
        (
            "MaybeT Identity (Unit -> Float)",
            "pure (fun () -> touch handle)",
        ),
        (
            "StateT Float Identity Float",
            "state (fun old -> (touch handle, old + 1))",
        ),
        (
            "ReaderT Float Identity Float",
            "reader (fun environment -> environment + touch handle)",
        ),
    ] {
        accepts(&format!(
            r"leak : Unit ->{{Files; OpenError}} {result}
let leak () =
  scope {{
    let handle = Files.open_scoped ()
    {action}
  }}
"
        ));
    }
}

#[test]
fn run_projections_may_hold_pure_callbacks() {
    for (action_type, projection) in [
        (
            "MaybeT Identity (Unit -> Float)",
            "match Identity.run (MaybeT.run action) with\n    | None -> fun () -> 0\n    | Some read -> read",
        ),
        (
            "StateT Float Identity (Unit -> Float)",
            "let (read, _) = Identity.run (StateT.run action 0)\n    read",
        ),
        (
            "ReaderT Unit Identity (Unit -> Float)",
            "Identity.run (ReaderT.run action ())",
        ),
    ] {
        accepts(&format!(
            r"leak : Unit ->{{Files; OpenError}} Unit -> Float
let leak () =
  scope {{
    let handle = Files.open_scoped ()
    action : {action_type}
    let action = pure (fun () -> touch handle)
    {projection}
  }}
"
        ));
    }
}

#[test]
fn listen_projections_may_hold_pure_callbacks() {
    accepts(
        r"leak : Unit ->{Files; OpenError} Log
let leak () =
  scope {
    let handle = Files.open_scoped ()
    action : WriterT Log Identity Unit
    let action = tell [fun () -> touch handle]
    let ((_, heard), _) = Identity.run (WriterT.run (listen action))
    heard
  }
",
    );
    accepts(
        r"leak : Unit ->{Files; OpenError} Log
let leak () =
  scope {
    let handle = Files.open_scoped ()
    action : MaybeT (WriterT Log Identity) Unit
    let action = tell [fun () -> touch handle]
    let (optional, _) = Identity.run (WriterT.run (MaybeT.run (listen action)))
    match optional with
    | None -> []
    | Some (_, heard) -> heard
  }
",
    );
}

#[test]
fn catch_projections_may_hold_pure_callbacks() {
    for (action_type, projection) in [
        (
            "ExceptT (Unit -> Float) Identity (Unit -> Float)",
            "Identity.run (ExceptT.run recovered)",
        ),
        (
            "ReaderT Unit (ExceptT (Unit -> Float) Identity) (Unit -> Float)",
            "Identity.run (ExceptT.run (ReaderT.run recovered ()))",
        ),
    ] {
        accepts(&format!(
            r"leak : Unit ->{{Files; OpenError}} Unit -> Float
let leak () =
  scope {{
    let handle = Files.open_scoped ()
    action : {action_type}
    let action = throw_error (fun () -> touch handle)
    let recovered = catch_error (fun read -> pure read) action
    match {projection} with
    | Err read -> read
    | Ok read -> read
  }}
"
        ));
    }
}

#[test]
fn partially_applied_operations_may_hold_pure_callbacks() {
    for (result, operation) in [
        (
            "(ReaderT (Unit -> Float) Identity Float -> ReaderT (Unit -> Float) Identity Float)",
            "local (fun _ -> fun () -> touch handle)",
        ),
        (
            "(ExceptT String Identity Float -> ExceptT String Identity Float)",
            "catch_error (fun _ -> pure (touch handle))",
        ),
        (
            "(Unit -> Identity Float)",
            "ReaderT.run (ReaderT (fun () -> Identity (touch handle)))",
        ),
    ] {
        accepts(&format!(
            r"leak : Unit ->{{Files; OpenError}} {result}
let leak () =
  scope {{
    let handle = Files.open_scoped ()
    {operation}
  }}
"
        ));
    }
}

#[test]
fn outer_refs_may_store_pure_scoped_actions() {
    accepts(
        r"store : Unit ->{Files, State; OpenError} Unit
let store () =
  empty_action : WriterT Log Identity Unit
  let empty_action = pure ()
  let cell = Ref.make empty_action
  scope {
    let handle = Files.open_scoped ()
    Ref.set cell (tell [fun () -> touch handle])
  }
",
    );
    accepts(
        r"store : Unit ->{Files, State; OpenError} Unit
let store () =
  let cell = Ref.make []
  scope {
    let handle = Files.open_scoped ()
    action : WriterT Log Identity Unit
    let action = tell [fun () -> touch handle]
    let (_, output) = Identity.run (WriterT.run action)
    Ref.set cell output
  }
",
    );
}

#[test]
fn mutable_actual_transformer_payload_bounds_remain_invariant() {
    for payload in [
        "WriterT Log Identity Unit",
        "ExceptT (Unit -> Float) Identity Unit",
    ] {
        rejects(
            &format!(
                r"narrow : forall c. Ref (({payload})^c) -> Ref (({payload})^{{}})
let narrow cell = cell
"
            ),
            &[codes::T003, codes::T008],
        );
    }
}

#[test]
fn pure_transformed_actions_require_send_but_no_child_lifetime() {
    for owner in ["outer", "inner"] {
        let source = format!(
            r"report : Failure none ->{{}} Unit
let report _ = ()
children : Unit ->{{Files; OpenError}} Unit
let children () =
  scope outer {{
    scope inner {{
      let handle = Files.open_scoped ()
      action : WriterT (HeldLog {{inner}}) Identity Unit
      let action = tell [fun () -> touch handle]
      ignore (Fiber.spawn {owner} report (task {{
        let (_, output) = Identity.run (WriterT.run action)
        ignore (consume_log output)
      }}))
    }}
  }}
"
        );
        // HeldLog's open qualifier admits owner-local storage. An explicitly
        // closed callback is sendable even when the child belongs to outer.
        rejects(&source, &[codes::T120]);
        accepts(&source.replace("HeldLog {inner}", "List ((Unit -> Float)^{})"));
    }
}

#[test]
fn every_generic_lift_may_hold_pure_callbacks() {
    for (transformed, qualified, observation) in [
        (
            "MaybeT Identity (Unit -> Float)",
            "MaybeT Identity ((Unit -> Float)^{resource})",
            "match Identity.run (MaybeT.run action) with\n    | None -> 0\n    | Some read -> read ()",
        ),
        (
            "StateT Float Identity (Unit -> Float)",
            "StateT Float Identity ((Unit -> Float)^{resource})",
            "let (read, _) = Identity.run (StateT.run action 0)\n    read ()",
        ),
        (
            "ReaderT Unit Identity (Unit -> Float)",
            "ReaderT Unit Identity ((Unit -> Float)^{resource})",
            "(Identity.run (ReaderT.run action ())) ()",
        ),
        (
            "WriterT (List String) Identity (Unit -> Float)",
            "WriterT (List String) Identity ((Unit -> Float)^{resource})",
            "let (read, _) = Identity.run (WriterT.run action)\n    read ()",
        ),
        (
            "ExceptT String Identity (Unit -> Float)",
            "ExceptT String Identity ((Unit -> Float)^{resource})",
            "match Identity.run (ExceptT.run action) with\n    | Err _ -> 0\n    | Ok read -> read ()",
        ),
    ] {
        for escapes in [false, true] {
            let result = if escapes { transformed } else { "Float" };
            let projection = if escapes { "action" } else { observation };
            // a pure callback says nothing of the handle it holds
            let action_type = transformed;
            let _ = qualified;
            let source = format!(
                r"observe : Unit ->{{Files; OpenError}} {result}
let observe () =
  scope resource {{
    let handle = Files.open_scoped ()
    action : {action_type}
    let action = lift (Identity (fun () -> touch handle))
    {projection}
  }}
"
            );
            accepts(&source);
        }
    }
}

/// A callback that uses the handle, not only holds it, keeps the handle's
/// region in its type through every transformer: used inside the `scope`
/// it is accepted, and leaving the scope it is rejected.
#[test]
fn effectful_callbacks_keep_their_region_through_transformers() {
    let read = "read_handle : forall s. Handle s ->{IO} Float\n\
                foreign effect read_handle from \"./x.js\" \"read\"\n  retention call\n";
    // the callback written first: the operations take its type
    let log = "read_fn : (Unit ->{IO} Float)^{resource}\n    \
               let read_fn = fun () -> read_handle handle\n    ";
    for (held, bare, made) in [
        (
            "WriterT (List ((Unit ->{IO} Float)^{resource})) Identity Unit",
            "WriterT (List (Unit ->{IO} Float)) Identity Unit",
            "tell [read_fn]",
        ),
        (
            "ExceptT ((Unit ->{IO} Float)^{resource}) Identity Float",
            "ExceptT (Unit ->{IO} Float) Identity Float",
            "throw_error read_fn",
        ),
        (
            "StateT Float Identity ((Unit ->{IO} Float)^{resource})",
            "StateT Float Identity (Unit ->{IO} Float)",
            "state (fun old -> (read_fn, old))",
        ),
        (
            "ReaderT Float Identity ((Unit ->{IO} Float)^{resource})",
            "ReaderT Float Identity (Unit ->{IO} Float)",
            "reader (fun _ -> read_fn)",
        ),
        (
            "MaybeT Identity ((Unit ->{IO} Float)^{resource})",
            "MaybeT Identity (Unit ->{IO} Float)",
            "pure read_fn",
        ),
    ] {
        accepts(&format!(
            "{read}inside : Unit ->{{Files; OpenError}} Float\n\
             let inside () =\n  scope resource {{\n    let handle = Files.open_scoped ()\n    \
             {log}action : {held}\n    let action = {made}\n    ignore action\n    0\n  }}\n"
        ));
        // the bare type keeps nothing live: a mismatch (T003) or a use
        // outside the region (G001, G002)
        rejects(
            &format!(
                "{read}leak : Unit ->{{Files; OpenError}} {bare}\n\
                 let leak () =\n  scope resource {{\n    let handle = Files.open_scoped ()\n    \
                 {log}action : {held}\n    let action = {made}\n    action\n  }}\n"
            ),
            &[codes::G001, codes::G002, codes::T003],
        );
    }
}
