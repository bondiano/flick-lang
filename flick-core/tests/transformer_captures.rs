//! Capture flows of transformers under typing by use: a pure callback over
//! a scoped handle uses nothing of it, so it may be held anywhere, and a
//! callback that uses the handle keeps the region in its type
//! (`transformer_captures/mtl.rs`, `effectful_callbacks_keep_their_region_through_transformers`).

use std::slice;
use std::sync::LazyLock;

use flick_core::diagnostics::{Code, Diagnostic, codes};
use flick_core::iface::{self, Interface};
use flick_core::source::SourceMap;
use flick_core::{resolve, syntax, types};

#[path = "transformer_captures/hkt_computed.rs"]
mod hkt_computed;
#[path = "transformer_captures/mtl.rs"]
mod mtl;
#[path = "transformer_captures/owner_providers.rs"]
mod owner_providers;

fn check(text: &str, imported: &[Interface]) -> (Interface, Vec<Diagnostic>) {
    let mut sources = SourceMap::default();
    let file = sources.add("capture.fl", text);
    let parsed = syntax::parse(text, file);
    let mut syntax = resolve::module_syntax(&parsed.tree, text, file);
    // the sources are modules of projects that declare `std`, so they see its prelude
    let prelude = types::std_prelude();
    if prelude.is_some() {
        syntax.import_implicitly(types::STD_PRELUDE, file);
    }
    let module = resolve::Module {
        name: syntax.header.as_ref().expect("module header").name.as_str(),
        file,
        text,
        tree: &parsed.tree,
        syntax: &syntax,
        generated: resolve::NO_GENERATED,
    };
    let lookup = |name: &str| {
        imported
            .iter()
            .chain(types::builtins())
            .chain(prelude)
            .find(|i| i.module == name)
            .cloned()
    };
    let (mut interface, mut diagnostics) = resolve::resolve(&module, &lookup);
    diagnostics.extend(parsed.diagnostics);
    diagnostics.extend(types::check(
        &module,
        &lookup,
        types::builtins(),
        types::Options {
            local: &|_| true,
            limits: types::Limits::default(),
            no_let_assert: false,
            thresholds: types::Thresholds::default(),
            watched: types::Watched::none(),
            stages_by_class: false,
            foreign_backend: types::ForeignBackendSpec::default_js(),
            validate_foreign_metadata: true,
            native_overrides: None,
            plugin_attributes: &[],
        },
        &mut interface,
    ));
    diagnostics.retain(|d| !d.unnecessary());
    (interface, diagnostics)
}

fn library() -> &'static Interface {
    static LIBRARY: LazyLock<Interface> = LazyLock::new(|| {
        let (interface, diagnostics) = check(
            include_str!("../../tests/check/pass/regions/transformers.fl"),
            &[],
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let encoded = iface::write(&interface).expect("publishable interface");
        let decoded = iface::read(encoded.as_bytes(), "App.Transformers").expect("round trip");
        assert_eq!(
            iface::write(&decoded).expect("publishable interface"),
            encoded
        );
        assert_eq!(
            iface::fingerprint(&decoded).expect("publishable fingerprint"),
            iface::fingerprint(&interface).expect("publishable fingerprint")
        );
        decoded
    });
    &LIBRARY
}

const CONSUMER: &str = "module App.Consumer exposing (..)\n\
import App.Transformers exposing (..)\n\
type Handle (s : Region)\n\
type error OpenError = OpenError String\n\
service Files =\n  open_scoped : forall s. Unit ->{Scope s; OpenError} Handle s\n\
touch : forall s. Handle s -> Float\n\
let touch handle =\n  ignore handle\n  1\n\n";

fn consumer(body: &str) -> Vec<Diagnostic> {
    check(&format!("{CONSUMER}{body}"), slice::from_ref(library())).1
}

/// Holding a pure callback past its `scope` uses nothing of it: such a
/// program is accepted.
fn accepts(body: &str) {
    let diagnostics = consumer(body);
    assert!(diagnostics.is_empty(), "{body}\n{diagnostics:?}");
}

fn rejects(body: &str, allowed: &[Code]) {
    let diagnostics = consumer(body);
    assert!(
        diagnostics.iter().any(|d| allowed.contains(&d.code)),
        "{body}\n{diagnostics:?}"
    );
    assert!(
        diagnostics.iter().all(|d| allowed.contains(&d.code)),
        "unexpected diagnostic: {diagnostics:?}"
    );
}

#[test]
fn nominal_transformers_and_zero_bounds_round_trip() {
    let interface = library();
    let zero = interface
        .find(iface::Namespace::Value, "zero")
        .expect("zero");
    assert!(zero.scheme.as_ref().expect("type").contains(&mut |t| {
        matches!(t, types::Type::Bounded { captures, .. }
            if **captures == types::Type::empty_row())
    }));
    let diagnostics = consumer(
        r"inside : Unit ->{Files; OpenError} Float
let inside () =
  scope {
    let handle = Files.open_scoped ()
    let wrapped = Callback (fun () -> touch handle)
    match wrapped with
    | Callback callback -> callback ()
  }
",
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn an_extracted_pure_callback_may_leave_through_an_imported_constructor() {
    accepts(
        r"leak : Unit ->{Files; OpenError} Unit -> Float
let leak () =
  scope {
    let handle = Files.open_scoped ()
    match Callback (fun () -> touch handle) with
    | Callback callback -> callback
  }
",
    );
    accepts(
        r"leak : Unit ->{Files; OpenError} Callback
let leak () =
  scope {
    let handle = Files.open_scoped ()
    match Callback (fun () -> touch handle) with
    | Callback callback -> Callback callback
  }
",
    );
}

#[test]
fn partial_map2_and_transformed_computations_may_hold_pure_callbacks() {
    accepts(
        r"leak : Unit ->{Files; OpenError} Identity Unit -> Identity (Unit -> Float)
let leak () =
  scope {
    let handle = Files.open_scoped ()
    map2 (fun callback _ -> callback) (Identity (fun () -> touch handle))
  }
",
    );
    accepts(
        r"leak : Unit ->{Files; OpenError} ReaderT Unit Identity Float
let leak () =
  scope {
    let handle = Files.open_scoped ()
    ReaderT (fun () -> Identity (touch handle))
  }
",
    );
    accepts(
        r"leak : Unit ->{Files; OpenError} MaybeT (StateT Float (ReaderT Unit Identity)) Float
let leak () =
  scope {
    let handle = Files.open_scoped ()
    MaybeT (StateT (fun initial -> ReaderT (fun () -> Identity (Some (touch handle), initial))))
  }
",
    );
}

#[test]
fn a_zero_bound_cannot_narrow_generic_or_concrete_capture_data() {
    // `a` may stand for a `Handle s`, which the next program cannot narrow
    rejects(
        "narrow : forall a. a -> a^{}\nlet narrow value = value\n",
        &[codes::G001],
    );
    rejects(
        "narrow : forall s. Handle s -> (Handle s)^{}\nlet narrow value = value\n",
        &[codes::G001],
    );
    // `Handle s` is opaque and not `Send`, so a closure capturing it holds
    // owner-local storage and cannot fit `a^{}`; a closed closure still fits
    rejects(
        r"inside : Unit ->{Files; OpenError} Unit
let inside () =
  scope {
    let handle = Files.open_scoped ()
    ignore (zero (fun () -> touch handle))
  }
",
        &[codes::G001],
    );
    accepts("closed : Unit -> Unit\nlet closed () = ignore (zero (fun () -> 1))\n");
}

#[test]
fn unqualified_data_patterns_do_not_claim_generic_payloads_are_capture_free() {
    let spawn_hidden = |context: &str| {
        format!(
            r"report : Failure none ->{{}} Unit
let report _ = ()
spawn_hidden : forall s a. {context}Fiber.Owner s -> Identity a ->{{}} Unit
let spawn_hidden owner (Identity value) =
  ignore (Fiber.spawn owner report (task {{ ignore value }}))
"
        )
    };
    // the payload may be a cell, which only its owner may use
    rejects(&spawn_hidden(""), &[codes::T120]);
    accepts(&spawn_hidden("Send a => "));
}

#[test]
fn curried_callback_stages_inherit_their_outer_environment() {
    let (_, diagnostics) = check(
        r"module App.Curried exposing (..)
apply_curried : forall c a. (Float -> a -> Float)^c -> a -> Float
let apply_curried f value = f 0 value
through_callback : forall c a. (a -> Float)^c -> a -> Float
let through_callback f value = apply_curried (fun _ x -> f x) value
",
        &[],
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn error_payloads_inspect_specialized_fields_not_constructor_metadata() {
    let source = r"module App.Errors exposing (..)
type Box a = Box (Option a)
type alias Detail a = Box a
type error CopyError = CopyError { details : Detail String; label : Option String }
";
    let (_, diagnostics) = check(source, &[]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let (_, diagnostics) = check(
        &format!("{source}type error LiveError = LiveError (Box (Ref Float))\n"),
        &[],
    );
    assert!(
        diagnostics.iter().any(|d| d.code == codes::E005),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics.iter().all(|d| d.code == codes::E005),
        "{diagnostics:?}"
    );
}

#[test]
fn pure_function_dependencies_need_send_but_no_child_lifetime() {
    let body = r"report : Failure none ->{} Unit
let report _ = ()
spawn_none : forall s a. Fiber.Owner s -> (Option a -> Float)^{} ->{} Unit
let spawn_none owner f =
  ignore (Fiber.spawn owner report (task { ignore (f None) }))
";
    accepts(body);
    rejects(&body.replace("^{}", ""), &[codes::T120]);
}

#[test]
fn a_zero_bound_on_a_pure_stage_says_nothing() {
    // a bare arrow admits owner-local storage, so calling a pure function
    // still needs nothing of `c`'s regions
    let (_, diagnostics) = check(
        r"module App.ExplicitZero exposing (..)
erase : forall c. (Unit -> Float)^c -> Unit -> Float
let erase f () = f ()
",
        &[],
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    // `^c` admits owner-local storage while `^{}` rules it out
    let (_, diagnostics) = check(
        r"module App.ExplicitZero exposing (..)
erase : forall c. (Unit -> Float)^c -> (Unit -> Float)^{}
let erase f () = f ()
",
        &[],
    );
    assert!(
        diagnostics.iter().any(|d| d.code == codes::G001)
            && diagnostics.iter().all(|d| d.code == codes::G001),
        "{diagnostics:?}"
    );
}

#[test]
fn generic_identity_cannot_widen_mutable_payload_qualifiers() {
    for (input, output) in [
        ("Ref ((Option a)^c)", "Ref (Option a)"),
        ("Ref ((Option a)^c)", "Ref ((Option a)^{})"),
        ("Ref (a^c)", "Ref a"),
        ("Ref (a^c)", "Ref (a^{})"),
    ] {
        let source = format!(
            r"module App.MutablePayload exposing (..)
forward : forall a. a -> a
let forward value = value
narrow : forall c a. {input} -> {output}
let narrow cell = forward cell
"
        );
        let (_, diagnostics) = check(&source, &[]);
        assert!(!diagnostics.is_empty(), "{input} -> {output}");
        assert!(
            diagnostics
                .iter()
                .all(|d| [codes::G001, codes::G002, codes::T003, codes::T008].contains(&d.code)),
            "{input} -> {output}: {diagnostics:?}"
        );
    }
}

#[test]
fn generic_identity_preserves_unchanged_mutable_and_immutable_bounds() {
    let (_, diagnostics) = check(
        r"module App.PreservedPayload exposing (..)
forward : forall a. a -> a
let forward value = value
keep_option_ref : forall c a. Ref ((Option a)^c) -> Ref ((Option a)^c)
let keep_option_ref cell = forward cell
keep_value_ref : forall c a. Ref (a^c) -> Ref (a^c)
let keep_value_ref cell = forward cell
keep_option : forall c a. (Option a)^c -> (Option a)^c
let keep_option value = forward value
keep_value : forall c a. a^c -> a^c
let keep_value value = forward value
",
        &[],
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn generic_identity_cannot_hide_a_concrete_region_under_a_value_bound() {
    let (_, diagnostics) = check(
        r"module App.ConcretePayload exposing (..)
type Handle (s : Region)
forward : forall a. a -> a
let forward value = value
narrow : forall s. (Option (Handle s))^{s} -> (Option (Handle s))^{}
let narrow value = forward value
",
        &[],
    );
    assert!(!diagnostics.is_empty());
    assert!(
        diagnostics
            .iter()
            .all(|d| [codes::G001, codes::G002].contains(&d.code)),
        "{diagnostics:?}"
    );
}

#[test]
fn capture_unions_choose_an_unblocked_tail_independently_of_order() {
    for union in ["c + d", "d + c"] {
        for union_first in [true, false] {
            for close_d in [false, true] {
                let combined = format!("(Unit -> Float)^({union})");
                let consumers = "((Unit -> Float)^c -> Float) -> ((Unit -> Float)^d -> Float)";
                let accept_d = if close_d {
                    "bounded"
                } else {
                    "(fun callback -> callback ())"
                };
                let (parameters, arguments) = if union_first {
                    (
                        format!("{combined} -> {consumers} -> Float"),
                        format!("(fun () -> touch handle) bounded {accept_d}"),
                    )
                } else {
                    (
                        format!("{consumers} -> {combined} -> Float"),
                        format!("bounded {accept_d} (fun () -> touch handle)"),
                    )
                };
                let source = format!(
                    r"module App.UnionBounds exposing (..)
type Handle (s : Region)
touch : forall s. Handle s -> Float
let touch handle =
  ignore handle
  1
bounded : forall r. (Unit -> Float)^{{r}} -> Float
let bounded callback = callback ()
accept_union : forall c d. {parameters}
let accept_union _ _ _ = 0
inside : forall s. Handle s -> Float
let inside handle = accept_union {arguments}
"
                );
                let (_, mut diagnostics) = check(&source, &[]);
                // the callbacks whose captures are the subject: T097 would shorten them
                diagnostics.retain(|d| d.code != codes::T097);
                let case = format!("{union}, union_first={union_first}, close_d={close_d}");
                // A fixed region bounds each tail without prohibiting owner-local
                // storage. A pure callback uses no region of the handle.
                assert!(diagnostics.is_empty(), "{case}: {diagnostics:?}");
                let closed = source.replace("forall r. (Unit -> Float)^{r}", "(Unit -> Float)^{}");
                let (_, diagnostics) = check(&closed, &[]);
                assert!(
                    diagnostics.iter().any(|d| d.code == codes::G001)
                        && diagnostics
                            .iter()
                            .all(|d| [codes::G001, codes::T097].contains(&d.code)),
                    "{case}: {diagnostics:?}"
                );
            }
        }
    }
}

#[test]
fn a_value_bound_on_a_pure_function_says_nothing() {
    let (_, diagnostics) = check(
        r"module App.FunctionSlot exposing (..)
choose_value : forall c a. a -> (a^c -> a)^c
let choose_value exemplar =
  ignore exemplar
  fun value -> value
bad : forall c. (Unit -> Float)^c -> Unit -> Float
let bad read = choose_value (fun () -> 0) (fun () -> read ())
",
        &[],
    );
    // what a pure function returns is used by no stage that needs a region
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    accepts(
        r"get_fn : StateT (Unit -> Float) Identity (Unit -> Float)
let get_fn = StateT (fun initial -> Identity (initial, initial))
unit : StateT (Unit -> Float) Identity Unit
let unit = pure ()
deferred : StateT (Unit -> Float) Identity (Eff none none Float)
let deferred = do { f <- get_fn and _ <- unit; pure (task { f () }) }
erase : forall c. (Unit -> Float)^c -> Eff none none Float
let erase read =
  let Identity (later, _) = state deferred (fun () -> read ())
  later
",
    );
    accepts(
        r"get_closed : StateT ((Unit -> Float)^{}) Identity ((Unit -> Float)^{})
let get_closed = StateT (fun initial -> Identity (initial, initial))
unit_closed : StateT ((Unit -> Float)^{}) Identity Unit
let unit_closed = pure ()
deferred_closed : StateT ((Unit -> Float)^{}) Identity ((Eff none none Float)^{})
let deferred_closed = do { f <- get_closed and _ <- unit_closed; pure (task { f () }) }
",
    );
    // a bare arrow admits owner-local storage, so closing over it cannot fit `^{}`
    rejects(
        r"get_fn : StateT (Unit -> Float) Identity (Unit -> Float)
let get_fn = StateT (fun initial -> Identity (initial, initial))
unit : StateT (Unit -> Float) Identity Unit
let unit = pure ()
deferred : StateT (Unit -> Float) Identity ((Eff none none Float)^{})
let deferred = do { f <- get_fn and _ <- unit; pure (task { f () }) }
",
        &[codes::G001],
    );
}

#[test]
fn inference_preserves_qualified_mutable_type_arguments() {
    let (_, diagnostics) = check(
        r"module App.RefSlot exposing (..)
forward_ref : forall a. Ref a -> Ref a
let forward_ref value = value
widen : forall c a. Ref (a^c) -> Ref a
let widen value = forward_ref value
",
        &[],
    );
    assert!(
        diagnostics.iter().any(|d| d.code == codes::T003),
        "{diagnostics:?}"
    );
    let (_, diagnostics) = check(
        r"module App.RefSlot exposing (..)
forward_ref : forall a. Ref a -> Ref a
let forward_ref value = value
keep : forall c a. Ref (a^c) -> Ref (a^c)
let keep value = forward_ref value
",
        &[],
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn constructor_capture_binders_do_not_shadow_payload_quantifiers() {
    let diagnostics = consumer(
        r"type PolyCallback = PolyCallback (forall captures. Float -> Float)
inside : Unit ->{Files; OpenError} Float
let inside () =
  scope {
    let handle = Files.open_scoped ()
    match PolyCallback (fun _ -> touch handle) with
    | PolyCallback callback -> callback 0
  }
",
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn a_task_that_reads_a_cell_uses_nothing_it_holds() {
    for receiver in ["ref", "wide"] {
        let alias = if receiver == "wide" {
            "wide : (Ref a)^c\n  let wide = ref\n  "
        } else {
            ""
        };
        let bare = format!(
            r"module App.RefCapacity exposing (..)
import Ref
unsafe : forall c a. a^c -> a^{{}} ->{{State}} Eff {{State}} none Unit
let unsafe full empty =
  let ref = Ref.make empty
  {alias}Ref.set {receiver} full
  task {{ ignore (Ref.get ref) }}
"
        );
        let (_, diagnostics) = check(&bare, &[]);
        // the task reads the cell and uses nothing of `c`'s regions
        assert!(diagnostics.is_empty(), "{receiver}: {diagnostics:?}");

        // a task that captures a `Ref` still holds owner-local storage and
        // cannot fit `^{}`
        let closed = format!(
            r"module App.RefCapacity exposing (..)
import Ref
unsafe : forall c a. a^c -> a^{{}} ->{{State}} (Eff {{State}} none Unit)^{{}}
let unsafe full empty =
  let ref = Ref.make empty
  {alias}Ref.set {receiver} full
  task {{ ignore (Ref.get ref) }}
"
        );
        let (_, diagnostics) = check(&closed, &[]);
        assert!(
            diagnostics.iter().any(|d| d.code == codes::G001)
                && diagnostics.iter().all(|d| d.code == codes::G001),
            "{receiver}: {diagnostics:?}"
        );
    }
}

#[test]
fn recursive_copy_data_does_not_retain_a_mapping_callbacks_captures() {
    let (_, diagnostics) = check(
        r#"module App.JsonData exposing (..)
type Handle (s : Region)
type Value = Text String | Array (List Value) | Object (List (String, Value))
convert : forall s. Handle s -> List String -> Value
let convert handle values =
  Object [("values", Array (List.map (fun text ->
    ignore handle
    Text text) values))]
"#,
        &[],
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}
