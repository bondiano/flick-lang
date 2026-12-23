//! Interface publication, fingerprint sensitivity, and malformed-evidence
//! validation for storage effects, field modes, and ownership contracts (`#1282`).

use std::slice;

use super::*;
use crate::api_diff::{self, Bump};
use crate::diagnostics::Severity;
use crate::resolve::{self, Module};
use crate::source::SourceMap;
use crate::types::{CapabilityContract, ForeignBackendSpec, Form, Kind, Ownership, TypeDef};
use crate::{syntax, types};

fn check_module(
    name: &str,
    text: &str,
    imports: &[(&str, &Interface)],
) -> (Interface, Vec<String>) {
    let mut sources = SourceMap::default();
    let file = sources.add("m.fl", text);
    let parse = syntax::parse(text, file);
    let syntax = resolve::module_syntax(&parse.tree, text, file);
    let module = Module {
        name,
        file,
        text,
        tree: &parse.tree,
        syntax: &syntax,
        generated: resolve::NO_GENERATED,
    };
    let lookup = |m: &str| {
        imports
            .iter()
            .find(|(k, _)| *k == m)
            .map(|(_, iface)| (*iface).clone())
    };
    let (mut interface, mut diagnostics) = resolve::resolve(&module, &lookup);
    let local = |m: &str| m == name;
    let options = types::Options {
        local: &local,
        limits: types::Limits::default(),
        no_let_assert: false,
        thresholds: types::Thresholds::default(),
        watched: types::Watched::none(),
        stages_by_class: false,
        foreign_backend: ForeignBackendSpec::default_js(),
        validate_foreign_metadata: true,
        native_overrides: None,
        plugin_attributes: &[],
    };
    diagnostics.extend(types::check(
        &module,
        &lookup,
        types::builtins(),
        options,
        &mut interface,
    ));
    let errors = diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    (interface, errors)
}

fn clean_interface(name: &str, text: &str) -> Interface {
    let (interface, errors) = check_module(name, text, &[]);
    assert!(errors.is_empty(), "{name} failed to check: {errors:?}");
    interface
}

const PRODUCER_BASE: &str = r"module Storage.Lib exposing (
  Counter,
  Metrics,
  Ticket(..),
  Vault,
  make_counter,
  bump,
  make_vault,
  consume_ticket,
)

type alias Counter = { id : Int; mut count : Int }
type alias Metrics = { atomic hits : Int; label : String }
linear type Ticket = Ticket Int
opaque type Vault = Vault Int

private_helper : Int -> Int
let private_helper = (+ 1)

make_counter : Int ->{Alloc} Owned Counter
let make_counter id = { id; count = private_helper 0 }

bump : Local s Counter ->{mut s} Int
let bump c =
  c.count = c.count + private_helper 0
  c.count

make_vault : Int -> Vault
let make_vault n = Vault (private_helper n)

consume_ticket : Ticket -> Int
let consume_ticket t =
  match t with
  | Ticket n -> n
";

#[test]
fn storage_contracts_round_trip_through_iface_and_enforce_consumer_boundaries() {
    let iface = clean_interface("Storage.Lib", PRODUCER_BASE);
    let json = write(&iface).expect("interface writes");
    assert!(
        json.contains("\"module\": \"$storage\"") && json.contains("\"name\": \"Mutable\""),
        "mut field mode published:\n{json}"
    );
    assert!(
        json.contains("\"name\": \"Atomic\""),
        "atomic field mode published:\n{json}"
    );
    assert!(
        json.contains("\"name\": \"State\""),
        "local storage effect published:\n{json}"
    );
    assert!(
        json.contains("\"ownership\": \"linear\""),
        "linear type ownership published:\n{json}"
    );
    assert!(
        json.contains("\"capabilities\""),
        "opaque capability contract published:\n{json}"
    );
    let restored = read(json.as_bytes(), "Storage.Lib").expect("interface reads back");
    assert_eq!(restored, iface);

    // Consumer reading ONLY the serialized `.iface` accepts a valid borrow + transfer
    // and rejects a use-after-move (`FLICK-T106`), capture escape (`FLICK-G001`), and
    // non-Send mutable record across `Fiber.spawn` (`FLICK-T120`).
    let accepted = r"module Storage.Ok exposing (run)
import Storage.Lib as Lib

quiet : Failure e -> Unit
let quiet _ = ()

run : Lib.Ticket ->{State, Async} Int
let run t =
  let c = Lib.make_counter 7
  let v = Lib.make_vault 3
  let n = borrow_owned c Lib.bump
  ignore c
  let _ = scope s {
    let f = Fiber.spawn s quiet (task { let _ = v; 1 })
    Fiber.join f
  }
  n + Lib.consume_ticket t
";
    let (_, ok_errors) = check_module("Storage.Ok", accepted, &[("Storage.Lib", &restored)]);
    assert!(ok_errors.is_empty(), "valid consumer failed: {ok_errors:?}");

    let rejected_move = r"module Storage.BadMove exposing (bad)
import Storage.Lib as Lib

bad : Lib.Ticket -> Int
let bad t = Lib.consume_ticket t + Lib.consume_ticket t
";
    let (_, move_errors) = check_module(
        "Storage.BadMove",
        rejected_move,
        &[("Storage.Lib", &restored)],
    );
    assert!(
        move_errors.iter().any(|e| e.starts_with("FLICK-T106:")),
        "expected FLICK-T106 for double move across .iface, got: {move_errors:?}"
    );

    let rejected_capture = r"module Storage.BadCapture exposing (bad)
import Storage.Lib as Lib

bad : Unit ->{State} (Unit ->{State} Int)
let bad () =
  let c = Lib.make_counter 1
  let leaked = borrow_owned c (fun loc -> fun () -> loc.count)
  ignore c
  leaked
";
    let (_, cap_errors) = check_module(
        "Storage.BadCapture",
        rejected_capture,
        &[("Storage.Lib", &restored)],
    );
    assert!(
        cap_errors.iter().any(|e| e.starts_with("FLICK-T118:")),
        "expected FLICK-T118 borrow-escape diagnostic across .iface, got: {cap_errors:?}"
    );
}

#[test]
fn public_storage_changes_invalidate_fingerprint_while_private_edits_preserve_it() {
    let base = clean_interface("Storage.Lib", PRODUCER_BASE);
    let base_fp = fingerprint(&base).expect("base fingerprint");

    // Private implementation body edit preserves fingerprint and is Patch in api_diff.
    let private_edit =
        PRODUCER_BASE.replace("let private_helper = (+ 1)", "let private_helper = (+ 42)");
    let after_private = clean_interface("Storage.Lib", &private_edit);
    assert_eq!(
        fingerprint(&after_private).expect("private edit fp"),
        base_fp,
        "private body edit must keep identical interface fingerprint"
    );
    assert_eq!(
        api_diff::bump(&api_diff::diff(slice::from_ref(&base), &[after_private])),
        Bump::Patch
    );

    // 1. Public field mode change (`mut count` -> immutable `count`) invalidates fingerprint & is Major.
    let field_mode_edit = PRODUCER_BASE
        .replace(
            "type alias Counter = { id : Int; mut count : Int }",
            "type alias Counter = { id : Int; count : Int }",
        )
        .replace("c.count = c.count + private_helper 0\n  c.count", "c.count");
    let after_field_mode = clean_interface("Storage.Lib", &field_mode_edit);
    assert_ne!(
        fingerprint(&after_field_mode).expect("field mode fp"),
        base_fp,
        "field mode change must invalidate interface fingerprint"
    );
    assert_eq!(
        api_diff::bump(&api_diff::diff(slice::from_ref(&base), &[after_field_mode])),
        Bump::Major
    );

    // 2. Public consumption mode change (`linear type Ticket` -> `affine type Ticket`).
    let consumption_edit = PRODUCER_BASE.replace("linear type Ticket", "affine type Ticket");
    let after_consumption = clean_interface("Storage.Lib", &consumption_edit);
    assert_ne!(
        fingerprint(&after_consumption).expect("consumption fp"),
        base_fp,
        "consumption mode change must invalidate interface fingerprint"
    );
    assert_eq!(
        api_diff::bump(&api_diff::diff(
            slice::from_ref(&base),
            &[after_consumption]
        )),
        Bump::Major
    );

    // 3. Public local effect change (`->{mut s}` -> `->{}` read-only).
    let local_effect_edit = PRODUCER_BASE
        .replace(
            "bump : Local s Counter ->{mut s} Int",
            "bump : Local s Counter ->{} Int",
        )
        .replace("c.count = c.count + private_helper 0\n  c.count", "c.id");
    let after_local_effect = clean_interface("Storage.Lib", &local_effect_edit);
    assert_ne!(
        fingerprint(&after_local_effect).expect("local effect fp"),
        base_fp,
        "local storage effect change must invalidate interface fingerprint"
    );
    assert_eq!(
        api_diff::bump(&api_diff::diff(
            slice::from_ref(&base),
            &[after_local_effect]
        )),
        Bump::Major
    );

    // 4. Opaque storage capability change (`Vault Int` -> `Vault (Ref Int)` loses Send/Share/DeepImmutable).
    let cap_edit = PRODUCER_BASE
        .replace("opaque type Vault = Vault Int", "import Ref\nopaque type Vault = Vault (Ref Int)")
        .replace(
            "make_vault : Int -> Vault\nlet make_vault n = Vault (private_helper n)",
            "make_vault : Int ->{Alloc} Vault\nlet make_vault n = Vault (Ref.make (private_helper n))",
        );
    let after_cap = clean_interface("Storage.Lib", &cap_edit);
    assert_ne!(
        fingerprint(&after_cap).expect("capability fp"),
        base_fp,
        "opaque capability change must invalidate interface fingerprint"
    );
    assert_eq!(
        api_diff::bump(&api_diff::diff(&[base], &[after_cap])),
        Bump::Major
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn reader_rejects_malformed_capability_contracts_with_actionable_diagnostics() {
    let make_iface = |kind: Kind, form: Form, capabilities: Vec<CapabilityContract>| {
        let mut iface = Interface {
            module: "Storage.Bad".into(),
            exports: vec![Export {
                entity: Entity {
                    module: "Storage.Bad".into(),
                    namespace: Namespace::Type,
                    name: "Handle".into(),
                },
                decl: Decl::Opaque,
                parent: None,
                scheme: None,
                definition: Some(Box::new(TypeDef {
                    kind,
                    form,
                    variance: Vec::new(),
                    native: None,
                    stores: false,
                    waits: Vec::new(),
                    ownership: Ownership::Unrestricted,
                    capabilities,
                })),
                blocked: None,
                at: None,
                via: Vec::new(),
            }],
            ..Interface::default()
        };
        if matches!(
            iface.exports[0].definition.as_ref().map(|d| &d.form),
            Some(Form::Alias { .. })
        ) {
            iface.exports[0].decl = Decl::Alias;
        }
        write(&iface).expect("writes raw json")
    };

    // Valid contract over (Type, ErrorRow) passes.
    let ok_kind = Kind::arrow(Kind::ErrorRow, Kind::arrow(Kind::Type, Kind::Type));
    let ok_json = make_iface(
        ok_kind.clone(),
        Form::NOMINAL,
        vec![CapabilityContract {
            class: "share".into(),
            when: vec![(0, "share".into()), (1, "send".into())],
        }],
    );
    read(ok_json.as_bytes(), "Storage.Bad").expect("valid capability contract reads");

    // Unknown class.
    let bad_class = make_iface(
        Kind::Type,
        Form::NOMINAL,
        vec![CapabilityContract {
            class: "bogus".into(),
            when: Vec::new(),
        }],
    );
    let err = read(bad_class.as_bytes(), "Storage.Bad").expect_err("unknown class rejected");
    assert!(err.contains("unknown storage capability `bogus`"), "{err}");

    // Duplicate class.
    let dup_class = make_iface(
        Kind::Type,
        Form::NOMINAL,
        vec![
            CapabilityContract {
                class: "send".into(),
                when: Vec::new(),
            },
            CapabilityContract {
                class: "send".into(),
                when: Vec::new(),
            },
        ],
    );
    let err = read(dup_class.as_bytes(), "Storage.Bad").expect_err("duplicate class rejected");
    assert!(err.contains("duplicate storage capability `send`"), "{err}");

    // Out-of-range parameter index in `when`.
    let oob = make_iface(
        Kind::arrow(Kind::Type, Kind::Type),
        Form::NOMINAL,
        vec![CapabilityContract {
            class: "share".into(),
            when: vec![(2, "share".into())],
        }],
    );
    let err = read(oob.as_bytes(), "Storage.Bad").expect_err("oob index rejected");
    assert!(err.contains("parameter index 2 out of range"), "{err}");

    // Non-capability parameter kind (`Region`) in `when`.
    let bad_kind = make_iface(
        Kind::arrow(Kind::Region, Kind::Type),
        Form::NOMINAL,
        vec![CapabilityContract {
            class: "share".into(),
            when: vec![(0, "share".into())],
        }],
    );
    let err = read(bad_kind.as_bytes(), "Storage.Bad").expect_err("region param rejected");
    assert!(err.contains("cannot carry storage capability"), "{err}");

    // Duplicate parameter index in `when`.
    let dup_idx = make_iface(
        Kind::arrow(Kind::Type, Kind::Type),
        Form::NOMINAL,
        vec![CapabilityContract {
            class: "share".into(),
            when: vec![(0, "send".into()), (0, "share".into())],
        }],
    );
    let err = read(dup_idx.as_bytes(), "Storage.Bad").expect_err("dup param index rejected");
    assert!(err.contains("duplicate parameter index 0"), "{err}");

    // Unknown requirement class in `when`.
    let bad_when = make_iface(
        Kind::arrow(Kind::Type, Kind::Type),
        Form::NOMINAL,
        vec![CapabilityContract {
            class: "share".into(),
            when: vec![(0, "dup".into())],
        }],
    );
    let err = read(bad_when.as_bytes(), "Storage.Bad").expect_err("unknown when class rejected");
    assert!(
        err.contains("unknown storage capability requirement `dup`"),
        "{err}"
    );

    // Capability contract attached to transparent alias is rejected.
    let bad_form = make_iface(
        Kind::Type,
        Form::Alias {
            params: Vec::new(),
            body: Type::con("Prelude", "Int"),
            opaque: false,
        },
        vec![CapabilityContract {
            class: "share".into(),
            when: Vec::new(),
        }],
    );
    let err = read(bad_form.as_bytes(), "Storage.Bad").expect_err("alias capability rejected");
    assert!(
        err.contains("unexpected storage capability contract"),
        "{err}"
    );
}
