//! Tests verifying that service/error/capture/ownership edits with identical lowered `IrType`
//! and portable `Program` layout yield distinct `SemanticSidecar` contracts while legacy
//! consumers continue reading `Program` unchanged.

use std::path::Path;

use flick_ir::{ItemKind, Program};

use super::{check_fixture_errors, materialize_fixture};
use crate::diagnostics::codes;
use crate::ir;
use crate::ir::identity::{DecodeLimits, SemanticSidecar, validate_sidecar};

const SERVICE_AND_CAPTURE_V1: &str = "\
module App.Api exposing (..)

service Alpha =
  ping : Unit ->{} Unit

service Beta =
  ping : Unit ->{} Unit

type error Miss = Miss
type error Gone = Gone

/// Calls under Alpha.
with_service : Int ->{Alpha} Int
let with_service x = x

/// Fails with Miss.
with_error : Int ->{; Miss} Int
let with_error x = x

/// Preserves capture s.
with_capture : (Int -> Int)^{s} -> (Int -> Int)^{t} -> (Int -> Int)^{s}
let with_capture f _ = f

/// Unrestricted identity.
with_ownership : forall a. a -> a
let with_ownership x = x

helper : Int -> Int
let helper n = n + 1
";

fn value_ir_signature(
    program: &Program,
    module_name: &str,
    fn_name: &str,
) -> (Vec<String>, String) {
    let module = program
        .modules
        .iter()
        .find(|m| m.name == module_name)
        .expect("module in program");
    module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Value {
                name,
                type_params,
                ty: Some(ty),
                ..
            } if name == fn_name => Some((type_params.clone(), ty.to_string())),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing `{module_name}.{fn_name}`"))
}

fn assert_erased_edit(
    base_prog: &Program,
    base_sidecar: &SemanticSidecar,
    edited_src: &str,
    fn_name: &str,
    expect_same_body: bool,
) {
    let root = Path::new("/workspace/erasure");
    let (_, _, edited_prog, edited_sidecar) = materialize_fixture(
        root,
        "workspace:erasure",
        &[("src/App/Api.fl", edited_src)],
        &["src/App/Api.fl"],
    );
    validate_sidecar(&edited_prog, &edited_sidecar).expect("edited sidecar validates");

    assert_eq!(
        value_ir_signature(base_prog, "App.Api", fn_name),
        value_ir_signature(&edited_prog, "App.Api", fn_name),
        "{fn_name}: edit must keep identical lowered IrType layout"
    );
    let c1 = base_sidecar
        .contracts()
        .module("App.Api")
        .expect("base App.Api contracts");
    let c2 = edited_sidecar
        .contracts()
        .module("App.Api")
        .expect("edited App.Api contracts");
    assert_ne!(c1.exposed_interface_hash, c2.exposed_interface_hash);
    let d1 = c1
        .declaration_by_name(fn_name)
        .expect("base declaration contract");
    let d2 = c2
        .declaration_by_name(fn_name)
        .expect("edited declaration contract");
    assert_ne!(d1.interface_hash, d2.interface_hash);
    assert_ne!(d1.type_hash, d2.type_hash);
    if expect_same_body {
        assert_eq!(
            base_sidecar
                .bodies()
                .by_def(&d1.def_id)
                .expect("base body")
                .body_hash,
            edited_sidecar
                .bodies()
                .by_def(&d2.def_id)
                .expect("edited body")
                .body_hash,
        );
    }

    let cbor = edited_prog.to_cbor();
    assert_eq!(
        Program::from_cbor(&cbor).expect("legacy CBOR decode"),
        edited_prog
    );
    let json = edited_prog.to_json();
    assert_eq!(
        Program::from_json(&json).expect("legacy JSON decode"),
        edited_prog
    );
}

#[test]
fn service_error_capture_and_ownership_edits_preserve_ir_layout_but_change_sidecar_contracts() {
    let root = Path::new("/workspace/erasure");
    let (_, _, prog_v1, sidecar_v1) = materialize_fixture(
        root,
        "workspace:erasure",
        &[("src/App/Api.fl", SERVICE_AND_CAPTURE_V1)],
        &["src/App/Api.fl"],
    );
    validate_sidecar(&prog_v1, &sidecar_v1).expect("v1 sidecar validates");

    let src_service = SERVICE_AND_CAPTURE_V1.replace(
        "with_service : Int ->{Alpha} Int",
        "with_service : Int ->{Beta} Int",
    );
    assert_erased_edit(&prog_v1, &sidecar_v1, &src_service, "with_service", true);

    let src_capture = SERVICE_AND_CAPTURE_V1.replace(
        "with_capture : (Int -> Int)^{s} -> (Int -> Int)^{t} -> (Int -> Int)^{s}\nlet with_capture f _ = f",
        "with_capture : (Int -> Int)^{s} -> (Int -> Int)^{t} -> (Int -> Int)^{t}\nlet with_capture _ g = g",
    );
    assert_erased_edit(&prog_v1, &sidecar_v1, &src_capture, "with_capture", false);

    let src_error = SERVICE_AND_CAPTURE_V1.replace(
        "with_error : Int ->{; Miss} Int",
        "with_error : Int ->{; Gone} Int",
    );
    assert_erased_edit(&prog_v1, &sidecar_v1, &src_error, "with_error", true);

    let src_own = SERVICE_AND_CAPTURE_V1.replace(
        "with_ownership : forall a. a -> a",
        "with_ownership : forall (linear a). a -> a",
    );
    assert_erased_edit(&prog_v1, &sidecar_v1, &src_own, "with_ownership", true);
}

#[test]
fn provider_error_row_edit_keeps_identical_program_bytes_changes_sidecar_and_breaks_caller_check() {
    let root = Path::new("/workspace/t11");
    let base_v1 = "\
module App.Base exposing (Miss, Gone, read)

type error Miss = Miss
type error Gone = Gone

read : Int ->{; Miss} Int
let read x = x
";
    let base_v2 = base_v1.replace("read : Int ->{; Miss} Int", "read : Int ->{; Gone} Int");
    let caller = "\
module App.Use exposing (use_read)

import App.Base exposing (Miss, read)

use_read : Int ->{; Miss} Int
let use_read x = read x
";

    let (_, _, prog_v1, sidecar_v1) = materialize_fixture(
        root,
        "workspace:t11",
        &[("src/App/Base.fl", base_v1), ("src/App/Use.fl", caller)],
        &["src/App/Use.fl"],
    );
    validate_sidecar(&prog_v1, &sidecar_v1).expect("t11 v1 validates");

    let (_, _, base_prog_1, base_sidecar_1) = materialize_fixture(
        root,
        "workspace:t11",
        &[("src/App/Base.fl", base_v1)],
        &["src/App/Base.fl"],
    );
    let (_, _, base_prog_2, base_sidecar_2) = materialize_fixture(
        root,
        "workspace:t11",
        &[("src/App/Base.fl", &base_v2)],
        &["src/App/Base.fl"],
    );
    assert_eq!(
        base_prog_1.to_cbor(),
        base_prog_2.to_cbor(),
        "Miss -> Gone edit produces byte-for-byte identical portable Program CBOR"
    );
    assert_ne!(
        base_sidecar_1
            .contracts()
            .module("App.Base")
            .expect("v1 App.Base")
            .exposed_interface_hash,
        base_sidecar_2
            .contracts()
            .module("App.Base")
            .expect("v2 App.Base")
            .exposed_interface_hash,
    );
    assert_ne!(
        base_sidecar_1
            .semantic_fact_hash()
            .expect("v1 semantic_fact_hash"),
        base_sidecar_2
            .semantic_fact_hash()
            .expect("v2 semantic_fact_hash"),
    );

    let errors = check_fixture_errors(
        root,
        &[("src/App/Base.fl", &base_v2), ("src/App/Use.fl", caller)],
        &["src/App/Use.fl"],
    );
    assert!(
        errors.contains(&codes::E002),
        "expected FLICK-E002 when provider changes error row Miss -> Gone, got {errors:?}"
    );
}

#[test]
fn legacy_program_bytes_are_preserved_and_private_or_comment_edits_isolate_projections() {
    let root = Path::new("/workspace/isolation");
    let source_v1 = "\
module App.Iso exposing (public_fn)

/// Public doc.
public_fn : Int -> Int
let public_fn x = secret (x + 1)

secret : Int -> Int
let secret n = (n * 2) + 1
";
    let (sources, compilation, program, sidecar_v1) = materialize_fixture(
        root,
        "workspace:iso",
        &[("src/App/Iso.fl", source_v1)],
        &["src/App/Iso.fl"],
    );
    validate_sidecar(&program, &sidecar_v1).expect("v1 validates");

    let legacy_modules: Vec<ir::Module> = compilation
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .collect();
    let own: Vec<&str> = compilation
        .modules
        .iter()
        .map(|m| m.name.as_str())
        .collect();
    let legacy_program = Program::new(
        "flick test",
        legacy_modules,
        ir::lang_items_of(&own),
        &|f| sources.get(f).path.clone(),
    );
    assert_eq!(program.to_cbor(), legacy_program.to_cbor());
    assert_eq!(program.to_json(), legacy_program.to_json());

    let source_comment = "\
module App.Iso exposing (public_fn)

/// Reworded public doc with extra whitespace.

public_fn : Int -> Int
let public_fn x = secret (x + 1)

secret : Int -> Int
let secret n = (n * 2) + 1
";
    let (_, _, prog_comment, sidecar_comment) = materialize_fixture(
        root,
        "workspace:iso",
        &[("src/App/Iso.fl", source_comment)],
        &["src/App/Iso.fl"],
    );
    validate_sidecar(&prog_comment, &sidecar_comment).expect("comment edit validates");
    assert_eq!(
        sidecar_v1
            .semantic_fact_hash()
            .expect("v1 semantic_fact_hash"),
        sidecar_comment
            .semantic_fact_hash()
            .expect("comment semantic_fact_hash"),
        "comment/formatting edits must preserve semantic_fact_hash"
    );
    assert_eq!(sidecar_v1.contracts(), sidecar_comment.contracts());
    assert_eq!(sidecar_v1.evidence(), sidecar_comment.evidence());
    assert_eq!(sidecar_v1.bodies(), sidecar_comment.bodies());
    assert_ne!(sidecar_v1.metadata(), sidecar_comment.metadata());
    assert_ne!(
        sidecar_v1.fact_hash().expect("v1 fact_hash"),
        sidecar_comment.fact_hash().expect("comment fact_hash")
    );

    let source_private = "\
module App.Iso exposing (public_fn)

/// Public doc.
public_fn : Int -> Int
let public_fn x = secret (x + 1) 1

secret : Int -> Int -> Int
let secret n k = (n * 2) + k
";
    let (_, _, prog_priv, sidecar_priv) = materialize_fixture(
        root,
        "workspace:iso",
        &[("src/App/Iso.fl", source_private)],
        &["src/App/Iso.fl"],
    );
    validate_sidecar(&prog_priv, &sidecar_priv).expect("private edit validates");
    let m1 = sidecar_v1
        .contracts()
        .module("App.Iso")
        .expect("v1 App.Iso");
    let m2 = sidecar_priv
        .contracts()
        .module("App.Iso")
        .expect("private App.Iso");
    assert_eq!(
        m1.exposed_interface_hash, m2.exposed_interface_hash,
        "editing only a private helper must keep exposed_interface_hash unchanged"
    );
    assert_ne!(
        m1.private_interface_hash, m2.private_interface_hash,
        "editing a private helper's signature must update private_interface_hash"
    );

    let encoded = sidecar_priv.encode_canonical().expect("encode");
    let decoded =
        SemanticSidecar::decode_canonical(&encoded, DecodeLimits::DEFAULT).expect("decode");
    assert_eq!(decoded, sidecar_priv);
}
