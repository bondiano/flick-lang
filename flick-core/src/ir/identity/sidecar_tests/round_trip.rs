//! Round-trip and independent inspection tests across all three `SemanticSidecar` projections:
//! semantic contracts, dictionary evidence, and bodies + separately keyed source metadata.

use std::path::Path;

use flick_ir::{ItemKind, Program};

use super::materialize_fixture;
use crate::ir::identity::{
    ContractVisibility, DecodeLimits, EvidenceMode, FactHash, InstanceEvidenceKind,
    ModuleContracts, SemanticSidecar, decode_canonical, encode_canonical, validate_sidecar,
};
use crate::source::FileId;

pub(super) const RICH_MODULE: &str = "\
module App.Rich exposing (Boxed, Label, custom_label, describe_int, describe_any, tag_value)

/// An opaque wrapper hiding an integer payload.
opaque type Boxed = Boxed Int

/// A custom classification type class.
class Label a =
  label : a -> String

instance Label Int =
  let label _ = \"int\"

instance Label a => Label (Option a) =
  let label opt =
    match opt with
    | Some x -> label x
    | None -> \"none\"

/// Explicit first-class dictionary for Label Int.
custom_label : Label.Dict Int
let custom_label = Label.dictionary { label = fun _ -> \"custom\" }

/// Static dictionary dispatch on Label Int.
describe_int : Int -> String
let describe_int n = label (n + 1)

/// Dynamic dictionary dispatch through a constrained caller.
describe_any : Label a => a -> String
let describe_any x = \"[\" ++ label x ++ \"]\"

/// Private helper not exposed in the public interface.
private_wrap : Int -> Boxed
let private_wrap n = Boxed (n + 1)

/// Exposed entry calling the private helper.
tag_value : Int -> Boxed
let tag_value n = private_wrap (n * 2)
";

#[test]
fn round_trip_checked_module_and_independently_inspect_all_three_projections() {
    let root = Path::new("/checkout-a/project");
    let (_, _, program, sidecar) = materialize_fixture(
        root,
        "workspace:rich",
        &[("src/App/Rich.fl", RICH_MODULE)],
        &["src/App/Rich.fl"],
    );

    let bytes = sidecar.encode_canonical().expect("encode sidecar");
    let raw = decode_canonical(&bytes, DecodeLimits::DEFAULT).expect("strict D04 CBOR");
    assert_eq!(encode_canonical(&raw), bytes);

    let decoded = SemanticSidecar::decode_canonical(&bytes, DecodeLimits::DEFAULT)
        .expect("decode SemanticSidecar");
    assert_eq!(decoded, sidecar);
    assert_eq!(
        decoded.encode_canonical().expect("re-encode"),
        bytes,
        "decoded sidecar must re-encode byte-for-byte identically"
    );
    validate_sidecar(&program, &decoded).expect("round-tripped sidecar validates");

    let fact_hash = decoded.fact_hash().expect("fact_hash");
    let wire = fact_hash.to_wire();
    assert_eq!(&wire[..4], &[1, 1, FactHash::DOMAIN_TAG, 1]);
    assert_eq!(FactHash::from_wire(&wire), Ok(fact_hash));

    let mc = inspect_contracts_projection(&decoded);
    inspect_evidence_projection(&decoded, mc);
    inspect_bodies_and_metadata_projections(&program, &decoded, mc);
}

fn inspect_contracts_projection(decoded: &SemanticSidecar) -> &ModuleContracts {
    let contracts = decoded.contracts();
    assert_eq!(contracts.modules.len(), 1);
    let mc = contracts.module("App.Rich").expect("App.Rich contracts");
    assert_ne!(mc.exposed_interface_hash, mc.private_interface_hash);

    let boxed = mc.declaration_by_name("Boxed").expect("Boxed contract");
    assert_eq!(boxed.visibility, ContractVisibility::Exposed);
    assert!(boxed.type_id.is_some());
    assert!(boxed.type_def_hash.is_some());

    let describe_any = mc
        .declaration_by_name("describe_any")
        .expect("describe_any contract");
    assert_eq!(describe_any.visibility, ContractVisibility::Exposed);
    assert!(describe_any.type_hash.is_some());
    assert!(describe_any.item_ref.is_some());

    let private_wrap = mc
        .declaration_by_name("private_wrap")
        .expect("private_wrap contract");
    assert_eq!(private_wrap.visibility, ContractVisibility::Private);
    assert!(private_wrap.type_hash.is_some());
    assert!(
        mc.exposed_declarations()
            .all(|d| d.def_id != private_wrap.def_id)
    );
    assert!(
        mc.private_declarations()
            .any(|d| d.def_id == private_wrap.def_id)
    );
    assert_eq!(mc.instances.len(), 2, "two declared Label instances");
    let _ = contracts.fact_hash().expect("contracts fact hash");
    mc
}

fn inspect_evidence_projection(decoded: &SemanticSidecar, mc: &ModuleContracts) {
    let evidence = decoded.evidence();
    let declared_count = evidence
        .instances
        .iter()
        .filter(|e| matches!(e.kind, InstanceEvidenceKind::Declared { .. }))
        .count();
    let explicit_count = evidence
        .instances
        .iter()
        .filter(|e| matches!(e.kind, InstanceEvidenceKind::ExplicitDictionary { .. }))
        .count();
    assert_eq!(declared_count, 2, "two declared instance fingerprints");
    assert_eq!(explicit_count, 1, "one explicit dictionary fingerprint");

    let describe_int_def = &mc
        .declaration_by_name("describe_int")
        .expect("describe_int contract")
        .def_id;
    let static_sites: Vec<_> = evidence.sites_for_owner(describe_int_def).collect();
    assert!(!static_sites.is_empty());
    assert!(
        static_sites
            .iter()
            .all(|s| s.mode == EvidenceMode::Static && s.instance_hash.is_some()),
        "static site must carry both EvidenceHash and resolved concrete InstanceHash"
    );

    let describe_any_def = &mc
        .declaration_by_name("describe_any")
        .expect("describe_any contract")
        .def_id;
    let dynamic_sites: Vec<_> = evidence.sites_for_owner(describe_any_def).collect();
    assert!(
        dynamic_sites
            .iter()
            .any(|s| s.mode == EvidenceMode::Dynamic && s.instance_hash.is_none()),
        "describe_any must record dynamic dictionary parameter site without static InstanceHash"
    );
    let _ = evidence.fact_hash().expect("evidence fact hash");
}

fn inspect_bodies_and_metadata_projections(
    program: &Program,
    decoded: &SemanticSidecar,
    mc: &ModuleContracts,
) {
    let bodies = decoded.bodies();
    let tag_def = &mc
        .declaration_by_name("tag_value")
        .expect("tag_value contract")
        .def_id;
    let tag_body = bodies.by_def(tag_def).expect("tag_value body entry");
    assert!(
        tag_body
            .references
            .iter()
            .any(|r| r.module == "App.Rich" && r.name == "private_wrap"),
        "tag_value body must reference private_wrap"
    );
    assert_eq!(bodies.by_value(&tag_body.value_id), Some(tag_body));
    let _ = bodies.fact_hash().expect("bodies fact hash");

    let describe_int_def = &mc
        .declaration_by_name("describe_int")
        .expect("describe_int contract")
        .def_id;
    let metadata = decoded.metadata();
    let meta_entry = metadata.module("App.Rich").expect("App.Rich metadata");
    assert_eq!(meta_entry.metadata.key.relative_path(), "src/App/Rich.fl");
    assert_eq!(
        meta_entry
            .metadata
            .docs
            .get(describe_int_def)
            .map(String::as_str),
        Some("Static dictionary dispatch on Label Int.")
    );
    assert!(
        meta_entry
            .metadata
            .decl_spans
            .contains_key(describe_int_def)
    );
    assert!(!meta_entry.metadata.node_spans.is_empty());

    let mut cached_item = program.modules[0]
        .items
        .iter()
        .find(|item| matches!(&item.kind, ItemKind::Value { name, .. } if name == "describe_int"))
        .expect("describe_int item")
        .clone();
    assert!(meta_entry.metadata.rehydrate_item_spans(
        describe_int_def,
        &mut cached_item,
        FileId::new(9),
    ));
    assert_eq!(cached_item.span.file, FileId::new(9));

    let remapped = meta_entry
        .metadata
        .remap_checkout_root(Path::new("/checkout-b/project"));
    assert_eq!(
        remapped.source_path,
        Path::new("/checkout-b/project/src/App/Rich.fl")
    );
}

#[test]
fn relocated_checkouts_produce_byte_identical_sidecars_without_leaking_paths() {
    let (_, _, prog_a, sidecar_a) = materialize_fixture(
        Path::new("/var/builds/checkout-alpha"),
        "workspace:rich",
        &[("src/App/Rich.fl", RICH_MODULE)],
        &["src/App/Rich.fl"],
    );
    let (_, _, prog_b, sidecar_b) = materialize_fixture(
        Path::new("/home/ci/other-dir/checkout-beta"),
        "workspace:rich",
        &[("src/App/Rich.fl", RICH_MODULE)],
        &["src/App/Rich.fl"],
    );
    validate_sidecar(&prog_a, &sidecar_a).expect("alpha validates");
    validate_sidecar(&prog_b, &sidecar_b).expect("beta validates");

    let bytes_a = sidecar_a.encode_canonical().expect("encode alpha");
    let bytes_b = sidecar_b.encode_canonical().expect("encode beta");
    assert_eq!(
        bytes_a, bytes_b,
        "relocated checkouts must share identical sidecar bytes"
    );
    assert_eq!(
        sidecar_a.fact_hash().expect("alpha fact_hash"),
        sidecar_b.fact_hash().expect("beta fact_hash")
    );
    assert!(
        !bytes_a
            .windows(b"checkout-alpha".len())
            .any(|w| w == b"checkout-alpha"),
        "checkout root must never leak onto the sidecar wire"
    );
}
