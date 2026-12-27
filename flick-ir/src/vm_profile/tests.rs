//! Unit tests for `flick.vm-profile` v1 encoding, body hashing, privacy
//! invariants, and validation diagnostics.

use std::collections::BTreeMap;

use crate::{
    Exports, Expr, ExprKind, FileId, Initialization, Item, ItemKind, Lit, Module, Program, Span,
    VERSION,
};

#[cfg(feature = "cbor")]
use super::VM_PROFILE_SCHEMA;
use super::{
    BranchCounts, FunctionProfile, FunctionProfileEntry, ProfileDiagnosticKind, ProfileIdentity,
    TargetAssumptions, VM_PROFILE_SCHEMA_VERSION, VmProfile, VmProfileHeader,
    collection_size_bucket, compute_ir_body_hash, compute_program_body_hashes,
    is_safe_provenance_label, sanitize_provenance_label,
};

fn span(file: u32, start: u32, end: u32) -> Span {
    Span::new(FileId::new(file), start, end)
}

fn int_value_item(name: &str, val: i32, sp: Span) -> Item {
    Item {
        kind: ItemKind::Value {
            name: name.to_owned(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body: Expr {
                kind: ExprKind::Lit(Lit::Int(val)),
                span: sp,
                ty: None,
            },
        },
        span: sp,
    }
}

fn sample_program(val_a: i32, val_b: i32, sp_offset: u32) -> Program {
    let module = Module {
        name: "App.Main".to_owned(),
        items: vec![
            int_value_item("hot", val_a, span(0, sp_offset, sp_offset + 10)),
            int_value_item("cold", val_b, span(0, sp_offset + 20, sp_offset + 30)),
        ],
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
        builtin: false,
    };
    Program {
        ir_version: VERSION.to_owned(),
        compiler: "0.5.0".to_owned(),
        files: vec!["src/Main.fl".to_owned()],
        modules: vec![module],
        lang: Vec::new(),
    }
}

fn sample_profile_for(program: &Program) -> VmProfile {
    let hashes = compute_program_body_hashes(program);
    let mut profile = VmProfile::new(VmProfileHeader::new(
        "0.5.0",
        TargetAssumptions::default(),
        "bench-train",
        "App.Main",
        "hot",
    ));
    let mut hot_counts = FunctionProfile {
        call_count: 10_000,
        alloc_count: 25,
        suspend_count: 0,
        ..FunctionProfile::default()
    };
    hot_counts.branch_counts.insert(
        0,
        BranchCounts {
            taken: 9_900,
            not_taken: 100,
        },
    );
    hot_counts.record_collection_len(0);
    hot_counts.record_collection_len(4);
    hot_counts.record_collection_len(32);
    hot_counts.record_collection_len(200);
    hot_counts.record_collection_len(1024);

    let cold_counts = FunctionProfile {
        call_count: 1,
        ..FunctionProfile::default()
    };

    // Push out of canonical order to verify canonicalize() sorts deterministically.
    profile.entries.push(FunctionProfileEntry {
        identity: ProfileIdentity {
            module: "App.Main".to_owned(),
            name: "hot".to_owned(),
            ordinal: 0,
            body_hash: hashes[&("App.Main".to_owned(), "hot".to_owned())].clone(),
        },
        counts: hot_counts,
    });
    profile.entries.push(FunctionProfileEntry {
        identity: ProfileIdentity {
            module: "App.Main".to_owned(),
            name: "cold".to_owned(),
            ordinal: 0,
            body_hash: hashes[&("App.Main".to_owned(), "cold".to_owned())].clone(),
        },
        counts: cold_counts,
    });
    profile
}

#[test]
fn body_hash_is_span_invariant_but_changes_on_semantic_edit() {
    let p1 = sample_program(1, 2, 0);
    let p2 = sample_program(1, 2, 500);
    let p3 = sample_program(99, 2, 0);

    let h1 = compute_ir_body_hash(&p1.modules[0].items[0]);
    let h2 = compute_ir_body_hash(&p2.modules[0].items[0]);
    let h3 = compute_ir_body_hash(&p3.modules[0].items[0]);

    assert_eq!(h1.len(), 64);
    assert_eq!(h1, h2, "moving source spans must not alter body hash");
    assert_ne!(h1, h3, "editing literal value must invalidate body hash");
}

#[test]
fn collection_size_buckets_partition_all_lengths() {
    assert_eq!(collection_size_bucket(0), 0);
    assert_eq!(collection_size_bucket(1), 1);
    assert_eq!(collection_size_bucket(8), 1);
    assert_eq!(collection_size_bucket(9), 2);
    assert_eq!(collection_size_bucket(64), 2);
    assert_eq!(collection_size_bucket(65), 3);
    assert_eq!(collection_size_bucket(512), 3);
    assert_eq!(collection_size_bucket(513), 4);
    assert_eq!(collection_size_bucket(100_000), 4);
}

#[test]
fn provenance_sanitizer_blocks_private_paths() {
    assert_eq!(
        sanitize_provenance_label("/home/alice/secret/run"),
        "vm-run"
    );
    assert_eq!(sanitize_provenance_label("C:\\Users\\alice\\app"), "vm-run");
    assert_eq!(sanitize_provenance_label("../escape"), "vm-run");
    assert_eq!(sanitize_provenance_label("~/private"), "vm-run");
    assert_eq!(
        sanitize_provenance_label("  train-workload-v1  "),
        "train-workload-v1"
    );
    assert!(!is_safe_provenance_label("/etc/passwd"));
    assert!(is_safe_provenance_label("train-workload-v1"));
}

#[test]
fn validate_accepts_matching_and_rejects_stale_edited_body() {
    let original = sample_program(10, 20, 0);
    let profile = sample_profile_for(&original);

    let ok = profile.validate_against_program(&original);
    assert!(ok.usable);
    assert_eq!(ok.matched_count(), 2);
    assert_eq!(ok.stale_count(), 0);
    assert_eq!(ok.call_count("App.Main", "hot"), 10_000);
    assert_eq!(
        ok.branch_counts("App.Main", "hot", 0),
        Some(BranchCounts {
            taken: 9_900,
            not_taken: 100
        })
    );
    assert_eq!(
        ok.function("App.Main", "hot")
            .expect("matched hot")
            .collection_size_buckets,
        [1, 1, 1, 1, 1]
    );

    // Edit `hot` only: `hot` must be rejected as stale while untouched `cold` matches.
    let edited = sample_program(42, 20, 0);
    let partial = profile.validate_against_program(&edited);
    assert!(partial.usable);
    assert_eq!(partial.stale_count(), 1);
    assert_eq!(partial.matched_count(), 1);
    assert!(partial.function("App.Main", "hot").is_none());
    assert_eq!(partial.call_count("App.Main", "cold"), 1);
}

#[test]
fn validate_rejects_incompatible_schema_and_ambiguous_identities() {
    let program = sample_program(1, 2, 0);

    let mut wrong_schema = sample_profile_for(&program);
    wrong_schema.header.schema_version = VM_PROFILE_SCHEMA_VERSION + 1;
    let res = wrong_schema.validate_against_program(&program);
    assert!(!res.usable);
    assert_eq!(res.matched_count(), 0);
    assert_eq!(res.count_kind(ProfileDiagnosticKind::IncompatibleSchema), 1);

    let mut wrong_ir = sample_profile_for(&program);
    wrong_ir.header.ir_version = "0.99.0".to_owned();
    let res_ir = wrong_ir.validate_against_program(&program);
    assert!(!res_ir.usable);
    assert_eq!(
        res_ir.count_kind(ProfileDiagnosticKind::IncompatibleSchema),
        1
    );

    let mut bad_prov = sample_profile_for(&program);
    bad_prov.header.training_provenance.label = "/Users/dev/private".to_owned();
    let res_prov = bad_prov.validate_against_program(&program);
    assert!(!res_prov.usable);
    assert_eq!(
        res_prov.count_kind(ProfileDiagnosticKind::IncompatibleSchema),
        1
    );

    let mut dup = sample_profile_for(&program);
    let cloned = dup.entries[0].clone();
    dup.entries.push(cloned);
    let res_dup = dup.validate_against_program(&program);
    assert!(res_dup.usable);
    assert_eq!(
        res_dup.count_kind(ProfileDiagnosticKind::AmbiguousIdentity),
        1
    );
    assert!(res_dup.function("App.Main", "hot").is_none());
}

#[cfg(feature = "cbor")]
#[test]
fn cbor_encoding_is_deterministic_and_handles_corrupt_bytes() {
    let program = sample_program(7, 8, 0);
    let p_a = sample_profile_for(&program);
    let mut p_b = sample_profile_for(&program);
    p_b.entries.reverse();

    let bytes_a = p_a.to_cbor().expect("encode a");
    let bytes_b = p_b.to_cbor().expect("encode b");
    assert_eq!(
        bytes_a, bytes_b,
        "CBOR output must be canonical and byte-identical"
    );

    let decoded = VmProfile::from_cbor(&bytes_a).expect("decode");
    assert_eq!(decoded.header.schema, VM_PROFILE_SCHEMA);
    assert_eq!(decoded.entries.len(), 2);

    let validated = VmProfile::validate_cbor_against_program(&bytes_a, &program);
    assert!(validated.usable);
    assert_eq!(validated.matched_count(), 2);

    let corrupt = VmProfile::validate_cbor_against_program(b"\xff\xfe\xfdnot-cbor", &program);
    assert!(!corrupt.usable);
    assert_eq!(corrupt.matched_count(), 0);
    assert_eq!(corrupt.count_kind(ProfileDiagnosticKind::CorruptPayload), 1);
}

#[cfg(feature = "json")]
#[test]
fn json_round_trip_preserves_profile() {
    let program = sample_program(3, 4, 0);
    let mut profile = sample_profile_for(&program);
    profile.canonicalize();
    let json = profile.to_json_pretty().expect("to json");
    assert!(json.contains("\"schema\": \"flick.vm-profile\""));
    let parsed = VmProfile::from_json(&json).expect("from json");
    assert_eq!(parsed, profile);
}
