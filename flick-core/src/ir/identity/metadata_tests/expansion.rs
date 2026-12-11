use std::path::Path;
use std::slice;

use flick_ir::ItemKind;

use super::{
    MemoryHost, app_origins, app_provenance, def_id_of, project_at, semantic_interface_hash,
};
use crate::iface::Namespace;
use crate::ir::identity::{
    ActionKey, BodyHash, DefId, InterfaceHash, MetadataError, ModuleMetadataInput, NodePath,
    QueryKey, SemanticRef, SourceHash, SourceMetadata, SourceMetadataKey, TextInputKind,
    TextObservation, canonical_body, debug_output_action_key, expansion_action_key,
    semantic_query_key,
};
use crate::project::compile;
use crate::source::SourceMap;

struct MetaRun {
    body_hash: BodyHash,
    iface_hash: InterfaceHash,
    user_def: DefId,
    answer_def: DefId,
    metadata: SourceMetadata,
    sem_query: QueryKey,
    sem_expansion_action: ActionKey,
    doc_expansion_action: ActionKey,
    bytes_expansion_action: ActionKey,
}

fn run_meta_compile(host: &MemoryHost, root: &Path, src: &str) -> MetaRun {
    let file_path = root.join("src/App/Main.fl");
    host.write(file_path.clone(), src);
    let mut sources = SourceMap::default();
    let project = project_at(root, &mut sources, &["meta"]);
    let (diags, compilation) = compile(
        host,
        &mut sources,
        Some(&project),
        slice::from_ref(&file_path),
    );
    assert!(diags.is_empty(), "compile diagnostics: {diags:?}");
    let compiled = compilation
        .modules
        .iter()
        .find(|m| m.name == "App.Main")
        .expect("compiled App.Main");
    let origins = app_origins();
    let provenance = app_provenance();
    let answer_item = compiled
        .ir
        .items
        .iter()
        .find(|item| matches!(&item.kind, ItemKind::Value { name, .. } if name == "answer"))
        .expect("compiled answer");
    let body_hash = canonical_body(answer_item, &origins)
        .expect("canonical answer body")
        .hash();
    let iface_hash = semantic_interface_hash(&compiled.interface);
    let user_def = def_id_of(&compiled.interface, &provenance, Namespace::Type, "User");
    let answer_def = def_id_of(&compiled.interface, &provenance, Namespace::Value, "answer");
    let source_file = sources.get(compiled.file);
    let key = SourceMetadataKey::from_checkout_path(root, &file_path, source_file.text.as_bytes())
        .expect("checkout key");

    let doc_obs = TextObservation::observing_comments(
        "meta",
        "App.Main.User::Meta.CliForm",
        compiled.interface.docs.get("User").cloned(),
    )
    .expect("comment observation");
    let metadata = SourceMetadata::extract(ModuleMetadataInput {
        key,
        file: compiled.file,
        source_file,
        module: &compiled.ir,
        interface: &compiled.interface,
        provenance: &provenance,
        expansion: compiled.expansion.as_deref(),
        text_observations: vec![doc_obs.clone()],
    })
    .expect("extracted metadata with expansion");

    let semantic_refs: [SemanticRef; 2] = [body_hash.into(), iface_hash.into()];
    let sem_query =
        semantic_query_key("query.semantic.answer", &semantic_refs).expect("semantic query");
    let sem_expansion_action = expansion_action_key("plugin.semantic_only.v1", &semantic_refs, &[])
        .expect("semantic-only expansion action");
    let doc_expansion_action =
        expansion_action_key("meta.derive.CliForm.v1", &semantic_refs, &[doc_obs])
            .expect("doc-observing expansion action");
    let bytes_obs = TextObservation::observing_source_bytes(
        "raw-formatter",
        "src/App/Main.fl",
        metadata.key.source_hash(),
    )
    .expect("source bytes observation");
    let bytes_expansion_action =
        expansion_action_key("plugin.raw_bytes.v1", &semantic_refs, &[bytes_obs])
            .expect("bytes-observing expansion action");

    MetaRun {
        body_hash,
        iface_hash,
        user_def,
        answer_def,
        metadata,
        sem_query,
        sem_expansion_action,
        doc_expansion_action,
        bytes_expansion_action,
    }
}

#[test]
fn text_observing_expansion_invalidates_on_observed_doc_while_semantic_queries_stay_cached() {
    let initial = "\
module App.Main exposing (User(..), answer)

import Meta

/// Account profile
type User = User { alpha : Int } deriving Meta.CliForm

answer : Int
let answer = 7
";
    let root = Path::new("/p");
    let (host, plugin) = MemoryHost::with_meta(root, initial);

    // Cold run: Meta.CliForm derives once and records expansion provenance + doc observation.
    let run_1 = run_meta_compile(&host, root, initial);
    assert_eq!(plugin.derive_count(), 1);
    assert_eq!(
        run_1.metadata.docs.get(&run_1.user_def).map(String::as_str),
        Some("Account profile")
    );
    assert!(!run_1.metadata.expansions.is_empty());
    assert!(run_1.metadata.expansions.iter().all(|e| {
        e.plugin_id == "meta"
            && e.observes_text()
            && e.observed_text_kinds.contains(&TextInputKind::Comments)
            && &initial[e.origin.range().range()] == "Meta.CliForm"
    }));

    // Warm run hits cache: derive count stays at 1 and metadata bytes match.
    let warm = run_meta_compile(&host, root, initial);
    assert_eq!(plugin.derive_count(), 1);
    assert_eq!(
        warm.metadata.encode_canonical().expect("encode warm"),
        run_1.metadata.encode_canonical().expect("encode cold")
    );

    // Unobserved formatting edit: plugin cache hits, semantic + doc-only keys stay identical,
    // spans & expansion origins shift, and whole-file SourceBytes observer invalidates.
    let formatted = format!(
        "// Unobserved leading comment\n\n{}",
        initial.replace("answer : Int", "\n\nanswer : Int")
    );
    let run_2 = run_meta_compile(&host, root, &formatted);
    assert_eq!(plugin.derive_count(), 1);
    assert_eq!(run_1.body_hash, run_2.body_hash);
    assert_eq!(run_1.iface_hash, run_2.iface_hash);
    assert_eq!(run_1.sem_query, run_2.sem_query);
    assert_eq!(run_1.sem_expansion_action, run_2.sem_expansion_action);
    assert_eq!(run_1.doc_expansion_action, run_2.doc_expansion_action);
    assert_ne!(run_1.bytes_expansion_action, run_2.bytes_expansion_action);
    let ans_1 = &run_1.metadata.node_spans[&NodePath::root(run_1.answer_def.clone())];
    let ans_2 = &run_2.metadata.node_spans[&NodePath::root(run_2.answer_def)];
    assert!(ans_2.range().start() > ans_1.range().start());
    assert_eq!(&formatted[ans_2.range().range()], "7");
    assert!(
        run_2.metadata.expansions[0].origin.range().start()
            > run_1.metadata.expansions[0].origin.range().start()
    );
    assert_eq!(
        &formatted[run_2.metadata.expansions[0].origin.range().range()],
        "Meta.CliForm"
    );

    // Editing the observed `///` doc comment invalidates and reruns Meta.CliForm,
    // while semantic-only query, semantic-only expansion, BodyHash, and InterfaceHash stay identical.
    let observed_edit = formatted.replace("Account profile", "Billing profile");
    let run_3 = run_meta_compile(&host, root, &observed_edit);
    assert_eq!(plugin.derive_count(), 2);
    assert_eq!(run_2.body_hash, run_3.body_hash);
    assert_eq!(run_2.iface_hash, run_3.iface_hash);
    assert_eq!(run_2.sem_query, run_3.sem_query);
    assert_eq!(run_2.sem_expansion_action, run_3.sem_expansion_action);
    assert_ne!(run_2.doc_expansion_action, run_3.doc_expansion_action);
    assert_ne!(run_2.bytes_expansion_action, run_3.bytes_expansion_action);
    assert_eq!(
        run_3.metadata.docs.get(&run_3.user_def).map(String::as_str),
        Some("Billing profile")
    );

    // Warm recompile after observed doc edit hits cache again.
    let _ = run_meta_compile(&host, root, &observed_edit);
    assert_eq!(plugin.derive_count(), 2);
}

#[test]
fn text_observation_distinguishes_absent_empty_raw_names_and_forbids_source_hash_in_semantic_keys()
{
    let source_hash = SourceHash::from_payload(b"module Obs exposing (answer)\nlet answer = 7\n");
    let key = SourceMetadataKey::new("src/Obs.fl", source_hash).expect("valid key");
    let iface_hash = InterfaceHash::from_payload(b"iface-v1");

    // Absent (`None`) vs empty (`Some("")`) vs non-empty (`Some("doc")`) are strictly distinct.
    let absent = TextObservation::observing_comments("meta", "Obs.User", None).expect("absent");
    let empty = TextObservation::observing_comments("meta", "Obs.User", Some(String::new()))
        .expect("empty");
    let doc =
        TextObservation::observing_comments("meta", "Obs.User", Some("doc".into())).expect("doc");
    let k_absent = expansion_action_key("meta.v1", &[iface_hash.into()], &[absent]).expect("key");
    let k_empty = expansion_action_key("meta.v1", &[iface_hash.into()], &[empty]).expect("key");
    let k_doc = expansion_action_key("meta.v1", &[iface_hash.into()], &[doc]).expect("key");
    assert_ne!(k_absent, k_empty);
    assert_ne!(k_empty, k_doc);
    assert_ne!(k_absent, k_doc);

    // Raw source names observation changes ActionKey even when semantic hash is unchanged.
    let raw_x =
        TextObservation::observing_raw_names("macro", "Obs.id", Some("x".into())).expect("x");
    let raw_y =
        TextObservation::observing_raw_names("macro", "Obs.id", Some("y".into())).expect("y");
    assert_ne!(
        expansion_action_key("macro.v1", &[iface_hash.into()], &[raw_x]).expect("key x"),
        expansion_action_key("macro.v1", &[iface_hash.into()], &[raw_y]).expect("key y"),
    );

    // Semantic-only keys strictly reject `SourceHash` to enforce metadata separation.
    let src_ref: SemanticRef = source_hash.into();
    assert_eq!(
        semantic_query_key("query.bad", &[src_ref]),
        Err(MetadataError::NonSemanticInput {
            domain: SourceHash::DOMAIN_TAG,
        })
    );
    assert_eq!(
        expansion_action_key("ext.bad", &[src_ref], &[]),
        Err(MetadataError::NonSemanticInput {
            domain: SourceHash::DOMAIN_TAG,
        })
    );
    assert_eq!(
        debug_output_action_key("dbg.bad", &[src_ref], &key),
        Err(MetadataError::NonSemanticInput {
            domain: SourceHash::DOMAIN_TAG,
        })
    );
}
