//! What each kind of edit changes, and what a missing object reports.

use std::collections::BTreeMap;

use super::{BASE, SHOP, manifest_of, publish, shop};
use crate::ir::identity::{
    ContentId, ContentStore, FactHash, ManifestError, ManifestLocation, MaterializedModule,
    MemoryHost, ModuleManifest,
};

/// A consumer whose result depends on the signatures of a module alone.
#[derive(Default)]
struct SignatureConsumer {
    results: BTreeMap<FactHash, usize>,
    runs: usize,
}

impl SignatureConsumer {
    fn exports(&mut self, manifest: &ModuleManifest) -> usize {
        let key = manifest.signature_hash().expect("a signature");
        *self.results.entry(key).or_insert_with(|| {
            self.runs += 1;
            manifest.exports.len()
        })
    }
}

#[test]
fn a_documentation_edit_moves_only_the_metadata_reference() {
    let before = shop(SHOP).expect("a manifest").manifest;
    let edited = SHOP.replace(
        "/// The answer, built from a private step.",
        "/// The answer. It only forwards the private step.",
    );
    let after = shop(&edited).expect("a manifest").manifest;

    assert_ne!(before.metadata, after.metadata);
    assert_ne!(before.hash().ok(), after.hash().ok());
    assert_eq!(before.semantic_hash().ok(), after.semantic_hash().ok());
    assert_eq!(before.signature_hash().ok(), after.signature_hash().ok());
    let unchanged = ModuleManifest {
        metadata: before.metadata,
        ..after.clone()
    };
    assert_eq!(unchanged, before, "every semantic reference stays");

    let mut consumer = SignatureConsumer::default();
    assert_eq!(consumer.exports(&before), consumer.exports(&after));
    assert_eq!(consumer.runs, 1, "the signature consumer reuses its result");

    let private = shop(&SHOP.replace("let step = base", "let step = base + 1"))
        .expect("a manifest")
        .manifest;
    assert_ne!(before.semantic_hash().ok(), private.semantic_hash().ok());
    consumer.exports(&private);
    assert_eq!(
        consumer.runs, 1,
        "a private body is not part of the signature"
    );

    let signature = shop(
        &SHOP
            .replace(
                "let answer = step",
                "let answer = step + 0\n\nextra : Int\nlet extra = 1",
            )
            .replace("answer, total", "answer, extra, total"),
    )
    .expect("a manifest")
    .manifest;
    consumer.exports(&signature);
    assert_eq!(consumer.runs, 2, "a new export is a new signature");
}

#[test]
fn materialization_reflects_initialization_order_and_resources() {
    let build = shop(SHOP).expect("a manifest");
    let store = publish(&build);
    let materialized = build.manifest.materialize(&store).expect("every object");

    let reordered = shop(&SHOP.replace(
        "answer : Int\nlet answer = step\n\nstep : Int\nlet step = base\n",
        "step : Int\nlet step = base\n\nanswer : Int\nlet answer = step\n",
    ))
    .expect("a manifest");
    assert_ne!(
        reordered.manifest.initialization,
        build.manifest.initialization
    );
    assert_eq!(reordered.manifest.declarations, build.manifest.declarations);
    assert_ne!(
        reordered.manifest.semantic_hash().ok(),
        build.manifest.semantic_hash().ok()
    );
    let reordered_store = publish(&reordered);
    let materialized_reordered = reordered
        .manifest
        .materialize(&reordered_store)
        .expect("every object");
    assert_ne!(
        materialized_reordered.initialization(),
        materialized.initialization()
    );

    let host = shop(&SHOP.replace("const shop = 1;", "const shop = 2;")).expect("a manifest");
    assert_ne!(host.manifest.resources, build.manifest.resources);
    assert_ne!(
        host.manifest.semantic_hash().ok(),
        build.manifest.semantic_hash().ok()
    );
    let host_store = publish(&host);
    let materialized_host = host
        .manifest
        .materialize(&host_store)
        .expect("every object");
    let bytes = |module: &MaterializedModule<'_>| {
        module
            .resources()
            .map(|object| object.bytes().to_vec())
            .collect::<Vec<_>>()
    };
    assert_ne!(bytes(&materialized_host), bytes(&materialized));
}

#[test]
fn a_dangling_reference_reports_its_place_in_the_manifest() {
    let build = shop(SHOP).expect("a manifest");
    let (index, step) = build
        .manifest
        .declarations
        .iter()
        .enumerate()
        .find(|(_, entry)| entry.def_id.entity().name == "step")
        .expect("step");
    let missing = ContentId::from(step.body.expect("a body"));
    let store = ContentStore::new(MemoryHost::default());
    for object in build.objects.iter().filter(|object| object.id() != missing) {
        store.put(object).expect("a put");
    }
    let error = build
        .manifest
        .materialize(&store)
        .expect_err("a dangling body");
    let ManifestError::Dangling { location, id } = &error else {
        panic!("expected a dangling reference, got {error}");
    };
    assert_eq!(
        (*location, *id),
        (ManifestLocation::DeclarationBody(index), missing)
    );
    assert!(
        error
            .to_string()
            .starts_with(&format!("declarations[{index}].body names ")),
        "{error}"
    );
}

#[test]
fn a_module_with_a_foreign_definition_has_no_manifest_yet() {
    let source = "\
module Fixture.Host exposing (cos)

cos : Float -> Float
foreign pure cos from inline \"(d) => Math.cos(d)\"
";
    let error = manifest_of(
        &[
            ("src/Fixture/Base.fl", BASE),
            ("src/Fixture/Host.fl", source),
        ],
        "Fixture.Host",
    )
    .expect_err("no manifest");
    assert!(
        matches!(
            error,
            ManifestError::Unsupported {
                reason: "a foreign definition",
                ..
            }
        ),
        "{error}"
    );
}
