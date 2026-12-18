//! The published manifest fixture: `tests/semantic-identity/corpus-v1-manifests.json`.

use serde::Deserialize;

use super::manifest_of;
use crate::ir::identity::vectors::{hex, unhex};
use crate::ir::identity::{ArtifactHash, DecodeLimits, ModuleManifest, Resource};

#[derive(Deserialize)]
struct Slice {
    fixture: Fixture,
    vectors: Vec<Vector>,
}

#[derive(Deserialize)]
struct Fixture {
    path: String,
    module: String,
    source: String,
    documentation_edit: [String; 2],
}

#[derive(Deserialize)]
struct Vector {
    id: String,
    payload_hex: String,
    wire_hex: String,
    projections: Option<Projections>,
}

#[derive(Deserialize)]
struct Projections {
    semantic_wire_hex: String,
    signature_wire_hex: String,
}

#[test]
fn the_published_manifests_are_what_the_compiler_builds() {
    let slice: Slice = serde_json::from_str(include_str!(
        "../../../../../tests/semantic-identity/corpus-v1-manifests.json"
    ))
    .expect("the manifest fixture");
    let [preamble, manifest, documented] = &slice.vectors[..] else {
        panic!("a preamble and two manifests");
    };
    assert_eq!(
        hex(&ArtifactHash::from_payload(&unhex(&preamble.payload_hex)).to_wire()),
        preamble.wire_hex
    );
    let fixture = &slice.fixture;
    let [from, to] = &fixture.documentation_edit;
    let edited = fixture.source.replace(from, to);
    assert_ne!(edited, fixture.source);

    for (source, vector) in [(&fixture.source, manifest), (&edited, documented)] {
        let built = manifest_of(&[(&fixture.path, source)], &fixture.module)
            .expect("a manifest")
            .manifest;
        let id = &vector.id;
        assert_eq!(
            hex(&built.encode().expect("bytes")),
            vector.payload_hex,
            "{id}"
        );
        assert_eq!(
            hex(&built.hash().expect("an address").to_wire()),
            vector.wire_hex,
            "{id}"
        );
        let projections = vector.projections.as_ref().expect("projections");
        let semantic = built.semantic_hash().expect("a semantic digest");
        assert_eq!(
            hex(&semantic.to_wire()),
            projections.semantic_wire_hex,
            "{id}"
        );
        let signature = built.signature_hash().expect("a signature digest");
        assert_eq!(
            hex(&signature.to_wire()),
            projections.signature_wire_hex,
            "{id}"
        );
        let [Resource::Preamble(code)] = built.resources[..] else {
            panic!("{id}: one preamble");
        };
        assert_eq!(hex(&code.to_wire()), preamble.wire_hex, "{id}");
        let decoded = ModuleManifest::decode(&unhex(&vector.payload_hex), DecodeLimits::DEFAULT);
        assert_eq!(decoded.expect("a published manifest"), built, "{id}");
    }
}
