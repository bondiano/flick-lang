//! The published package fixture: `tests/semantic-identity/corpus-v1-packages.json`.

use serde::Deserialize;

use super::codec::sample;
use crate::ir::identity::vectors::{hex, unhex};
use crate::ir::identity::{ArtifactHash, DecodeLimits, ForeignResource, Lineage, PackageManifest};

#[derive(Deserialize)]
struct Slice {
    vectors: Vec<Vector>,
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
    root_wire_hex: String,
}

#[test]
fn the_published_packages_are_what_the_encoder_writes() {
    let slice: Slice = serde_json::from_str(include_str!(
        "../../../../../tests/semantic-identity/corpus-v1-packages.json"
    ))
    .expect("the package fixture");
    let [library, fetched, local] = &slice.vectors[..] else {
        panic!("a library and two packages");
    };
    let artifact = ArtifactHash::from_payload(&unhex(&library.payload_hex));
    assert_eq!(hex(&artifact.to_wire()), library.wire_hex);
    let manifest = sample();
    assert!(matches!(
        &manifest.foreign[0],
        ForeignResource::Present { library, .. } if *library == artifact
    ));
    let mut moved = sample();
    moved.identity.lineage = Lineage::Local;
    for (built, vector) in [(manifest, fetched), (moved, local)] {
        let id = &vector.id;
        let bytes = built.encode().expect("bytes");
        assert_eq!(hex(&bytes), vector.payload_hex, "{id}");
        assert_eq!(
            PackageManifest::decode(&bytes, DecodeLimits::DEFAULT).expect("a manifest"),
            built,
            "{id}"
        );
        assert_eq!(
            hex(&built.hash().expect("a snapshot").to_wire()),
            vector.wire_hex,
            "{id}"
        );
        let root = built.root().expect("a root");
        let projections = vector.projections.as_ref().expect("a root projection");
        assert_eq!(hex(&root.to_wire()), projections.root_wire_hex, "{id}");
    }
    assert_ne!(fetched.wire_hex, local.wire_hex);
}
