//! The frame of a package manifest, its two digests and what the codec refuses.

use std::collections::BTreeMap;

use crate::ir::identity::manifest_tests::{SHOP, shop};
use crate::ir::identity::{
    ArtifactHash, CborValue, DecodeLimits, ForeignResource, Lineage, ManifestError, ManifestHash,
    PACKAGE_MANIFEST_DOMAIN, PackageError, PackageIdentity, PackageManifest, PluginPin,
    SemanticProfile, decode_frame, encode_frame,
};

pub(in crate::ir::identity) fn sample() -> PackageManifest {
    PackageManifest {
        identity: PackageIdentity {
            name: "lib".into(),
            version: "2.0.0".into(),
            lineage: Lineage::Fetched("git+https://a.example/lib.git?tag=v2.0.0".into()),
        },
        // fixed, so the published vectors outlive a compiler release
        semantics: SemanticProfile {
            ir: "0.26.0".into(),
            interface: 52,
        },
        modules: BTreeMap::from([
            ("Lib".into(), ManifestHash::from_payload(b"lib")),
            ("Lib.Inner".into(), ManifestHash::from_payload(b"inner")),
        ]),
        dependencies: BTreeMap::from([("base".into(), ManifestHash::from_payload(b"base"))]),
        plugins: vec![PluginPin {
            id: "pairs".into(),
            version: "0.1.0".into(),
            sha256: [7; 32],
            api: ("0.1.0".into(), "0.2.0".into()),
        }],
        foreign: vec![
            ForeignResource::Present {
                module: "Lib".into(),
                specifier: "./native/libadd".into(),
                library: ArtifactHash::from_payload(b"library bytes"),
            },
            ForeignResource::Absent {
                module: "Lib".into(),
                specifier: "./native/libgone".into(),
            },
            ForeignResource::System { name: "m".into() },
        ],
    }
}

#[test]
fn a_package_manifest_round_trips_through_its_bytes_and_its_object() {
    let manifest = sample();
    let bytes = manifest.encode().expect("a frame");
    assert_eq!(
        PackageManifest::decode(&bytes, DecodeLimits::DEFAULT).expect("a manifest"),
        manifest
    );
    let object = manifest.object().expect("an object");
    assert_eq!(object.id(), manifest.hash().expect("a snapshot").into());
    assert_eq!(
        PackageManifest::from_object(&object, DecodeLimits::DEFAULT).expect("a manifest"),
        manifest
    );
}

#[test]
fn the_identity_moves_the_snapshot_but_not_the_root() {
    let manifest = sample();
    let (snapshot, root) = (
        manifest.hash().expect("hash"),
        manifest.root().expect("root"),
    );
    let lineages = [
        Lineage::Fetched("git+https://b.example/lib.git?tag=v2.0.0".into()),
        Lineage::Local,
    ];
    for lineage in lineages {
        let mut other = sample();
        other.identity.lineage = lineage;
        assert_ne!(other.hash().expect("hash"), snapshot);
        assert_eq!(other.root().expect("root"), root);
    }
    let mut renamed = sample();
    renamed.identity.version = "2.0.1".into();
    assert_ne!(renamed.hash().expect("hash"), snapshot);
    assert_eq!(renamed.root().expect("root"), root);

    let mut contents = vec![sample(), sample(), sample(), sample()];
    contents[0]
        .modules
        .insert("Lib.Extra".into(), ManifestHash::from_payload(b"x"));
    contents[1]
        .dependencies
        .insert("base".into(), ManifestHash::from_payload(b"y"));
    contents[2].semantics.interface += 1;
    contents[3].foreign.pop();
    for other in contents {
        assert_ne!(other.hash().expect("hash"), snapshot);
        assert_ne!(other.root().expect("root"), root);
    }
}

#[test]
fn a_lineage_never_holds_a_local_path() {
    let remote = [
        "git+https://a.example/lib.git?tag=v1",
        "git+ssh://git@a.example/lib.git?tag=v1&subdir=lib",
        "git+git@github.com:acme/lib.git?tag=v1",
        "url+https://a.example/lib.tgz",
    ];
    for key in remote {
        assert_eq!(
            Lineage::of_source_key(key),
            Lineage::Fetched(key.into()),
            "{key}"
        );
    }
    let local = [
        "git+/home/me/lib?tag=v1",
        "git+../lib?tag=v1",
        "git+file:///home/me/lib?tag=v1",
        "git+C:\\src\\lib?tag=v1",
        "url+file:///tmp/lib.tgz",
        "url+/tmp/lib.tgz",
        "path+../lib",
    ];
    for key in local {
        assert_eq!(Lineage::of_source_key(key), Lineage::Local, "{key}");
        let mut manifest = sample();
        manifest.identity.lineage = Lineage::Fetched(key.into());
        assert!(
            matches!(
                manifest.encode(),
                Err(PackageError::Manifest(ManifestError::InvalidStructure(_)))
            ),
            "{key}"
        );
    }
}

/// The payload of `sample` with `edit` applied, framed again.
fn edited(edit: impl FnOnce(&mut Vec<CborValue>)) -> Vec<u8> {
    let bytes = sample().encode().expect("a frame");
    let frame =
        decode_frame(&bytes, PACKAGE_MANIFEST_DOMAIN, 1, DecodeLimits::DEFAULT).expect("a frame");
    let CborValue::Array(mut payload) = frame.payload else {
        panic!("an array payload");
    };
    edit(&mut payload);
    encode_frame(PACKAGE_MANIFEST_DOMAIN, 1, &CborValue::Array(payload)).expect("a frame")
}

fn entries(value: &mut CborValue) -> &mut Vec<CborValue> {
    let CborValue::Array(entries) = value else {
        panic!("an array");
    };
    entries
}

#[test]
fn the_decoder_refuses_what_the_encoder_never_writes() {
    let refused = [
        edited(|p| entries(&mut p[2]).reverse()),
        edited(|p| {
            let modules = entries(&mut p[2]);
            modules[1] = modules[0].clone();
        }),
        edited(|p| entries(&mut p[5]).reverse()),
        edited(|p| entries(&mut p[1])[0] = CborValue::Unsigned(2)),
        edited(|p| entries(&mut p[0])[2] = CborValue::from("git+/home/me/lib?tag=v1")),
        edited(|p| entries(&mut p[0])[2] = CborValue::from("")),
        edited(|p| p[0] = CborValue::Null),
        edited(|p| entries(&mut entries(&mut p[5])[2])[0] = CborValue::Unsigned(3)),
        edited(|p| entries(&mut entries(&mut p[4])[0])[2] = CborValue::Bytes(vec![7; 31])),
        edited(|p| {
            p.pop();
        }),
    ];
    for (i, bytes) in refused.iter().enumerate() {
        assert!(
            PackageManifest::decode(bytes, DecodeLimits::DEFAULT).is_err(),
            "case {i} decoded"
        );
    }
    let mut unsorted = sample();
    unsorted.foreign.reverse();
    assert!(matches!(
        unsorted.encode(),
        Err(PackageError::Manifest(ManifestError::NonCanonicalOrder(
            "foreign"
        )))
    ));
}

#[test]
fn a_module_manifest_is_not_a_package() {
    let module = shop(SHOP)
        .expect("a module manifest")
        .manifest
        .object()
        .expect("an object");
    assert!(matches!(
        PackageManifest::from_object(&module, DecodeLimits::DEFAULT),
        Err(PackageError::Manifest(ManifestError::Frame(_)))
    ));
}
