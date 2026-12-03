use std::collections::BTreeMap;
use std::fmt::Debug;

use super::{
    ActionKey, AddressError, ArtifactHash, BodyHash, CodeHash, DefId, EvidenceHash, FactHash,
    InstanceHash, InterfaceHash, LayoutHash, ManifestHash, ProofHash, QueryKey, SourceHash,
    SpecializationKey, TypeHash, TypeId, canonical_body, closed_code,
};
use super::{ModuleId, ModuleIdentity};
use crate::iface::{Decl, Export};
use crate::ir::tests::{check_text, check_text_with};
use crate::project::cache::Key;
use crate::project::lock::{Lock, LockedBackend};
use crate::source::FileId;
use crate::types;

fn module_id(package: &str, name: &str) -> ModuleId {
    ModuleId {
        package: package.into(),
        name: name.into(),
    }
}

#[test]
fn same_payload_has_distinct_portable_addresses() {
    // The portable C reference hashed the independently framed CBOR in the protocol document.
    let payload = &[0, 255, 66];
    let vectors = [
        (
            TypeHash::from_payload(payload).to_wire(),
            2,
            "686cd24d4e9f438725b68a4d7820f569de1eea0751881b2edfcfe798402f440c",
        ),
        (
            InterfaceHash::from_payload(payload).to_wire(),
            3,
            "0785187b35b71eebf1520ef0b007144209fd4b6a6c1ef6a40b1105423ac50ff2",
        ),
        (
            ArtifactHash::from_payload(payload).to_wire(),
            14,
            "a15225030ece718f2441f0cd0918803c8c6440d5face87aeb264c07e46bc1773",
        ),
        (
            ActionKey::from_payload(payload).to_wire(),
            13,
            "47c813c24a23462c8f540d3afedfbcbb6c3a681125a0c50d7c3962ceec054b70",
        ),
    ];
    for (wire, domain, hex) in vectors {
        assert_eq!(wire[..4], [1, 1, domain, 1]);
        assert_eq!(
            &wire[4..],
            blake3::Hash::from_hex(hex)
                .expect("64 hexadecimal digits")
                .as_bytes()
        );
    }
}

#[test]
fn every_domain_round_trips_and_rejects_foreign_or_incomplete_addresses() {
    fn check<const TAG: u8, T: Eq + Debug>(
        id: T,
        wire: [u8; 36],
        decode: fn(&[u8]) -> Result<T, AddressError>,
    ) {
        assert_eq!(wire[..4], [1, 1, TAG, 1]);
        assert_eq!(decode(&wire), Ok(id));
        for n in 0..wire.len() {
            assert_eq!(decode(&wire[..n]), Err(AddressError::Length(n)));
        }
        let mut extra = wire.to_vec();
        extra.push(0);
        assert_eq!(decode(&extra), Err(AddressError::Length(37)));
        for (index, error) in [
            AddressError::Protocol(0),
            AddressError::Algorithm(0),
            AddressError::Domain {
                expected: TAG,
                found: 0,
            },
            AddressError::Schema(0),
        ]
        .into_iter()
        .enumerate()
        {
            let mut other = wire;
            other[index] = 0;
            assert_eq!(decode(&other), Err(error));
        }
    }

    macro_rules! round_trip {
        ($name:ident, $tag:literal) => {{
            let id = $name::from_payload(b"test");
            check::<$tag, _>(id, id.to_wire(), $name::from_wire);
        }};
    }
    round_trip!(SourceHash, 1);
    round_trip!(TypeHash, 2);
    round_trip!(InterfaceHash, 3);
    round_trip!(InstanceHash, 6);
    round_trip!(EvidenceHash, 7);
    round_trip!(FactHash, 8);
    round_trip!(ProofHash, 9);
    round_trip!(LayoutHash, 10);
    round_trip!(SpecializationKey, 11);
    round_trip!(QueryKey, 12);
    round_trip!(ActionKey, 13);
    round_trip!(ArtifactHash, 14);
    round_trip!(ManifestHash, 15);
    let source = "module Pins exposing (answer)\nanswer : Int\nlet answer = 7\n";
    let (module, _) = check_text("Pins", source).expect("checked fixture");
    let origins: BTreeMap<String, String> = BTreeMap::from([
        ("Pins".into(), "fixture".into()),
        ("Prelude".into(), "std".into()),
    ]);
    let body = canonical_body(&module.items[0], &origins)
        .expect("supported literal body")
        .hash();
    let closed = closed_code(&[module], &origins);
    let group = closed
        .values()
        .next()
        .expect("closed singleton group")
        .group;
    check::<4, _>(body, body.to_wire(), BodyHash::from_wire);
    check::<5, _>(group, group.to_wire(), CodeHash::from_wire);
    assert_eq!(
        ActionKey::from_wire(&body.to_wire()),
        Err(AddressError::Domain {
            expected: 13,
            found: 4
        })
    );
    assert_eq!(
        CodeHash::from_wire(&body.to_wire()),
        Err(AddressError::Domain {
            expected: 5,
            found: 4
        })
    );
}

#[test]
fn backend_pin_versions_only_change_the_consuming_action() {
    let source = "module Pins exposing (answer)\nanswer : Int\nlet answer = 7\n";
    let origins: BTreeMap<String, String> = BTreeMap::from([
        ("Pins".into(), "fixture".into()),
        ("Prelude".into(), "std".into()),
    ]);
    let build = |version: &str| {
        let lock = format!(
            "version = 1\n[[backend]]\nid = \"flick/js\"\nversion = \"{version}\"\nsha256 = \"{}\"\nurl = \"https://example.test/js.wasm\"\n",
            "a".repeat(64)
        );
        let lock = Lock::parse(&lock, FileId::default()).expect("valid backend pin");
        let (module, interface) = check_text("Pins", source).expect("freshly checked snapshot");
        let provenance = BTreeMap::from([(
            "Pins".into(),
            ModuleIdentity::Source(module_id(&origins["Pins"], "Pins")),
        )]);
        let def =
            DefId::from_export(&interface.exports[0], &provenance).expect("known defining module");
        let body = canonical_body(&module.items[0], &origins)
            .expect("supported literal body")
            .hash();
        let closed = closed_code(&[module], &origins);
        let code = closed
            .values()
            .next()
            .expect("closed singleton group")
            .group;
        let pin = &lock.backends[0];
        let mut inputs = Key::default();
        inputs.add("code", code.to_wire());
        (
            (SourceHash::from_payload(source.as_bytes()), def, body, code),
            inputs.backend_action_key("test.emit.v1", pin),
        )
    };
    let (checked, v1) = build("1.0.0");
    assert_eq!(build("1.0.0"), (checked.clone(), v1));
    let (fresh, v2) = build("1.0.1");
    assert_eq!(checked, fresh);
    assert_ne!(v1, v2);
}

#[test]
fn backend_actions_observe_the_selected_component() {
    fn address(pin: &LockedBackend) -> ActionKey {
        Key::default().backend_action_key("emit.v1", pin)
    }
    let mut pin = LockedBackend {
        id: "flick/js".into(),
        version: "1.0.0".into(),
        sha256: "00".repeat(32),
        url: "https://one.test/js.wasm".into(),
    };
    let original = address(&pin);
    assert_ne!(original, Key::default().action_key("emit.v1"));
    pin.url = "https://mirror.test/js.wasm".into();
    assert_eq!(original, address(&pin));
    assert_ne!(
        original,
        address(&LockedBackend {
            id: "flick/go".into(),
            ..pin.clone()
        })
    );
    assert_ne!(
        original,
        address(&LockedBackend {
            sha256: "01".repeat(32),
            ..pin
        })
    );
}

#[test]
fn labeled_actions_include_the_provider_and_frame_every_input() {
    fn action(provider: &str, parts: &[(&str, &str)]) -> ActionKey {
        let mut key = Key::default();
        for &(name, data) in parts {
            key.add(name, data);
        }
        key.action_key(provider)
    }

    let base = action("emit.v1", &[("a", "bc"), ("ab", "c")]);
    assert_eq!(base, action("emit.v1", &[("ab", "c"), ("a", "bc")]));
    assert_ne!(base, action("emit.v2", &[("a", "bc"), ("ab", "c")]));
    assert_ne!(base, action("emit.v1", &[("a", "bc"), ("a", "bc")]));
    assert_ne!(base, action("emit.v1", &[("a", "bc")]));
    assert_ne!(
        action("emit.v1", &[("ab", "c")]),
        action("emit.v1", &[("a", "bc")])
    );
    assert_ne!(action("emit.v1", &[]), action("emit.v1", &[("", "")]));
}

#[test]
fn reexports_use_the_defining_module_and_require_its_provenance() {
    let (_, original) = check_text("Defs", "module Defs exposing (Token)\ntype Token = Token\n")
        .expect("checked type");
    let mut interfaces = types::builtins().to_vec();
    interfaces.push(original.clone());
    let (_, facade) = check_text_with(
        "Facade",
        "module Facade exposing (Token)\nimport Defs exposing (Token)\n",
        &interfaces,
    )
    .expect("checked re-export");
    let mut modules = BTreeMap::from([(
        "Facade".into(),
        ModuleIdentity::Source(module_id("facade-package", "Facade")),
    )]);
    let exported = &facade.exports[0];
    assert!(DefId::from_export(exported, &modules).is_none());
    modules.insert(
        "Defs".into(),
        ModuleIdentity::Source(module_id("defining-package", "Defs")),
    );
    let declared = DefId::from_export(&original.exports[0], &modules).expect("known origin");
    assert_eq!(
        DefId::from_export(exported, &modules),
        Some(declared.clone())
    );
    assert_eq!(declared.origin(), "defining-package");
    assert_eq!(declared.entity().module, "Defs");
    let nominal = TypeId::from_definition(declared.clone()).expect("nominal ADT");
    assert_eq!(nominal.definition(), &declared);
    let mut alias = exported.clone();
    alias.decl = Decl::Alias;
    assert!(
        TypeId::from_definition(DefId::from_export(&alias, &modules).expect("known alias"))
            .is_none()
    );
}

#[test]
fn provenance_distinguishes_named_sources_from_materialized_applications() {
    fn export(serial: usize) -> Export {
        let loaded = format!("Parent.HomExpression{serial}");
        let source = format!("module {loaded} exposing (Token)\ntype Token = Token\n");
        let (_, interface) = check_text(&loaded, &source).expect("checked module");
        interface
            .exports
            .into_iter()
            .next()
            .expect("exported Token")
    }
    fn id(export: &Export, origin: ModuleIdentity) -> DefId {
        let modules = BTreeMap::from([(export.entity.module.clone(), origin)]);
        DefId::from_export(export, &modules).expect("known provenance")
    }
    fn application(package: &str, name: &str) -> ModuleIdentity {
        ModuleIdentity::Application {
            template: module_id("library", "Template"),
            site: module_id(package, name),
        }
    }
    let first = export(1);
    let reordered = export(9);
    assert!(DefId::from_export(&first, &BTreeMap::new()).is_none());
    let source = id(
        &first,
        ModuleIdentity::Source(module_id("client", "Parent.HomExpression1")),
    );
    assert_eq!(source.entity().module, "Parent.HomExpression1");
    assert!(source.application().is_none());

    let applied = id(&first, application("client", "Parent.First"));
    assert_eq!(
        applied,
        id(&reordered, application("client", "Parent.First"))
    );
    assert_eq!(applied.entity().module, "Template");
    assert_eq!(applied.origin(), "library");
    assert_eq!(
        applied.application(),
        Some(&module_id("client", "Parent.First"))
    );
    assert_ne!(applied, source);
    assert_ne!(
        applied,
        id(&first, application("other-client", "Parent.First"))
    );
    assert_ne!(applied, id(&first, application("client", "Parent.Second")));

    let invalid = BTreeMap::from([(
        first.entity.module.clone(),
        ModuleIdentity::Source(module_id("client", "Different")),
    )]);
    assert!(DefId::from_export(&first, &invalid).is_none());
    let missing_site =
        BTreeMap::from([(first.entity.module.clone(), application("", "Parent.First"))]);
    assert!(DefId::from_export(&first, &missing_site).is_none());
}
