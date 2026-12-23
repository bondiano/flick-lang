//! Storage field-mode, ownership, and abstract capability projection tests for
//! `type module` contracts (`#1282`).

use super::*;
use crate::iface::{Decl, Entity, Export, OWNER, SYNC};
use crate::types::{CapabilityContract, Kind, Ownership, Row};

#[test]
fn storage_field_modes_must_match_manifest_module_ascription() {
    let record_with_slot = |slot: Option<&str>| {
        let field = match slot {
            Some(name) => Type::app(Type::con("$storage", name), Type::con("Prelude", "Int")),
            None => Type::con("Prelude", "Int"),
        };
        Type::Record(Row::closed(vec![(Elem::Named("count".into()), field)]))
    };

    // Manifest type field mode (`mut` vs `atomic` vs immutable) must match exactly.
    let mut_contract = TypeDef {
        kind: Kind::Module,
        form: Form::ModuleContract {
            requirements: vec![ModuleRequirement::Type {
                name: "Counter".into(),
                params: Vec::new(),
                manifest: Some(record_with_slot(Some("Mutable"))),
                ownership: Ownership::Unrestricted,
            }],
        },
        variance: Vec::new(),
        native: None,
        stores: false,
        waits: Vec::new(),
        ownership: Ownership::Unrestricted,
        capabilities: Vec::new(),
    };
    let actual_counter = |slot: Option<&str>| Interface {
        module: "Store".into(),
        exports: vec![Export {
            entity: Entity {
                module: "Store".into(),
                namespace: Namespace::Type,
                name: "Counter".into(),
            },
            decl: Decl::Alias,
            parent: None,
            scheme: None,
            definition: Some(Box::new(TypeDef {
                kind: Kind::Type,
                form: Form::Alias {
                    params: Vec::new(),
                    body: record_with_slot(slot),
                    opaque: false,
                },
                variance: Vec::new(),
                native: None,
                stores: false,
                waits: Vec::new(),
                ownership: Ownership::Unrestricted,
                capabilities: Vec::new(),
            })),
            blocked: None,
            at: None,
            via: Vec::new(),
        }],
        ..Interface::default()
    };

    assert_eq!(check(&mut_contract, &actual_counter(Some("Mutable"))), []);
    assert!(
        check(&mut_contract, &actual_counter(Some("Atomic")))
            .contains(&Mismatch::TypeEquality("Counter".into()))
    );
    assert!(
        check(&mut_contract, &actual_counter(None))
            .contains(&Mismatch::TypeEquality("Counter".into()))
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn abstract_module_ascription_clears_capabilities_and_preserves_service_tags() {
    // Abstract projection hides underlying `capabilities`, `@stores`, and `@native`,
    // while preserving exported service tags (`@owner`, `@sync`).
    let abstract_contract = TypeDef {
        kind: Kind::Module,
        form: Form::ModuleContract {
            requirements: vec![
                ModuleRequirement::Type {
                    name: "Secret".into(),
                    params: Vec::new(),
                    manifest: None,
                    ownership: Ownership::Unrestricted,
                },
                ModuleRequirement::Nominal {
                    name: "Arena".into(),
                    category: super::super::env::ModuleNominalKind::Service,
                    identity: None,
                    definition: Some(Box::new(TypeDef::of(
                        Kind::Service,
                        Form::Service {
                            params: Vec::new(),
                            operations: Vec::new(),
                            effect: false,
                        },
                    ))),
                    methods: Vec::new(),
                },
            ],
        },
        variance: Vec::new(),
        native: None,
        stores: false,
        waits: Vec::new(),
        ownership: Ownership::Unrestricted,
        capabilities: Vec::new(),
    };
    let mut actual_opaque = Interface {
        module: "Impl".into(),
        exports: vec![
            Export {
                entity: Entity {
                    module: "Impl".into(),
                    namespace: Namespace::Type,
                    name: "Secret".into(),
                },
                decl: Decl::Opaque,
                parent: None,
                scheme: None,
                definition: Some(Box::new(TypeDef {
                    kind: Kind::Type,
                    form: Form::NOMINAL,
                    variance: Vec::new(),
                    native: Some("js".into()),
                    stores: true,
                    waits: Vec::new(),
                    ownership: Ownership::Unrestricted,
                    capabilities: vec![CapabilityContract {
                        class: "share".into(),
                        when: Vec::new(),
                    }],
                })),
                blocked: None,
                at: None,
                via: Vec::new(),
            },
            Export {
                entity: Entity {
                    module: "Impl".into(),
                    namespace: Namespace::Type,
                    name: "Arena".into(),
                },
                decl: Decl::Service,
                parent: None,
                scheme: None,
                definition: Some(Box::new(TypeDef::of(
                    Kind::Service,
                    Form::Service {
                        params: Vec::new(),
                        operations: Vec::new(),
                        effect: false,
                    },
                ))),
                blocked: None,
                at: None,
                via: Vec::new(),
            },
        ],
        ..Interface::default()
    };
    actual_opaque
        .tags
        .insert(OWNER.into(), vec![("Arena".into(), Vec::new())]);
    actual_opaque
        .tags
        .insert(SYNC.into(), vec![("Arena".into(), Vec::new())]);

    let projected = project(&abstract_contract, &actual_opaque);
    let secret = projected
        .find(Namespace::Type, "Secret")
        .and_then(|e| e.definition.as_ref())
        .expect("projected Secret");
    assert!(
        secret.capabilities.is_empty(),
        "abstract module ascription must not leak actual capabilities: {:?}",
        secret.capabilities
    );
    assert!(!secret.stores, "abstract projection must clear @stores");
    assert!(
        secret.native.is_none(),
        "abstract projection must clear @native"
    );
    assert_eq!(projected.tagged(OWNER, "Arena"), Some(&[][..]));
    assert_eq!(projected.tagged(SYNC, "Arena"), Some(&[][..]));
}
