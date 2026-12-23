use crate::iface::{Decl, Entity, Export, Interface, Namespace};
use crate::repl::{AttachedModuleSpec, Session};
use crate::types::{Elem, Form, Kind, Ownership, Row, Type, TypeDef, builtins_of};

fn state_record_ty() -> Type {
    Type::Record(Row {
        entries: vec![(
            Elem::Named("visits".to_owned()),
            Type::con("Prelude", "Int"),
        )],
        tail: None,
        ..Row::default()
    })
}

fn ref_of(inner: Type) -> Type {
    Type::App {
        head: Box::new(Type::Con {
            module: "Prelude".into(),
            name: "Ref".into(),
        }),
        arg: Box::new(inner),
    }
}

fn value_export(module: &str, name: &str, scheme: Type) -> Export {
    Export {
        entity: Entity {
            module: module.to_owned(),
            name: name.to_owned(),
            namespace: Namespace::Value,
        },
        decl: Decl::Let,
        parent: None,
        scheme: Some(scheme),
        definition: None,
        blocked: None,
        at: None,
        #[cfg(not(target_arch = "wasm32"))]
        via: Vec::new(),
    }
}

#[test]
fn find_cells_of_type_discovers_project_ref_cells_and_respects_repl_shadowing() {
    let old_ty = state_record_ty();
    let new_ty = Type::Record(Row {
        entries: vec![
            (
                Elem::Named("visits".to_owned()),
                Type::con("Prelude", "Int"),
            ),
            (
                Elem::Named("label".to_owned()),
                Type::con("Prelude", "String"),
            ),
        ],
        tail: None,
        ..Row::default()
    });
    let main_iface = Interface {
        module: "App.Main".to_owned(),
        exports: vec![
            Export {
                entity: Entity {
                    module: "App.Main".to_owned(),
                    name: "State".to_owned(),
                    namespace: Namespace::Type,
                },
                decl: Decl::Alias,
                parent: None,
                scheme: None,
                definition: Some(Box::new(TypeDef {
                    kind: Kind::Type,
                    form: Form::Alias {
                        params: Vec::new(),
                        body: old_ty.clone(),
                        opaque: false,
                    },
                    variance: Vec::new(),
                    native: None,
                    stores: false,
                    waits: Vec::new(),
                    ownership: Ownership::default(),
                    capabilities: Vec::new(),
                })),
                blocked: None,
                at: None,
                #[cfg(not(target_arch = "wasm32"))]
                via: Vec::new(),
            },
            value_export("App.Main", "state", ref_of(old_ty.clone())),
            value_export("App.Main", "defaultState", old_ty.clone()),
        ],
        ..Interface::default()
    };
    let mut main_decls = main_iface.clone();
    main_decls.exports.push(value_export(
        "App.Main",
        "privateState",
        ref_of(old_ty.clone()),
    ));

    let mut session = Session::with_target("vm");
    session.seed_attached_modules(&[AttachedModuleSpec {
        name: "App.Main".to_owned(),
        package: None,
        interface: main_iface,
        declarations: main_decls,
    }]);
    session
        .set_active_module(Some("App.Main"))
        .expect("focus App.Main");

    let all_ifaces = session.all_session_interfaces();
    let builtins = builtins_of(true);
    let found = session.find_cells_of_type(&old_ty, &new_ty, &all_ifaces, builtins);
    let names: Vec<(&str, &str, bool)> = found
        .iter()
        .map(|c| (c.source_module.as_str(), c.name.as_str(), c.is_ref))
        .collect();
    // Both exported `state` and active-module private `privateState` Ref cells
    // are discovered; non-Ref `defaultState` in loaded project modules is skipped.
    assert!(
        names.contains(&("App.Main", "state", true)),
        "got {names:?}"
    );
    assert!(
        names.contains(&("App.Main", "privateState", true)),
        "got {names:?}"
    );
    assert!(
        !names.iter().any(|(_, n, _)| *n == "defaultState"),
        "non-Ref project constant must not be migrated: {names:?}"
    );

    // Shadowing `state` in REPL scope hides `App.Main.state` from project scan.
    session
        .enter("let state = 1")
        .expect("shadow state with Int in REPL");
    let all_ifaces2 = session.all_session_interfaces();
    let found2 = session.find_cells_of_type(&old_ty, &new_ty, &all_ifaces2, builtins);
    assert!(
        !found2.iter().any(|c| c.name == "state"),
        "shadowed `state` must not be rediscovered from App.Main: {found2:?}"
    );
    assert!(
        found2.iter().any(|c| c.name == "privateState"),
        "unshadowed `privateState` remains discoverable"
    );
}
