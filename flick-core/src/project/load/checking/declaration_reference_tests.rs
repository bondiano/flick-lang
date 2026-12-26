use super::*;
use crate::iface::Decl;
use crate::types::Ownership;
use crate::types::{Abi, Body, Form, Kind, Term, Type, TypeDef};

/// A body that applies the `type let` `helper` to the type `ty`.
fn to_box(module: &str, ty: &str, helper: &str) -> Arc<Body> {
    let helper = Term::Let {
        module: module.to_owned(),
        name: helper.to_owned(),
    };
    let boxed = Term::Ty(Type::con(module, ty), Vec::new());
    let term = Term::App(Arc::new(helper), Arc::new(boxed));
    Arc::new(Body {
        params: Vec::new(),
        term,
        at: None,
        #[cfg(not(target_arch = "wasm32"))]
        branches: Vec::new(),
        calls: Vec::new(),
    })
}

fn export(name: &str, namespace: Namespace, decl: Decl) -> resolve::Export {
    resolve::Export {
        entity: resolve::Entity {
            module: "Parent".into(),
            namespace,
            name: name.into(),
        },
        decl,
        parent: None,
        scheme: None,
        definition: None,
        blocked: None,
        at: None,
        via: Vec::new(),
    }
}

#[test]
fn parent_reference_relocation_keeps_owned_names_and_is_idempotent() {
    let mut constructor = export("Own", Namespace::Constructor, Decl::Constructor);
    constructor.parent = Some("Own".into());
    constructor.scheme = Some(Type::con("Parent.Child", "Box"));
    let mut own = export("Own", Namespace::Type, Decl::Adt);
    own.definition = Some(Box::new(TypeDef {
        kind: Kind::Type,
        form: Form::Adt {
            constructors: vec!["Own".into()],
            abi: Abi::Tagged,
        },
        variance: Vec::new(),
        native: None,
        stores: false,
        waits: Vec::new(),
        ownership: Ownership::Unrestricted,
        capabilities: Vec::new(),
    }));
    let mut alias = export("Alias", Namespace::Type, Decl::Alias);
    alias.definition = Some(Box::new(TypeDef {
        kind: Kind::Type,
        form: Form::Alias {
            params: vec![],
            body: Type::con("Parent.Child", "Box"),
            opaque: false,
        },
        variance: Vec::new(),
        native: None,
        stores: false,
        waits: Vec::new(),
        ownership: Ownership::Unrestricted,
        capabilities: Vec::new(),
    }));
    let mut type_function = export("ToBox", Namespace::Type, Decl::TypeLet);
    type_function.definition = Some(Box::new(TypeDef::of(
        Kind::Type,
        Form::TypeLet {
            params: vec![],
            body: Some(to_box("Parent.Child", "Box", "Helper")),
            recursive: false,
        },
    )));
    let published = Interface {
        exports: vec![constructor, own, alias, type_function],
        ..Interface::default()
    };
    let mut runtime = published.clone();
    let to = Relocation {
        child: "Parent.Child",
        parent: "Parent",
        local: "Child",
    };
    to.declaration_references(&mut runtime);
    for (before, after) in published.exports.iter().zip(&runtime.exports) {
        assert_eq!(before.entity, after.entity);
        assert_eq!(before.parent, after.parent);
    }
    assert_eq!(
        runtime.exports[0].scheme,
        Some(Type::con("Parent", "Child$Box"))
    );
    assert_eq!(
        runtime.exports[1].definition,
        published.exports[1].definition
    );
    let Some(TypeDef {
        form: Form::Alias { body, .. },
        ..
    }) = runtime.exports[2].definition.as_deref()
    else {
        panic!("alias")
    };
    assert_eq!(*body, Type::con("Parent", "Child$Box"));
    let Some(TypeDef {
        form: Form::TypeLet {
            body: Some(body), ..
        },
        ..
    }) = runtime.exports[3].definition.as_deref()
    else {
        panic!("type-level function")
    };
    assert_eq!(*body, to_box("Parent", "Child$Box", "Child$Helper"));
    let once = runtime.clone();
    to.declaration_references(&mut runtime);
    assert_eq!(runtime, once);
    assert_eq!(
        published.exports[0].scheme,
        Some(Type::con("Parent.Child", "Box"))
    );
}
