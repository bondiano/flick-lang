//! §1.4: a nominal type with hidden storage, an opaque ADT whose fields hide
//! captures or a foreign type marked `@stores`, reads a hidden row when a
//! signature writes it bare, as a declared ADT with such fields does.

use std::rc::Rc;

use super::Checker;
use crate::decls::Decls;
use crate::syntax::Path;
use crate::types::{Caps, Kind, Scheme, Stage, Type, Var};

#[test]
fn a_cell_holds_its_owner_without_introducing_an_elided_function_row() {
    let mut d = Decls::default();
    let pass = Type::con("Probe", "Pass");
    let cell = Type::Ref(Rc::new(Type::con("Prelude", "Bool")));
    d.variants
        .insert(Path::new("Probe", "Pass"), vec![("Pass".into(), 0)]);
    d.constructors.insert(
        Path::new("Probe", "Pass"),
        Scheme::new(vec![], Type::fun(cell.clone(), Stage::Pure, pass.clone())),
    );
    let reader = Checker::new(&d);
    assert!(reader.reach(&cell).owner);
    assert!(reader.can_hide_storage(&pass));
    let s = Scheme::new(vec![], Type::fun(pass.clone(), Stage::Pure, pass));
    assert_eq!(reader.live_scheme(&s).body, s.body);
}

#[test]
fn a_foreign_handle_inside_an_adt_only_introduces_a_hidden_row_with_stores() {
    let mut d = Decls::default();
    let target = Type::con("Probe", "Target");
    let handle = Type::con("Probe", "Handle");
    d.variants
        .insert(Path::new("Probe", "Target"), vec![("View".into(), 0)]);
    d.constructors.insert(
        Path::new("Probe", "View"),
        Scheme::new(
            vec![],
            Type::fun(handle.clone(), Stage::Pure, target.clone()),
        ),
    );
    let identity = Scheme::new(
        vec![],
        Type::fun(target.clone(), Stage::Pure, target.clone()),
    );
    let reader = Checker::new(&d);
    assert_eq!(reader.live_scheme(&identity).body, identity.body);
    // The lack of an elided row does not make the handle safe to discard.
    assert!(reader.can_hide_storage(&handle));
    assert!(reader.can_hide_storage(&target));

    d.hidden.insert(Path::new("Probe", "Handle"));
    let qualified = Checker::new(&d).live_scheme(&identity);
    assert_eq!(qualified.vars, [("captures$0".into(), Kind::Captures)]);
    let row = Caps::var(Var::Named("captures$0".into()));
    let shown = Type::Captured(Rc::new(target), row);
    assert_eq!(qualified.body, Type::fun(shown.clone(), Stage::Pure, shown));
}

#[test]
fn a_nominal_type_with_hidden_storage_reads_its_hidden_rows() {
    let codec = || Type::con("Prelude", "FieldCodec");
    let s = Scheme::new(Vec::new(), Type::fun(codec(), Stage::Pure, codec()));
    let mut d = Decls::default();
    // without constructors and unmarked, it reads no row
    assert_eq!(Checker::new(&d).live_scheme(&s).body, s.body);
    d.hidden.insert(Path::new("Prelude", "FieldCodec"));
    let read = Checker::new(&d).live_scheme(&s);
    let c = Var::Named("captures$0".into());
    assert_eq!(read.vars, [("captures$0".into(), Kind::Captures)]);
    let expected = Type::fun(
        Type::Captured(Rc::new(codec()), Caps::var(c.clone())),
        Stage::Pure,
        Type::Captured(Rc::new(codec()), Caps::var(c)),
    );
    assert_eq!(read.body, expected);
}

#[test]
fn a_native_type_with_stores_reads_its_hidden_rows_from_interface_decls() {
    use flick_core::iface::{Decl, Entity, Export, Interface, Namespace};
    use flick_core::types::{Abi, Form, Kind as CoreKind, TypeDef};

    let mut def = TypeDef::of(
        CoreKind::Arrow(Box::new(CoreKind::Type), Box::new(CoreKind::Type)),
        Form::Adt {
            constructors: vec!["Codec".into()],
            abi: Abi::Tagged,
        },
    );
    def.native = Some("js || go".into());
    def.stores = true;

    let iface = Interface {
        module: "Probe".into(),
        exports: vec![Export {
            entity: Entity {
                module: "Probe".into(),
                namespace: Namespace::Type,
                name: "Codec".into(),
            },
            decl: Decl::Adt,
            parent: None,
            scheme: None,
            definition: Some(Box::new(def)),
            blocked: None,
            at: None,
            via: Vec::new(),
        }],
        ..Interface::default()
    };

    let mut d = Decls::default();
    d.add(&iface);
    assert!(d.hidden.contains(&Path::new("Probe", "Codec")));

    let codec = || Type::app(Type::con("Probe", "Codec"), Type::con("Prelude", "Int"));
    let s = Scheme::new(Vec::new(), Type::fun(codec(), Stage::Pure, codec()));
    let read = Checker::new(&d).live_scheme(&s);
    let c = Var::Named("captures$0".into());
    assert_eq!(read.vars, [("captures$0".into(), Kind::Captures)]);
    let expected = Type::fun(
        Type::Captured(Rc::new(codec()), Caps::var(c.clone())),
        Stage::Pure,
        Type::Captured(Rc::new(codec()), Caps::var(c)),
    );
    assert_eq!(read.body, expected);
}
