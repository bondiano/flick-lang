//! §1.4: a nominal type with hidden storage, an opaque ADT whose fields hide
//! captures or a foreign type marked `@stores`, reads a hidden row when a
//! signature writes it bare, as a declared ADT with such fields does.

use std::rc::Rc;

use super::Checker;
use crate::decls::Decls;
use crate::syntax::Path;
use crate::types::{Caps, Kind, Scheme, Stage, Type, Var};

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
            definition: Some(def),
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

#[test]
fn an_adt_wrapping_a_non_stores_foreign_type_or_ref_reads_no_hidden_row() {
    let mut d = Decls::default();
    let handle = Type::con("Probe", "Handle");
    let wrap_path = Path::new("Probe", "Wrap");
    d.variants
        .insert(wrap_path.clone(), vec![("Wrap".into(), 1)]);
    d.constructors.insert(
        Path::new("Probe", "Wrap"),
        Scheme::new(
            Vec::new(),
            Type::fun(
                Type::Tuple(Rc::from([
                    handle,
                    Type::Ref(Rc::new(Type::con("Prelude", "Int"))),
                ])),
                Stage::Pure,
                Type::Con(wrap_path.clone()),
            ),
        ),
    );
    let wrap = Type::Con(wrap_path);
    let s = Scheme::new(Vec::new(), Type::fun(wrap.clone(), Stage::Pure, wrap));
    assert_eq!(Checker::new(&d).live_scheme(&s).body, s.body);
}
