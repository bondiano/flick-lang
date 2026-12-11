use std::collections::BTreeMap;

use flick_backend_support::layout::{Discriminant, TypeRepr};
use flick_ir::{
    ConstructorDecl, Exports, Initialization, IrType, LangItem, Module, Namespace, Program, Rep,
    TypeDecl, TypeRef,
};
use wit_parser::{Resolve, Type};

use super::{Kind, ShapeBuilder};

fn named(module: &str, name: &str, args: Vec<TypeRef>) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: module.into(),
        name: name.into(),
        args,
    })
}

fn prelude(name: &str) -> TypeRef {
    named("Prelude", name, Vec::new())
}

fn program() -> Program {
    let a = TypeRef::new(IrType::Var("a".into()));
    let ctor = |name: &str, params: &[&str], fields| ConstructorDecl {
        name: name.into(),
        rep: Rep::Tagged,
        type_params: params.iter().map(|p| (*p).to_owned()).collect(),
        existentials: vec![],
        constraints: vec![],
        fields,
        record: None,
        record_written_order: None,
        result_args: None,
    };
    let module = Module {
        builtin: false,
        name: "Maybe".into(),
        items: vec![],
        types: vec![
            TypeDecl {
                name: "Choice".into(),
                params: vec!["a".into()],
                error: false,
                constructors: vec![
                    ctor("Present", &["a"], vec![a.clone()]),
                    ctor("Absent", &["a"], vec![]),
                ],
                alias: None,
                foreign_forms: vec![],
            },
            TypeDecl {
                name: "Outcome".into(),
                params: vec!["e".into(), "a".into()],
                error: false,
                constructors: vec![
                    ctor(
                        "Failure",
                        &["e", "a"],
                        vec![TypeRef::new(IrType::Var("e".into()))],
                    ),
                    ctor("Success", &["e", "a"], vec![a]),
                ],
                alias: None,
                foreign_forms: vec![],
            },
        ],
        preambles: vec![],
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
    };
    let mut lang: Vec<_> = [
        ("result", "Outcome", Namespace::Type),
        ("err", "Failure", Namespace::Constructor),
        ("ok", "Success", Namespace::Constructor),
        ("option", "Choice", Namespace::Type),
        ("some", "Present", Namespace::Constructor),
        ("none", "Absent", Namespace::Constructor),
    ]
    .into_iter()
    .map(|(role, name, namespace)| LangItem {
        lang: role.into(),
        module: "Maybe".into(),
        name: name.into(),
        namespace,
        package: None,
    })
    .collect();
    for (role, module, name) in [("list", "Prelude", "List"), ("bytes", "Bytes", "Bytes")] {
        lang.push(LangItem {
            lang: role.into(),
            namespace: Namespace::Type,
            module: module.into(),
            name: name.into(),
            package: None,
        });
    }
    Program::new("test", vec![module], lang, &|_| "shape.fl".into())
}

#[test]
fn matches_record_fields_by_label_and_uses_independent_byte_offsets() {
    let mut r = Resolve::default();
    let pkg = r.push_str("abi.wit", "package fixture:memory; interface data { record rec { z: u8, a: u32 } } world api { use data.{rec}; export consume: func(x: rec); }").expect("valid WIT");
    let world = r.select_world(&[pkg], Some("api")).expect("world");
    let id = r.interfaces[r.packages[pkg].interfaces["data"]].types["rec"];
    let program = program();
    let mut b = ShapeBuilder::new(&r, world, &program).expect("layout engines");
    let rec = TypeRef::new(IrType::Record {
        fields: vec![
            ("a".into(), prelude("UInt32")),
            ("z".into(), prelude("UInt8")),
        ],
        tail: None,
    });
    let shape = b.shape(Type::Id(id), &rec).expect("record representation");
    assert_eq!((shape.size, shape.align), (8, 4));
    let Kind::Product(members) = &shape.kind else {
        panic!("record shape")
    };
    assert_eq!(
        members
            .iter()
            .map(|m| (m.canonical, m.flick.offset))
            .collect::<Vec<_>>(),
        [(0, 4), (4, 0)]
    );
    let error = b
        .shape(Type::String, &prelude("UInt32"))
        .expect_err("integer cannot cross as a string");
    assert!(
        error.contains("String") && error.contains("UInt32"),
        "{error}"
    );
}

#[test]
fn options_use_lang_roles_and_preserve_layout_niches() {
    let mut r = Resolve::default();
    let pkg=r.push_str("abi.wit","package fixture:memory; interface data { type maybe = option<bool>; } world api { use data.{maybe}; export choose: func() -> maybe; }").expect("valid WIT");
    let world = r.select_world(&[pkg], Some("api")).expect("world");
    let id = r.interfaces[r.packages[pkg].interfaces["data"]].types["maybe"];
    let program = program();
    let mut b = ShapeBuilder::new(&r, world, &program).expect("layout engines");
    let shape = b
        .shape(
            Type::Id(id),
            &named("Maybe", "Choice", vec![prelude("Bool")]),
        )
        .expect("checked option");
    let Kind::Variant { width, cases } = &shape.kind else {
        panic!("option shape")
    };
    assert_eq!((*width, shape.size, shape.flick.size), (1, 2, 1));
    assert_eq!(cases.iter().map(|c| c.index).collect::<Vec<_>>(), [1, 0]);
    assert!(cases[0].field.is_none());
    assert_eq!(
        cases[1]
            .field
            .as_ref()
            .expect("some has a payload")
            .canonical,
        1
    );
    let TypeRepr::Data(layout) = &shape.flick.repr else {
        panic!("option data")
    };
    assert!(matches!(layout.discriminant, Discriminant::Niche { .. }));
}

#[test]
fn omitted_result_payload_keeps_flick_unit_and_the_correct_case_order() {
    let mut r = Resolve::default();
    let pkg=r.push_str("abi.wit","package fixture:memory; interface data { type outcome = result<_, u64>; } world api { use data.{outcome}; export choose: func() -> outcome; }").expect("valid WIT");
    let world = r.select_world(&[pkg], Some("api")).expect("world");
    let id = r.interfaces[r.packages[pkg].interfaces["data"]].types["outcome"];
    let program = program();
    let mut b = ShapeBuilder::new(&r, world, &program).expect("layout engines");
    let result = |ok| named("Maybe", "Outcome", vec![prelude("UInt64"), ok]);
    let shape = b
        .shape(Type::Id(id), &result(prelude("Unit")))
        .expect("optional result payload");
    let Kind::Variant { width, cases } = &shape.kind else {
        panic!("result shape")
    };
    assert_eq!((*width, shape.size, shape.align), (1, 16, 8));
    assert_eq!(cases.iter().map(|c| c.index).collect::<Vec<_>>(), [1, 0]);
    assert!(cases[0].field.is_none());
    let field = cases[1].field.as_ref().expect("error payload");
    assert_eq!(field.canonical, 8);
    assert!(matches!(field.shape.kind, Kind::Scalar(Type::U64)));
    assert!(
        b.shape(Type::Id(id), &result(prelude("Bool")))
            .expect_err("missing result payload requires Unit")
            .contains("expected Flick Unit")
    );
}

#[test]
fn flags_follow_wit_bit_order_and_nested_lists_keep_packed_bytes() {
    let mut r = Resolve::default();
    let pkg=r.push_str("abi.wit","package fixture:memory; interface data { flags opts { z, a } type items = list<option<list<u8>>>; } world api { use data.{opts, items}; export consume: func(x: opts, ys: items); }").expect("valid WIT");
    let world = r.select_world(&[pkg], Some("api")).expect("world");
    let iface = &r.interfaces[r.packages[pkg].interfaces["data"]];
    let program = program();
    let mut b = ShapeBuilder::new(&r, world, &program).expect("layout engines");
    let record = TypeRef::new(IrType::Record {
        fields: vec![("a".into(), prelude("Bool")), ("z".into(), prelude("Bool"))],
        tail: None,
    });
    let flags = b
        .shape(Type::Id(iface.types["opts"]), &record)
        .expect("flags");
    let Kind::Flags(bits) = &flags.kind else {
        panic!("flags shape")
    };
    assert_eq!(flags.size, 1);
    assert_eq!(bits.iter().map(|b| b.offset).collect::<Vec<_>>(), [1, 0]);
    let bytes = named("Bytes", "Bytes", vec![]);
    let list = named(
        "Prelude",
        "List",
        vec![named("Maybe", "Choice", vec![bytes])],
    );
    let shape = b
        .shape(Type::Id(iface.types["items"]), &list)
        .expect("nested byte lists");
    let Kind::List(element) = &shape.kind else {
        panic!("list")
    };
    let Kind::Variant { cases, .. } = &element.kind else {
        panic!("option")
    };
    let packed = &cases[1].field.as_ref().expect("some bytes").shape;
    assert!(matches!(packed.kind, Kind::Bytes));
    assert_eq!((packed.size, packed.flick.size), (8, 4));
}
