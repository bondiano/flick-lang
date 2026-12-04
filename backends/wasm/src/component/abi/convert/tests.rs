use std::ptr;
use std::rc::Rc;

use flick_backend_support::layout::{Primitive, TypeLayout, TypeRepr};
use wasm_encoder::{
    CodeSection, EntityType, ExportKind, ExportSection, FunctionSection, ImportSection,
    MemorySection, MemoryType, Module, TypeSection, ValType,
};
use wasmtime::{Caller, Engine, Instance, Linker, Memory, Store, TypedFunc};
use wit_parser::Type;

use super::{Kind, Shape, lift, lower};

struct Probe {
    instance: Instance,
    store: Store<u32>,
    memory: Memory,
}

fn handle(kind: Kind, primitive: Primitive) -> Rc<Shape> {
    Rc::new(Shape {
        size: 8,
        align: 4,
        flick: TypeLayout {
            size: 4,
            align: 4,
            niche: None,
            repr: TypeRepr::Primitive(primitive),
        },
        kind,
    })
}

fn scalar(ty: Type, primitive: Primitive, width: u32) -> Rc<Shape> {
    Rc::new(Shape {
        size: width,
        align: width,
        flick: TypeLayout {
            size: u64::from(width),
            align: u64::from(width),
            niche: None,
            repr: TypeRepr::Primitive(primitive),
        },
        kind: Kind::Scalar(ty),
    })
}

impl Probe {
    // All test shapes have i32 natural values. Import a fresh bump arena per
    // test; no dependency on the backend's runtime or component encoder.
    fn new(shapes: &[(&str, Rc<Shape>)]) -> Self {
        let ids = |shape: &Shape| {
            let at = shapes
                .iter()
                .position(|(_, known)| ptr::eq(ptr::from_ref(shape), Rc::as_ptr(known)))
                .expect("registered child");
            let lift = 1 + 2 * u32::try_from(at).expect("fixture index");
            (lift, lift + 1)
        };
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32; 4], [ValType::I32]);
        types.ty().function([ValType::I32], [ValType::I32]);
        types.ty().function([ValType::I32; 2], []);
        let mut imports = ImportSection::new();
        imports.import("arena", "realloc", EntityType::Function(0));
        let mut functions = FunctionSection::new();
        let mut memories = MemorySection::new();
        memories.memory(MemoryType {
            minimum: 1,
            maximum: Some(1),
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        let mut exports = ExportSection::new();
        exports.export("memory", ExportKind::Memory, 0);
        let mut code = CodeSection::new();
        for (name, shape) in shapes {
            let (read, write) = ids(shape);
            functions.function(1).function(2);
            exports.export(&format!("lift-{name}"), ExportKind::Func, read);
            exports.export(&format!("lower-{name}"), ExportKind::Func, write);
            code.function(&lift(shape, &ids, 0).expect("generate lift"));
            code.function(&lower(shape, &ids, 0).expect("generate lower"));
        }
        let mut binary = Module::new();
        binary
            .section(&types)
            .section(&imports)
            .section(&functions)
            .section(&memories)
            .section(&exports)
            .section(&code);
        let engine = Engine::default();
        let module = wasmtime::Module::new(&engine, binary.finish()).expect("valid core functions");
        let mut linker = Linker::new(&engine);
        linker
            .func_wrap(
                "arena",
                "realloc",
                |mut ctx: Caller<'_, u32>, old: u32, old_size: u32, align: u32, size: u32| {
                    assert_eq!((old, old_size), (0, 0));
                    let addr = ctx.data().next_multiple_of(align);
                    *ctx.data_mut() = addr + size;
                    addr
                },
            )
            .expect("register allocator");
        let mut store = Store::new(&engine, 1024);
        let instance = linker
            .instantiate(&mut store, &module)
            .expect("instantiate conversions");
        let memory = instance.get_memory(&mut store, "memory").expect("memory");
        Self {
            instance,
            store,
            memory,
        }
    }

    fn set(&mut self, offset: usize, bytes: &[u8]) {
        self.memory
            .write(&mut self.store, offset, bytes)
            .expect("fixture address");
    }

    fn u32(&self, offset: usize) -> u32 {
        let mut b = [0; 4];
        self.memory
            .read(&self.store, offset, &mut b)
            .expect("fixture address");
        u32::from_le_bytes(b)
    }

    fn lift(&mut self, name: &str) -> TypedFunc<u32, u32> {
        self.instance
            .get_typed_func(&mut self.store, &format!("lift-{name}"))
            .expect("lift signature")
    }

    fn lower(&mut self, name: &str) -> TypedFunc<(u32, u32), ()> {
        self.instance
            .get_typed_func(&mut self.store, &format!("lower-{name}"))
            .expect("lower signature")
    }
}

#[test]
fn strings_in_lists_have_independent_descriptors_and_storage() {
    let string = handle(Kind::String, Primitive::String);
    let list = handle(Kind::List(Rc::clone(&string)), Primitive::Pointer);
    let mut probe = Probe::new(&[("text", string), ("texts", list)]);
    // Canonical list of strings [empty, "🍐"]. Elements are inline 8-byte descriptors.
    probe.set(16, &[40, 0, 0, 0, 2, 0, 0, 0]);
    probe.set(40, &[0; 8]);
    probe.set(48, &[80, 0, 0, 0, 2, 0, 0, 0]);
    probe.set(80, &[0x3c, 0xd8, 0x50, 0xdf]);
    let read = probe.lift("texts");
    let value = read.call(&mut probe.store, 16).expect("lift");
    let elements = probe.u32(value as usize);
    assert_eq!(probe.u32(value as usize + 4), 2);
    // Flick list elements here are pointers to 8-byte string descriptors.
    assert_eq!(probe.u32(probe.u32(elements as usize) as usize + 4), 0);
    let pear = probe.u32(elements as usize + 4);
    assert_eq!(probe.u32(pear as usize + 4), 2);
    let scalars = probe.u32(pear as usize);
    assert_eq!(probe.u32(scalars as usize), 0xdf50_d83c);
    probe.set(80, &[0; 4]);
    let write = probe.lower("texts");
    write.call(&mut probe.store, (value, 160)).expect("lower");
    let descriptors = probe.u32(160);
    assert_eq!(probe.u32(164), 2);
    assert_eq!(probe.u32(descriptors as usize + 4), 0);
    assert_eq!(probe.u32(descriptors as usize + 12), 2);
    let data = probe.u32(descriptors as usize + 8);
    assert_ne!(data, scalars);
    assert_eq!(probe.u32(data as usize), 0xdf50_d83c);
}

#[test]
fn canonical_checks_precede_use_of_payloads() {
    let mut probe = Probe::new(&[
        ("bool", scalar(Type::Bool, Primitive::Bool, 1)),
        ("char", scalar(Type::Char, Primitive::UInt32, 4)),
        ("text", handle(Kind::String, Primitive::String)),
    ]);
    let bool_fn = probe.lift("bool");
    probe.set(16, &[0x87]);
    assert_eq!(
        bool_fn.call(&mut probe.store, 16).expect("canonical bool"),
        1
    );
    let char_fn = probe.lift("char");
    for invalid in [0xd800_u32, 0xdfff, 0x11_0000] {
        probe.set(16, &invalid.to_le_bytes());
        assert!(char_fn.call(&mut probe.store, 16).is_err());
    }
    probe.set(16, &0x10_ffff_u32.to_le_bytes());
    assert_eq!(
        char_fn.call(&mut probe.store, 16).expect("valid scalar"),
        0x10_ffff
    );
    assert!(char_fn.call(&mut probe.store, 17).is_err());
    let text = probe.lift("text");
    for (ptr, len) in [(31_u32, 0_u32), (65534, 2), (32, u32::MAX)] {
        probe.set(16, &ptr.to_le_bytes());
        probe.set(20, &len.to_le_bytes());
        assert!(text.call(&mut probe.store, 16).is_err());
    }
    probe.set(16, &32_u32.to_le_bytes());
    probe.set(20, &1_u32.to_le_bytes());
    for unit in [0xd800_u16, 0xdc00] {
        probe.set(32, &unit.to_le_bytes());
        assert!(text.call(&mut probe.store, 16).is_err());
    }
    assert_eq!(*probe.store.data(), 1024, "invalid string allocated memory");
}
