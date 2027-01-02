use flick_ir::{
    Adapter, Binding, ConstructorDecl, Expr, ExprKind, Foreign, ForeignMode, IrType, Item,
    ItemKind, LangItem, Namespace, Rep, Stage, TypeDecl, TypeRef,
};
use wasmtime::{Engine, Instance, Store, TypedFunc};

use super::super::{CodegenError, check, emit};
use super::{call, expr, lambda, parameter, program, span};

pub(super) fn named(module: &str, name: &str) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: module.into(),
        name: name.into(),
        args: vec![],
    })
}

fn binding(
    root: &str,
    module: &str,
    member: &str,
    arg: &TypeRef,
    result: &TypeRef,
) -> (Expr, Item) {
    let ty = TypeRef::new(IrType::Fun {
        param: arg.clone(),
        result: result.clone(),
        stage: Stage::Pure,
    });
    let ident = format!("{root}_foreign");
    let global = expr(
        ExprKind::Global {
            module: "Example".into(),
            name: ident.clone(),
            type_args: vec![],
        },
        ty.clone(),
    );
    let value = lambda(
        vec![parameter("value", arg.clone())],
        call(
            global,
            expr(ExprKind::Local("value".into()), arg.clone()),
            result.clone(),
        ),
    );
    let foreign = Foreign {
        name: ident,
        source_name: None,
        mode: ForeignMode::Pure,
        binding: Binding::Module {
            from: module.into(),
            name: member.into(),
        },
        stages: vec![false],
        dicts: 0,
        arity: 1,
        adapter: Adapter::default(),
        catch: None,
        type_params: vec![],
        ty: Some(ty),
    };
    (
        value,
        Item {
            kind: ItemKind::Foreign(foreign),
            span: span(),
        },
    )
}

#[test]
fn rejects_an_unregistered_foreign_at_the_declaration_before_emission() {
    let ty = super::int();
    let (root, foreign) = binding("escape", "example:ambient", "read", &ty, &ty);
    let mut ir = program(vec![("escape", root)]);
    ir.modules[0].items.push(foreign);
    let roots = [("Example".into(), "escape".into())];
    let expected = CodegenError {
        code: "P012",
        span: Some(span()),
        message: "unsupported Wasm seed foreign binding `Example.escape_foreign`".into(),
    };
    assert_eq!(check(&ir, &roots), Err(expected.clone()));
    assert_eq!(emit(&ir, &roots), Err(expected));
}

#[test]
fn refuses_arenas_and_buffer_pools_by_name_before_emission() {
    let ty = super::int();
    for member in [
        "arenaMake",
        "bufferPoolAcquire",
        "bufferPoolAcquireZeroed",
        "staticArea",
    ] {
        let (root, foreign) = binding("make", "flick:rt", member, &ty, &ty);
        let mut ir = program(vec![("make", root)]);
        ir.modules[0].items.push(foreign);
        let roots = [("Example".into(), "make".into())];
        let expected = CodegenError {
            code: "P012",
            span: Some(span()),
            message: "direct Wasm does not support arenas or buffer pools: \
                      `Example.make_foreign` needs the vm, js or go target"
                .into(),
        };
        assert_eq!(check(&ir, &roots), Err(expected.clone()));
        assert_eq!(emit(&ir, &roots), Err(expected));
    }
}

fn codec() -> (Store<()>, Instance) {
    let string = named("Prelude", "String");
    let bytes = named("Example", "Bytes");
    let maybe = named("Example", "MaybeText");
    let (encode, enc) = binding("encode", "flick:rt", "bytesEncodeUtf8", &string, &bytes);
    let (decode, dec) = binding("decode", "flick:rt", "bytesDecodeUtf8", &bytes, &maybe);
    let mut ir = program(vec![("encode", encode), ("decode", decode)]);
    ir.modules[0].items.extend([enc, dec]);
    for (role, name, namespace) in [
        ("bytes", "Bytes", Namespace::Type),
        ("some", "Good", Namespace::Constructor),
        ("none", "Bad", Namespace::Constructor),
    ] {
        ir.lang.push(LangItem {
            lang: role.into(),
            namespace,
            module: "Example".into(),
            name: name.into(),
            package: None,
        });
    }
    let ctor = |name: &str, fields| ConstructorDecl {
        name: name.into(),
        rep: Rep::Tagged,
        type_params: vec![],
        existentials: vec![],
        constraints: vec![],
        fields,
        record: None,
        record_written_order: None,
        result_args: None,
    };
    ir.modules[0].types.push(TypeDecl {
        name: "MaybeText".into(),
        params: vec![],
        error: false,
        constructors: vec![ctor("Bad", vec![]), ctor("Good", vec![string])],
        alias: None,
        foreign_forms: vec![],
    });
    let roots = [
        ("Example".into(), "encode".into()),
        ("Example".into(), "decode".into()),
    ];
    let wasm = emit(&ir, &roots).expect("emit both codecs");
    let engine = Engine::default();
    let m = wasmtime::Module::new(&engine, wasm).expect("validate codecs");
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &m, &[]).expect("instantiate codecs");
    (store, instance)
}

pub(super) fn buffer(
    store: &mut Store<()>,
    module: &Instance,
    alloc: &TypedFunc<(u32, u32, u32, u32), u32>,
    contents: &[u8],
    width: u32,
) -> u32 {
    let n = u32::try_from(contents.len()).expect("small input");
    let p = alloc
        .call(&mut *store, (0, 0, 4, 8 + n))
        .expect("allocate input");
    let mut bytes = Vec::from((p + 8).to_le_bytes());
    bytes.extend((n / width).to_le_bytes());
    bytes.extend(contents);
    module
        .get_memory(&mut *store, "memory")
        .expect("memory")
        .write(store, p as usize, &bytes)
        .expect("write input");
    p
}

#[test]
fn utf8_codec_checks_invalid_sequences_and_preserves_utf16_contract() {
    let (mut store, module) = codec();
    let alloc = module
        .get_typed_func(&mut store, "cabi_realloc")
        .expect("realloc");
    let encode = module
        .get_typed_func::<u32, u32>(&mut store, "Example.encode")
        .expect("encoder");
    let decode = module
        .get_typed_func::<u32, u32>(&mut store, "Example.decode")
        .expect("decoder");
    let memory = module.get_memory(&mut store, "memory").expect("memory");
    let units = [0xfeffu16, 0xd800, 0x78, 0xd83d, 0xde00];
    let source = units
        .iter()
        .flat_map(|u| u.to_le_bytes())
        .collect::<Vec<_>>();
    let ptr = buffer(&mut store, &module, &alloc, &source, 2);
    let out = encode.call(&mut store, ptr).expect("encode");
    let word = |data: &[u8], p: u32| {
        u32::from_le_bytes(data[p as usize..p as usize + 4].try_into().expect("u32"))
    };
    let data = memory.data(&store);
    let start = word(data, out) as usize;
    let n = word(data, out + 4) as usize;
    assert_eq!(&data[start..start + n], "\u{feff}\u{fffd}x😀".as_bytes());
    let valid = decode.call(&mut store, out).expect("decode valid UTF-8");
    // A non-null string pointer supplies the niche for this option.
    let data = memory.data(&store);
    let text = word(data, valid);
    assert_ne!(text, 0);
    let start = word(data, text) as usize;
    let count = word(data, text + 4) as usize;
    let decoded = data[start..start + count * 2]
        .as_chunks::<2>()
        .0
        .iter()
        .copied()
        .map(u16::from_le_bytes)
        .collect::<Vec<_>>();
    assert_eq!(decoded, [0xfeff, 0xfffd, 0x78, 0xd83d, 0xde00]);
    for bad in [
        &[0xc0, 0x80][..],
        &[0xed, 0xa0, 0x80],
        &[0xe2, 0x28, 0xa1],
        &[0xf4, 0x90, 0x80, 0x80],
        &[0xf0],
    ] {
        let ptr = buffer(&mut store, &module, &alloc, bad, 1);
        let result = decode
            .call(&mut store, ptr)
            .expect("invalid UTF-8 is a typed result");
        assert_eq!(word(memory.data(&store), result), 0);
    }
}

#[test]
fn conversions_preserve_signedness_rounding_and_wrapping() {
    let int = super::int();
    let float = named("Prelude", "Float");
    let (to_float, mut number) = binding("float", "flick:rt", "toFloat64", &int, &float);
    let ItemKind::Foreign(f) = &mut number.kind else {
        unreachable!()
    };
    f.binding = Binding::Global {
        name: "Number".into(),
    };
    let (trunc, t) = binding("trunc", "flick:rt", "intTruncate", &float, &int);
    let (narrow, n) = binding(
        "narrow",
        "flick:rt",
        "toInt8",
        &int,
        &named("Prelude", "Int8"),
    );
    let (f32_, single) = binding(
        "single",
        "flick:rt",
        "toFloat32",
        &named("Prelude", "UInt64"),
        &named("Prelude", "Float32"),
    );
    let mut ir = program(vec![
        ("float", to_float),
        ("trunc", trunc),
        ("narrow", narrow),
        ("single", f32_),
    ]);
    ir.modules[0].items.extend([number, t, n, single]);
    let roots = ["float", "trunc", "narrow", "single"].map(|s| ("Example".into(), s.into()));
    let wasm = emit(&ir, &roots).expect("emit conversions");
    let engine = Engine::default();
    let m = wasmtime::Module::new(&engine, wasm).expect("validate conversions");
    let mut store = Store::new(&engine, ());
    let guest = Instance::new(&mut store, &m, &[]).expect("instantiate");
    let to_float = guest
        .get_typed_func::<i32, f64>(&mut store, "Example.float")
        .expect("int to float");
    assert_eq!(
        to_float
            .call(&mut store, i32::MIN)
            .expect("negative int")
            .to_bits(),
        (-2_147_483_648_f64).to_bits()
    );
    let trunc = guest
        .get_typed_func::<f64, i32>(&mut store, "Example.trunc")
        .expect("truncate");
    for (input, expected) in [
        (-3.9, -3),
        (4_294_967_295.0, -1),
        (9_007_199_254_740_994.0, 2),
        (f64::NAN, 0),
        (f64::NEG_INFINITY, 0),
    ] {
        assert_eq!(trunc.call(&mut store, input).expect("wrap float"), expected);
    }
    let narrow = guest
        .get_typed_func::<i32, i32>(&mut store, "Example.narrow")
        .expect("narrow int");
    assert_eq!(narrow.call(&mut store, 255).expect("signed byte"), -1);
    let single = guest
        .get_typed_func::<u64, f32>(&mut store, "Example.single")
        .expect("u64 to f32");
    let midpoint = (1u64 << 63) + (1u64 << 39);
    assert_eq!(
        single.call(&mut store, midpoint).expect("tie").to_bits(),
        0x5f00_0000
    );
    assert_eq!(
        single
            .call(&mut store, midpoint + 1)
            .expect("above tie")
            .to_bits(),
        0x5f00_0001
    );
}

#[test]
fn runtime_staged_flick_wrapper_calls_only_its_declared_synchronous_wit_import() {
    let ty = super::int();
    let arrow = TypeRef::new(IrType::Fun {
        param: ty.clone(),
        result: ty.clone(),
        stage: Stage::Runtime,
    });
    let (_, mut foreign) = binding("read", "wit:test:compiler/source@1.0.0", "size", &ty, &ty);
    let ItemKind::Foreign(f) = &mut foreign.kind else {
        unreachable!()
    };
    f.mode = ForeignMode::Sync;
    f.ty = Some(arrow.clone());
    f.stages = vec![true];
    let wrapper = |callee: &str| {
        let global = expr(
            ExprKind::Global {
                module: "Example".into(),
                name: callee.into(),
                type_args: vec![],
            },
            arrow.clone(),
        );
        let application = expr(
            ExprKind::App {
                func: Box::new(global),
                arg: Box::new(super::local("x")),
                stage: Stage::Runtime,
                arg_first: false,
            },
            ty.clone(),
        );
        let mut param = parameter("x", ty.clone());
        param.stage = Stage::Runtime;
        expr(
            ExprKind::Lambda {
                params: vec![param],
                body: Box::new(application),
            },
            arrow.clone(),
        )
    };
    let mut ir = program(vec![
        ("inner", wrapper("read_foreign")),
        ("read", wrapper("inner")),
    ]);
    ir.modules[0].items.push(foreign);
    let roots = [("Example".into(), "read".into())];
    check(&ir, &roots).expect("reachable code is synchronous");
    let bytes = emit(&ir, &roots).expect("emit transitive WIT call");
    let engine = Engine::default();
    let module = wasmtime::Module::new(&engine, bytes).expect("validate core");
    let mut linker = wasmtime::Linker::new(&engine);
    linker
        .func_wrap("wit:test:compiler/source@1.0.0", "size", |n: i32| n + 12)
        .expect("declare WIT function");
    let mut store = Store::new(&engine, ());
    let guest = linker.instantiate(&mut store, &module).expect("link WIT");
    let read = guest
        .get_typed_func::<i32, i32>(&mut store, "Example.read")
        .expect("read root");
    assert_eq!(read.call(&mut store, 17).expect("call via wrapper"), 29);
}

#[test]
fn decimal_spelling_includes_all_digits_and_the_sign() {
    let text = named("Prelude", "String");
    let (a, af) = binding(
        "signed",
        "flick:rt",
        "showInt64",
        &named("Prelude", "Int64"),
        &text,
    );
    let (b, bf) = binding(
        "unsigned",
        "flick:rt",
        "showUInt64",
        &named("Prelude", "UInt64"),
        &text,
    );
    let (c, cf) = binding("zero", "flick:rt", "stringFromNumber", &super::int(), &text);
    let mut ir = program(vec![("signed", a), ("unsigned", b), ("zero", c)]);
    ir.modules[0].items.extend([af, bf, cf]);
    let roots = ["signed", "unsigned", "zero"].map(|s| ("Example".into(), s.into()));
    let engine = Engine::default();
    let module = wasmtime::Module::new(&engine, emit(&ir, &roots).expect("emit decimal functions"))
        .expect("validate");
    let mut store = Store::new(&engine, ());
    let guest = Instance::new(&mut store, &module, &[]).expect("instantiate");
    let signed = guest
        .get_typed_func::<i64, u32>(&mut store, "Example.signed")
        .expect("signed");
    let unsigned = guest
        .get_typed_func::<u64, u32>(&mut store, "Example.unsigned")
        .expect("unsigned");
    let zero = guest
        .get_typed_func::<i32, u32>(&mut store, "Example.zero")
        .expect("zero");
    let answers = [
        (
            signed.call(&mut store, i64::MIN).expect("minimum"),
            "-9223372036854775808",
        ),
        (
            unsigned.call(&mut store, u64::MAX).expect("maximum"),
            "18446744073709551615",
        ),
        (zero.call(&mut store, 0).expect("zero"), "0"),
    ];
    let mem = guest
        .get_memory(&mut store, "memory")
        .expect("memory")
        .data(&store);
    for (p, expected) in answers {
        let p = p as usize;
        let ptr = u32::from_le_bytes(mem[p..p + 4].try_into().expect("pointer")) as usize;
        let len = u32::from_le_bytes(mem[p + 4..p + 8].try_into().expect("UTF-16 length")) as usize;
        let units = mem[ptr..ptr + 2 * len]
            .as_chunks::<2>()
            .0
            .iter()
            .copied()
            .map(u16::from_le_bytes)
            .collect::<Vec<_>>();
        assert_eq!(String::from_utf16(&units).expect("decimal text"), expected);
    }
}
