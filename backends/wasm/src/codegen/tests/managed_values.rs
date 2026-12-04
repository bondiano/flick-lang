use flick_ir::{Stmt, TypeRef};
use wasmtime::{Instance, Store, TypedFunc};

use super::*;

fn string() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "String".into(),
        args: vec![],
    })
}

fn text_value(s: &str) -> Expr {
    expr(ExprKind::Lit(Lit::String(s.into())), string())
}

fn concat(a: Expr, b: Expr) -> Expr {
    expr(
        ExprKind::Binary(BinOp::Concat, Box::new(a), Box::new(b)),
        string(),
    )
}

fn scalar(n: i32) -> Expr {
    expr(ExprKind::Lit(Lit::Int(n)), int())
}

fn ty(e: &Expr) -> TypeRef {
    e.ty.clone().expect("concrete fixture type")
}

fn read(name: &str, ty: &TypeRef) -> Expr {
    expr(ExprKind::Local(name.into()), ty.clone())
}

fn record(fields: Vec<(&str, Expr)>) -> Expr {
    let shape = TypeRef::new(IrType::Record {
        fields: fields
            .iter()
            .map(|(name, value)| ((*name).into(), ty(value)))
            .collect(),
        tail: None,
    });
    let values = fields
        .into_iter()
        .map(|(name, value)| (name.into(), value))
        .collect();
    expr(ExprKind::Record(values), shape)
}

fn overlay(original: Expr, replacements: Vec<(&str, Expr)>) -> Expr {
    let shape = ty(&original);
    expr(
        ExprKind::RecordOverlay(Box::new(original), Box::new(record(replacements))),
        shape,
    )
}

fn bind(name: &str, value: Expr) -> Stmt {
    Stmt::let_typed(
        Pat::Bind(name.into()),
        vec![(name.into(), ty(&value))],
        value,
    )
}

fn block(stmts: Vec<Stmt>, value: Expr) -> Expr {
    let shape = ty(&value);
    expr(ExprKind::Block(stmts, Box::new(value)), shape)
}

fn counters(store: &mut Store<()>, module: &Instance) -> (TypedFunc<(), u32>, TypedFunc<u32, ()>) {
    (
        module
            .get_typed_func(&mut *store, "flick_heap_live_objects")
            .expect("live objects"),
        module
            .get_typed_func(&mut *store, "flick_release")
            .expect("release"),
    )
}

#[test]
fn nested_inline_fields_and_escaping_closure_survive_dropping_the_parent() -> wasmtime::Result<()> {
    let text = concat(text_value("left"), text_value(" right"));
    let nested = record(vec![("inner", record(vec![("text", text)]))]);
    let owner = read("outer", &ty(&nested));
    let result = owner
        .read_field("inner".into(), span())
        .read_field("text".into(), span());
    let closure = lambda(vec![parameter("ignored", int())], result);
    let fn_ty = ty(&closure);
    let inner = block(vec![bind("outer", nested)], closure);
    let invocation = call(read("get", &fn_ty), local("x"), string());
    let (mut store, module) = instance(
        "retain",
        lambda(
            vec![parameter("x", int())],
            block(vec![bind("get", inner)], invocation),
        ),
    );
    let (live, release) = counters(&mut store, &module);
    let f = module.get_typed_func::<i32, u32>(&mut store, "Example.retain")?;
    let memory = module
        .get_memory(&mut store, "memory")
        .expect("linear memory");
    let returned = f.call(&mut store, 5)?;
    assert_eq!(
        live.call(&mut store, ())?,
        2,
        "only the returned descriptor and backing survive"
    );
    let bytes = memory.data(&store);
    let ptr =
        u32::from_le_bytes(bytes[returned as usize..returned as usize + 4].try_into()?) as usize;
    let utf16: Vec<_> = "left right"
        .encode_utf16()
        .flat_map(u16::to_le_bytes)
        .collect();
    assert_eq!(&bytes[ptr..ptr + utf16.len()], utf16);
    release.call(&mut store, returned)?;
    assert_eq!(live.call(&mut store, ())?, 0);
    Ok(())
}

#[test]
fn a_raw_host_argument_still_owns_its_record_after_an_update() -> wasmtime::Result<()> {
    let original = record(vec![("a", local("x")), ("b", scalar(7))]);
    let row = ty(&original);
    let make = lambda(vec![parameter("x", int())], original);
    let set = lambda(
        vec![parameter("r", row.clone())],
        overlay(read("r", &row), vec![("a", scalar(99))]),
    );
    let get = lambda(
        vec![parameter("r", row.clone())],
        read("r", &row).read_field("a".into(), span()),
    );
    let ir = program(vec![("make", make), ("set", set), ("get", get)]);
    let roots = ["make", "set", "get"].map(|name| ("Example".into(), name.into()));
    let engine = Engine::default();
    let module = wasmtime::Module::new(&engine, emit(&ir, &roots)?)?;
    let mut store = Store::new(&engine, ());
    let module = Instance::new(&mut store, &module, &[])?;
    let (live, release) = counters(&mut store, &module);
    let reuse = module.get_typed_func::<(), u32>(&mut store, "flick_heap_in_place_reuses")?;
    let make = module.get_typed_func::<i32, u32>(&mut store, "Example.make")?;
    let set = module.get_typed_func::<u32, u32>(&mut store, "Example.set")?;
    let get = module.get_typed_func::<u32, i32>(&mut store, "Example.get")?;
    let old = make.call(&mut store, 42)?;
    let new = set.call(&mut store, old)?;
    assert_ne!(new, old);
    assert_eq!(reuse.call(&mut store, ())?, 0);
    assert_eq!(get.call(&mut store, old)?, 42);
    assert_eq!(get.call(&mut store, new)?, 99);
    release.call(&mut store, old)?;
    assert_eq!(get.call(&mut store, new)?, 99);
    release.call(&mut store, new)?;
    assert_eq!(live.call(&mut store, ())?, 0);
    Ok(())
}

#[test]
fn same_row_fields_are_read_before_reusing_the_unique_source() -> wasmtime::Result<()> {
    let original = record(vec![("a", local("x")), ("b", scalar(7))]);
    let row = ty(&original);
    let field = |name: &str| read("r", &row).read_field(name.into(), span());
    let swapped = overlay(read("r", &row), vec![("a", field("b")), ("b", field("a"))]);
    let body = block(
        vec![bind("r", original), bind("s", swapped)],
        read("s", &row).read_field("b".into(), span()),
    );
    let (mut store, module) = instance("swap", lambda(vec![parameter("x", int())], body));
    let f = module.get_typed_func::<i32, i32>(&mut store, "Example.swap")?;
    assert_eq!(f.call(&mut store, 31)?, 31);
    for (name, expected) in [
        ("flick_heap_in_place_reuses", 1),
        ("flick_heap_allocations", 1),
        ("flick_heap_live_objects", 0),
    ] {
        let count = module.get_typed_func::<(), u32>(&mut store, name)?;
        assert_eq!(count.call(&mut store, ())?, expected, "{name}");
    }
    Ok(())
}

#[test]
fn projected_record_at_offset_zero_keeps_its_parents_edges() -> wasmtime::Result<()> {
    // The projected inner record begins at the same address as the outer.
    // The enclosing allocation owns both dynamic strings, with another layout tag.
    let inner = record(vec![
        ("x", scalar(7)),
        ("y", concat(text_value("a"), text_value("b"))),
    ]);
    let outer = record(vec![
        ("a", inner),
        ("b", concat(text_value("c"), text_value("d"))),
    ]);
    let projected = outer.read_field("a".into(), span());
    let changed = overlay(projected, vec![("x", scalar(42))]);
    let shape = ty(&changed);
    let body = block(
        vec![bind("s", changed)],
        read("s", &shape).read_field("y".into(), span()),
    );
    let (mut store, module) = instance("inner", body);
    let f = module.get_typed_func::<(), u32>(&mut store, "Example.inner")?;
    let (live, release) = counters(&mut store, &module);
    let s = f.call(&mut store, ())?;
    let memory = module
        .get_memory(&mut store, "memory")
        .expect("linear memory");
    let data = memory.data(&store);
    let start = u32::from_le_bytes(data[s as usize..s as usize + 4].try_into()?) as usize;
    assert_eq!(&data[start..start + 4], b"a\0b\0");
    let count = module.get_typed_func::<(), u32>(&mut store, "flick_heap_in_place_reuses")?;
    assert_eq!(count.call(&mut store, ())?, 0);
    assert_eq!(live.call(&mut store, ())?, 2);
    release.call(&mut store, s)?;
    assert_eq!(live.call(&mut store, ())?, 0);
    Ok(())
}

#[test]
fn effectful_replacement_reads_the_original_mutable_base_first() -> wasmtime::Result<()> {
    let original = record(vec![("a", scalar(1)), ("b", scalar(2))]);
    let row = ty(&original);
    let variable = || expr(ExprKind::Var("r".into()), row.clone());
    let assign = Stmt::Assign(
        "r".into(),
        record(vec![("a", scalar(9)), ("b", scalar(77))]),
    );
    let change = overlay(variable(), vec![("a", block(vec![assign], scalar(42)))]);
    let body = block(
        vec![
            Stmt::Var {
                name: "r".into(),
                ty: Some(row.clone()),
                value: original,
            },
            bind("changed", change),
        ],
        add(
            read("changed", &row).read_field("b".into(), span()),
            variable().read_field("b".into(), span()),
        ),
    );
    let (mut store, module) = instance("snapshot", body);
    let f = module.get_typed_func::<(), i32>(&mut store, "Example.snapshot")?;
    let live = module.get_typed_func::<(), u32>(&mut store, "flick_heap_live_objects")?;
    assert_eq!(f.call(&mut store, ())?, 79);
    assert_eq!(live.call(&mut store, ())?, 0);
    Ok(())
}

#[test]
fn returning_a_capture_from_a_recursive_closure_keeps_its_environment_alive() -> wasmtime::Result<()>
{
    let arg = parameter("n", int());
    let signature = ty(&lambda(vec![arg.clone()], text_value("")));
    let done = expr(
        ExprKind::Binary(BinOp::Same, Box::new(local("n")), Box::new(scalar(0))),
        TypeRef::new(IrType::Named {
            module: "Prelude".into(),
            name: "Bool".into(),
            args: vec![],
        }),
    );
    let next = add(local("n"), scalar(-1));
    let recurse = call(read("walk", &signature), next, string());
    let body = expr(
        ExprKind::If(
            Box::new(done),
            Box::new(read("s", &string())),
            Box::new(recurse),
        ),
        string(),
    );
    let walk = Stmt::Fun {
        name: "walk".into(),
        rec: true,
        type_params: vec![],
        dicts: vec![],
        dict_constraints: vec![],
        ty: Some(signature.clone()),
        value: lambda(vec![arg], body),
    };
    let make = block(
        vec![bind("s", concat(text_value("a"), text_value("b"))), walk],
        read("walk", &signature),
    );
    let go = call(read("f", &signature), local("x"), string());
    let (mut store, module) = instance(
        "recursive",
        lambda(
            vec![parameter("x", int())],
            block(vec![bind("f", make)], go),
        ),
    );
    let (live, release) = counters(&mut store, &module);
    let f = module.get_typed_func::<i32, u32>(&mut store, "Example.recursive")?;
    let value = f.call(&mut store, 4)?;
    assert_eq!(live.call(&mut store, ())?, 2);
    let bytes = module
        .get_memory(&mut store, "memory")
        .expect("linear memory")
        .data(&store);
    let start = u32::from_le_bytes(bytes[value as usize..value as usize + 4].try_into()?) as usize;
    assert_eq!(&bytes[start..start + 4], b"a\0b\0");
    release.call(&mut store, value)?;
    assert_eq!(live.call(&mut store, ())?, 0);
    Ok(())
}
