use super::{expr, instance, int};
use flick_ir::{ExprKind, Lit};
use wasmtime::{Instance, Store, TypedFunc, WasmParams, WasmResults};

fn function<P: WasmParams, R: WasmResults>(
    instance: &Instance,
    store: &mut Store<()>,
    name: &str,
) -> TypedFunc<P, R> {
    instance
        .get_typed_func(store, name)
        .unwrap_or_else(|err| panic!("{name}: {err}"))
}

#[test]
fn managed_edges_and_interleaved_boundary_frames_have_independent_lifetimes() {
    let (mut store, module) = instance("one", expr(ExprKind::Lit(Lit::Int(1)), int()));
    let alloc = function::<(u32, u32), u32>(&module, &mut store, "flick_rc_alloc");
    let link = function::<(u32, u32), ()>(&module, &mut store, "flick_rc_link");
    let release = function::<u32, ()>(&module, &mut store, "flick_release");
    let unique = function::<u32, u32>(&module, &mut store, "flick_rc_unique");
    let live = function::<(), u32>(&module, &mut store, "flick_heap_live_objects");
    let bytes = function::<(), u32>(&module, &mut store, "flick_heap_live_bytes");
    let mark = function::<(), u32>(&module, &mut store, "flick_arena_mark");
    let reset = function::<u32, ()>(&module, &mut store, "flick_arena_reset");
    let abi = function::<(u32, u32, u32, u32), u32>(&module, &mut store, "cabi_realloc");
    let memory = module
        .get_memory(&mut store, "memory")
        .expect("guest memory");
    let outer = mark.call(&mut store, ()).expect("run generated Wasm");
    let input = abi
        .call(&mut store, (0, 0, 8, 16))
        .expect("run generated Wasm");
    let parent = alloc.call(&mut store, (24, 8)).expect("run generated Wasm");
    let inner = mark.call(&mut store, ()).expect("run generated Wasm");
    let temporary = abi
        .call(&mut store, (0, 0, 32, 31))
        .expect("run generated Wasm");
    let child = alloc
        .call(&mut store, (24, 16))
        .expect("run generated Wasm");
    memory
        .write(&mut store, input as usize, b"outer")
        .expect("run generated Wasm");
    memory
        .write(&mut store, child as usize, b"child")
        .expect("run generated Wasm");
    link.call(&mut store, (parent, child + 3))
        .expect("run generated Wasm");
    link.call(&mut store, (parent, child))
        .expect("run generated Wasm");
    link.call(&mut store, (parent, temporary))
        .expect("run generated Wasm");
    assert_eq!(
        unique.call(&mut store, parent).expect("run generated Wasm"),
        1
    );
    assert_eq!(
        unique
            .call(&mut store, parent + 3)
            .expect("run generated Wasm"),
        0
    );
    assert_eq!(
        unique.call(&mut store, child).expect("run generated Wasm"),
        0
    );
    release.call(&mut store, child).expect("run generated Wasm");
    reset.call(&mut store, inner).expect("run generated Wasm");
    assert_eq!(
        mark.call(&mut store, ()).expect("run generated Wasm"),
        inner
    );
    assert_eq!(
        &memory.data(&store)[input as usize..input as usize + 5],
        b"outer"
    );
    reset.call(&mut store, outer).expect("run generated Wasm");
    assert_eq!(
        &memory.data(&store)[child as usize..child as usize + 5],
        b"child"
    );
    assert_eq!(live.call(&mut store, ()).expect("run generated Wasm"), 2);
    assert_eq!(bytes.call(&mut store, ()).expect("run generated Wasm"), 48);
    release
        .call(&mut store, parent)
        .expect("run generated Wasm");
    assert_eq!(live.call(&mut store, ()).expect("run generated Wasm"), 0);
    assert_eq!(bytes.call(&mut store, ()).expect("run generated Wasm"), 0);
}

#[test]
fn last_release_reclaims_a_deep_chain_and_recycles_non_top_blocks() {
    let (mut store, module) = instance("one", expr(ExprKind::Lit(Lit::Int(1)), int()));
    let alloc = function::<(u32, u32), u32>(&module, &mut store, "flick_rc_alloc");
    let link = function::<(u32, u32), ()>(&module, &mut store, "flick_rc_link");
    let release = function::<u32, ()>(&module, &mut store, "flick_release");
    let live = function::<(), u32>(&module, &mut store, "flick_heap_live_objects");
    let mut tail = alloc.call(&mut store, (4, 4)).expect("run generated Wasm");
    for _ in 0..10_000 {
        let root = alloc.call(&mut store, (4, 4)).expect("run generated Wasm");
        link.call(&mut store, (root, tail))
            .expect("run generated Wasm");
        release.call(&mut store, tail).expect("run generated Wasm");
        tail = root;
    }
    assert_eq!(
        live.call(&mut store, ()).expect("run generated Wasm"),
        10_001
    );
    release.call(&mut store, tail).expect("run generated Wasm");
    assert_eq!(live.call(&mut store, ()).expect("run generated Wasm"), 0);
    let first = alloc
        .call(&mut store, (256, 16))
        .expect("run generated Wasm");
    let second = alloc
        .call(&mut store, (256, 16))
        .expect("run generated Wasm");
    release.call(&mut store, first).expect("run generated Wasm");
    let recycled = alloc
        .call(&mut store, (256, 16))
        .expect("run generated Wasm");
    assert_eq!(recycled, first);
    release
        .call(&mut store, second)
        .expect("run generated Wasm");
    release
        .call(&mut store, recycled)
        .expect("run generated Wasm");
}

#[test]
fn copied_edges_keep_large_interior_views_alive_across_page_map_leaves() {
    let (mut store, module) = instance("one", expr(ExprKind::Lit(Lit::Int(1)), int()));
    let alloc = function::<(u32, u32), u32>(&module, &mut store, "flick_rc_alloc");
    let link = function::<(u32, u32), ()>(&module, &mut store, "flick_rc_link");
    let copy = function::<(u32, u32), ()>(&module, &mut store, "flick_rc_copy_edges");
    let drop_value = function::<u32, ()>(&module, &mut store, "flick_release");
    let live = function::<(), u32>(&module, &mut store, "flick_heap_live_objects");
    let payload = alloc
        .call(&mut store, (17 << 20, 1 << 16))
        .expect("large allocation");
    assert_eq!(payload % (1 << 16), 0);
    let source = alloc.call(&mut store, (8, 4)).expect("source");
    let dest = alloc.call(&mut store, (8, 4)).expect("destination");
    link.call(&mut store, (source, payload + (16 << 20)))
        .expect("interior edge");
    copy.call(&mut store, (dest, source)).expect("copy edges");
    copy.call(&mut store, (dest, dest)).expect("same storage");
    drop_value
        .call(&mut store, payload)
        .expect("transfer to parents");
    drop_value.call(&mut store, source).expect("first parent");
    assert_eq!(live.call(&mut store, ()).expect("objects"), 2);
    drop_value.call(&mut store, dest).expect("second parent");
    assert_eq!(live.call(&mut store, ()).expect("objects"), 0);
}

#[test]
fn canonical_resize_keeps_prefix_and_an_invalid_reset_preserves_the_frame() {
    let (mut store, module) = instance("one", expr(ExprKind::Lit(Lit::Int(1)), int()));
    let abi = function::<(u32, u32, u32, u32), u32>(&module, &mut store, "cabi_realloc");
    let mark = function::<(), u32>(&module, &mut store, "flick_arena_mark");
    let reset = function::<u32, ()>(&module, &mut store, "flick_arena_reset");
    let original = mark.call(&mut store, ()).expect("initial arena");
    let ptr = abi.call(&mut store, (0, 0, 8, 80)).expect("input");
    let memory = module.get_memory(&mut store, "memory").expect("memory");
    memory
        .write(&mut store, ptr as usize, b"abc")
        .expect("write input");
    let short = abi.call(&mut store, (ptr, 80, 16, 2)).expect("shrink");
    assert_eq!(short % 16, 0);
    assert_eq!(
        &memory.data(&store)[short as usize..short as usize + 2],
        b"ab"
    );
    let current = mark.call(&mut store, ()).expect("current arena");
    assert!(reset.call(&mut store, 0).is_err());
    assert_eq!(mark.call(&mut store, ()).expect("intact arena"), current);
    reset.call(&mut store, original).expect("reclaim frame");
    assert_eq!(mark.call(&mut store, ()).expect("empty arena"), original);
}

#[test]
fn an_exclusive_record_rewrite_is_counted_separately_from_pool_recycling() {
    use flick_ir::{IrType, Pat, Stmt, TypeRef};
    let ty = TypeRef::new(IrType::Record {
        fields: vec![("x".into(), int())],
        tail: None,
    });
    let field = |n| ("x".into(), expr(ExprKind::Lit(Lit::Int(n)), int()));
    let record = expr(ExprKind::Record(vec![field(11)]), ty.clone());
    let bound = expr(ExprKind::Local("v".into()), ty.clone());
    let update = expr(
        ExprKind::Update(Box::new(bound), vec![field(42)]),
        ty.clone(),
    );
    let body = expr(
        ExprKind::Block(
            vec![Stmt::let_typed(
                Pat::Bind("v".into()),
                vec![("v".into(), ty)],
                record,
            )],
            Box::new(update.read_field("x".into(), super::span())),
        ),
        int(),
    );
    let (mut store, module) = instance("update", body);
    let call = function::<(), i32>(&module, &mut store, "Example.update");
    let in_place = function::<(), u32>(&module, &mut store, "flick_heap_in_place_reuses");
    let pool = function::<(), u32>(&module, &mut store, "flick_heap_reuses");
    assert_eq!(call.call(&mut store, ()).expect("first update"), 42);
    assert_eq!(in_place.call(&mut store, ()).expect("cell rewrites"), 1);
    assert_eq!(pool.call(&mut store, ()).expect("pool recycling"), 0);
    assert_eq!(call.call(&mut store, ()).expect("second update"), 42);
    assert_eq!(in_place.call(&mut store, ()).expect("cell rewrites"), 2);
    assert_eq!(pool.call(&mut store, ()).expect("pool recycling"), 1);
}
