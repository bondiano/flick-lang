//! Reusable WIT and WASI component packaging atop LLVM-compiled `wasm32` core
//! modules (`#2537`).
//!
//! Keeps LLVM responsible for all executable Flick code while separating the
//! private Perceus RC layout from the Component Model Canonical ABI (`cabi_realloc`,
//! `cm32p2_realloc`, `post-return` arena frames, `StringEncoding::UTF16`, and
//! validated imports/exports).

mod reencode;

use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, ValType};
use wit_component::{ComponentEncoder, StringEncoding, embed_component_metadata};
use wit_parser::abi::{AbiVariant, WasmType};
use wit_parser::{
    Function as WitFunction, FunctionKind, ManglingAndAbi, Resolve, SourceMap, Type, WasmExport,
    WasmExportKind, WasmImport, WorldId, WorldItem, WorldKey,
};

use self::reencode::{Adapters, CoreInfo};

const ABI: ManglingAndAbi = ManglingAndAbi::Standard32;

const WASI_CLI_COMMAND_WIT: &str = "package wasi:cli@0.2.0; interface run { run: func() -> result; } world command { export run; }";

/// Options governing WIT world validation and component wrapping.
#[derive(Debug, Clone, Copy, Default)]
pub struct PackOptions {
    /// Whether async/WASIp3 functions are permitted by the target host profile.
    /// Synchronous profiles (`false`) explicitly refuse async worlds before packaging.
    pub allow_async: bool,
}

/// Wraps an LLVM-compiled `wasm32` core module into a validated WIT WebAssembly Component.
pub fn package_wit_component(
    core_wasm: &[u8],
    wit_source: &str,
    world_name: Option<&str>,
    options: PackOptions,
) -> Result<Vec<u8>, String> {
    let (resolve, world_id) = parse_world(wit_source, world_name)?;
    validate_world_profile(&resolve, world_id, options)?;
    wrap_core(core_wasm, &resolve, world_id, None)
}

/// Wraps an LLVM-compiled `wasm32` core module into a validated `wasi:cli/command@0.2.0`
/// component whose `wasi:cli/run@0.2.0#run` invokes `entry_export(0)`.
pub fn package_wasi_command(core_wasm: &[u8], entry_export: &str) -> Result<Vec<u8>, String> {
    let (resolve, world_id) = parse_world(WASI_CLI_COMMAND_WIT, Some("command"))?;
    wrap_core(core_wasm, &resolve, world_id, Some(entry_export))
}

fn parse_world(wit_source: &str, world_name: Option<&str>) -> Result<(Resolve, WorldId), String> {
    let mut map = SourceMap::default();
    map.push_str("world.wit", wit_source);
    let group = map.parse().map_err(|(m, e)| e.render(&m))?;
    let mut resolve = Resolve::default();
    let pkg = resolve
        .push_group(group)
        .map_err(|e| resolve.render_error(&e.into()))?;
    let world_id = resolve
        .select_world(&[pkg], world_name)
        .map_err(|e| resolve.render_error(&e))?;
    Ok((resolve, world_id))
}

fn validate_world_profile(
    resolve: &Resolve,
    world_id: WorldId,
    options: PackOptions,
) -> Result<(), String> {
    if options.allow_async {
        return Ok(());
    }
    for (is_import, key, func) in world_functions(resolve, world_id) {
        if matches!(
            func.kind,
            FunctionKind::AsyncFreestanding
                | FunctionKind::AsyncMethod(_)
                | FunctionKind::AsyncStatic(_)
        ) {
            let dir = if is_import { "import" } else { "export" };
            return Err(format!(
                "async WIT {dir} `{}` requires an async-capable host profile (refused in synchronous profile)",
                func.name
            ));
        }
        if is_import
            && let Some(k) = key
            && resolve
                .name_world_key(k)
                .starts_with("wasi:clocks/monotonic-clock@0.3")
        {
            return Err(format!(
                "WASIp3 import `{}` requires an external async host profile (refused in synchronous profile)",
                resolve.name_world_key(k)
            ));
        }
    }
    Ok(())
}

fn world_functions(
    resolve: &Resolve,
    world_id: WorldId,
) -> Vec<(bool, Option<&WorldKey>, &WitFunction)> {
    let world = &resolve.worlds[world_id];
    let mut out = Vec::new();
    for (is_import, items) in [(true, &world.imports), (false, &world.exports)] {
        for (key, item) in items {
            match item {
                WorldItem::Function(f) => out.push((is_import, None, f)),
                WorldItem::Interface { id, .. } => {
                    for f in resolve.interfaces[*id].functions.values() {
                        out.push((is_import, Some(key), f));
                    }
                }
                WorldItem::Type { .. } => {}
            }
        }
    }
    out
}

struct RuntimeFns {
    realloc: u32,
    mark: u32,
    reset: u32,
    lift_utf16: u32,
    lower_utf16: u32,
    enter: u32,
    close: u32,
}

fn mem(offset: u64) -> MemArg {
    MemArg {
        offset,
        align: 2,
        memory_index: 0,
    }
}

fn wasm_val_type(ty: WasmType) -> ValType {
    match ty {
        WasmType::I32 | WasmType::Pointer | WasmType::Length => ValType::I32,
        WasmType::I64 | WasmType::PointerOrI64 => ValType::I64,
        WasmType::F32 => ValType::F32,
        WasmType::F64 => ValType::F64,
    }
}

fn map_sig(tys: &[WasmType]) -> Vec<ValType> {
    tys.iter().copied().map(wasm_val_type).collect()
}

fn is_scalar_wit(ty: &Type) -> Option<ValType> {
    match ty {
        Type::Bool
        | Type::S8
        | Type::U8
        | Type::S16
        | Type::U16
        | Type::S32
        | Type::U32
        | Type::Char => Some(ValType::I32),
        Type::S64 | Type::U64 => Some(ValType::I64),
        Type::F32 => Some(ValType::F32),
        Type::F64 => Some(ValType::F64),
        _ => None,
    }
}

fn wrap_core(
    core_wasm: &[u8],
    resolve: &Resolve,
    world_id: WorldId,
    wasi_entry: Option<&str>,
) -> Result<Vec<u8>, String> {
    let core = CoreInfo::read(core_wasm)?;
    if !core.has_global_section {
        return Err("LLVM core Wasm module has no global section".into());
    }
    let mut adapters = Adapters::new(&core, resolve.wasm_export_name(ABI, WasmExport::Memory));
    let rt = build_frame_helpers(&mut adapters)?;

    for (index, (imp_mod, imp_name)) in core.imports.iter().enumerate() {
        let iface = imp_mod
            .strip_prefix("wit:")
            .ok_or_else(|| format!("unexpected core Wasm import `{imp_mod}#{imp_name}`"))?;
        let (_, key, func) = world_functions(resolve, world_id)
            .into_iter()
            .find(|(is_imp, k, f)| {
                *is_imp
                    && k.map_or("$root".to_owned(), |wk| resolve.name_world_key(wk)) == iface
                    && f.name == *imp_name
            })
            .ok_or_else(|| format!("selected WIT world has no import `{iface}#{imp_name}`"))?;
        let sig = resolve.wasm_signature(AbiVariant::GuestImport, func);
        let bridge = build_import_bridge(
            &mut adapters,
            u32::try_from(index).expect("import index"),
            func,
            &rt,
        )?;
        let (wit_mod, wit_field) = resolve.wasm_import_name(
            ABI,
            WasmImport::Func {
                interface: key,
                func,
            },
        );
        adapters.import(
            wit_mod,
            wit_field,
            map_sig(&sig.params),
            map_sig(&sig.results),
            bridge,
        );
    }

    for (is_imp, key, func) in world_functions(resolve, world_id) {
        if is_imp {
            continue;
        }
        let sig = resolve.wasm_signature(AbiVariant::GuestExport, func);
        let normal_body = if let Some(entry_export) = wasi_entry {
            let target = core.func(entry_export)?;
            let mut f = Function::new([]);
            f.instruction(&I::Call(rt.enter));
            f.instruction(&I::I32Const(0));
            f.instruction(&I::Call(target));
            f.instruction(&I::Drop);
            f.instruction(&I::I32Const(0));
            f.instruction(&I::End);
            f
        } else {
            let target = core.func(&func.name)?;
            build_export_wrapper(target, func, &rt)?
        };
        let normal_idx = adapters.define(map_sig(&sig.params), map_sig(&sig.results), normal_body);
        let normal_name = resolve.wasm_export_name(
            ABI,
            WasmExport::Func {
                interface: key,
                func,
                kind: WasmExportKind::Normal,
            },
        );
        adapters.export(normal_name, normal_idx);

        let mut post = Function::new([]);
        post.instruction(&I::Call(rt.close));
        post.instruction(&I::End);
        let post_idx = adapters.define(map_sig(&sig.results), Vec::new(), post);
        let post_name = resolve.wasm_export_name(
            ABI,
            WasmExport::Func {
                interface: key,
                func,
                kind: WasmExportKind::PostReturn,
            },
        );
        adapters.export(post_name, post_idx);
    }

    let mut adapted = adapters.encode(core_wasm)?;
    embed_component_metadata(
        &mut adapted,
        resolve,
        world_id,
        StringEncoding::UTF16,
        false,
    )
    .map_err(|e| format!("WIT metadata embedding failed: {e:#}"))?;
    ComponentEncoder::default()
        .module(&adapted)
        .and_then(|enc| enc.validate(true).encode())
        .map_err(|e| format!("WIT component encoding failed: {e:#}"))
}

fn build_frame_helpers(adapters: &mut Adapters<'_>) -> Result<RuntimeFns, String> {
    let core = adapters.core;
    let realloc = core.func("cabi_realloc")?;
    let mark = core.func("flick_arena_mark")?;
    let reset = core.func("flick_arena_reset")?;
    let lift_utf16 = core.func("flick_cabi_lift_utf16")?;
    let lower_utf16 = core.func("flick_cabi_lower_utf16")?;
    let pending = core.globals;
    let active = pending + 1;

    let mut track = Function::new([]);
    track.instruction(&I::GlobalGet(pending));
    track.instruction(&I::I32Eqz);
    track.instruction(&I::If(BlockType::Empty));
    track.instruction(&I::Call(mark));
    track.instruction(&I::GlobalSet(pending));
    track.instruction(&I::End);
    for p in 0..4 {
        track.instruction(&I::LocalGet(p));
    }
    track.instruction(&I::Call(realloc));
    track.instruction(&I::End);
    let tracked = adapters.define(vec![ValType::I32; 4], vec![ValType::I32], track);
    adapters.export("cm32p2_realloc".into(), tracked);

    let mut enter_fn = Function::new([(2, ValType::I32)]);
    enter_fn.instruction(&I::GlobalGet(pending));
    enter_fn.instruction(&I::If(BlockType::Result(ValType::I32)));
    enter_fn.instruction(&I::GlobalGet(pending));
    enter_fn.instruction(&I::Else);
    enter_fn.instruction(&I::Call(mark));
    enter_fn.instruction(&I::End);
    enter_fn.instruction(&I::LocalSet(0));
    for v in [0, 0, 4, 8] {
        enter_fn.instruction(&I::I32Const(v));
    }
    enter_fn.instruction(&I::Call(realloc));
    enter_fn.instruction(&I::LocalTee(1));
    enter_fn.instruction(&I::LocalGet(0));
    enter_fn.instruction(&I::I32Store(mem(0)));
    enter_fn.instruction(&I::LocalGet(1));
    enter_fn.instruction(&I::GlobalGet(active));
    enter_fn.instruction(&I::I32Store(mem(4)));
    enter_fn.instruction(&I::LocalGet(1));
    enter_fn.instruction(&I::GlobalSet(active));
    enter_fn.instruction(&I::I32Const(0));
    enter_fn.instruction(&I::GlobalSet(pending));
    enter_fn.instruction(&I::End);
    let enter = adapters.define(Vec::new(), Vec::new(), enter_fn);

    let mut close_fn = Function::new([(1, ValType::I32)]);
    close_fn.instruction(&I::GlobalGet(active));
    close_fn.instruction(&I::I32Eqz);
    close_fn.instruction(&I::If(BlockType::Empty));
    close_fn.instruction(&I::Unreachable);
    close_fn.instruction(&I::End);
    close_fn.instruction(&I::GlobalGet(active));
    close_fn.instruction(&I::LocalTee(0));
    close_fn.instruction(&I::I32Load(mem(4)));
    close_fn.instruction(&I::GlobalSet(active));
    close_fn.instruction(&I::LocalGet(0));
    close_fn.instruction(&I::I32Load(mem(0)));
    close_fn.instruction(&I::Call(reset));
    close_fn.instruction(&I::I32Const(0));
    close_fn.instruction(&I::GlobalSet(pending));
    close_fn.instruction(&I::End);
    let close = adapters.define(Vec::new(), Vec::new(), close_fn);

    Ok(RuntimeFns {
        realloc,
        mark,
        reset,
        lift_utf16,
        lower_utf16,
        enter,
        close,
    })
}

fn build_import_bridge(
    adapters: &mut Adapters<'_>,
    import_index: u32,
    func: &WitFunction,
    rt: &RuntimeFns,
) -> Result<u32, String> {
    let mut native_params = Vec::with_capacity(func.params.len());
    for param in &func.params {
        let Some(vt) = is_scalar_wit(&param.ty) else {
            return Err(format!(
                "unsupported WIT import parameter type in `{}`",
                func.name
            ));
        };
        native_params.push(vt);
    }
    let param_count = u32::try_from(native_params.len()).expect("param count");
    match &func.result {
        Some(Type::String) => {
            let mark_l = param_count;
            let ret_l = param_count + 1;
            let lifted_l = param_count + 2;
            let mut f = Function::new([(3, ValType::I32)]);
            f.instruction(&I::Call(rt.mark));
            f.instruction(&I::LocalSet(mark_l));
            for v in [0, 0, 4, 8] {
                f.instruction(&I::I32Const(v));
            }
            f.instruction(&I::Call(rt.realloc));
            f.instruction(&I::LocalSet(ret_l));
            for i in 0..param_count {
                f.instruction(&I::LocalGet(i));
            }
            f.instruction(&I::LocalGet(ret_l));
            f.instruction(&I::Call(import_index));
            f.instruction(&I::LocalGet(ret_l));
            f.instruction(&I::I32Load(mem(0)));
            f.instruction(&I::LocalGet(ret_l));
            f.instruction(&I::I32Load(mem(4)));
            f.instruction(&I::Call(rt.lift_utf16));
            f.instruction(&I::LocalTee(lifted_l));
            f.instruction(&I::I32Eqz);
            f.instruction(&I::If(BlockType::Empty));
            f.instruction(&I::Unreachable);
            f.instruction(&I::End);
            f.instruction(&I::LocalGet(mark_l));
            f.instruction(&I::Call(rt.reset));
            f.instruction(&I::LocalGet(lifted_l));
            f.instruction(&I::End);
            Ok(adapters.define(native_params, vec![ValType::I32], f))
        }
        Some(ty) => {
            let Some(ret_vt) = is_scalar_wit(ty) else {
                return Err(format!(
                    "unsupported WIT import return type in `{}`",
                    func.name
                ));
            };
            let mut f = Function::new([]);
            for i in 0..param_count {
                f.instruction(&I::LocalGet(i));
            }
            f.instruction(&I::Call(import_index));
            f.instruction(&I::End);
            Ok(adapters.define(native_params, vec![ret_vt], f))
        }
        None => {
            let mut f = Function::new([]);
            for i in 0..param_count {
                f.instruction(&I::LocalGet(i));
            }
            f.instruction(&I::Call(import_index));
            f.instruction(&I::I32Const(0));
            f.instruction(&I::End);
            Ok(adapters.define(native_params, vec![ValType::I32], f))
        }
    }
}

fn build_export_wrapper(
    target: u32,
    func: &WitFunction,
    rt: &RuntimeFns,
) -> Result<Function, String> {
    let mut flat_count: u32 = 0;
    for param in &func.params {
        match &param.ty {
            Type::String => flat_count += 2,
            t if is_scalar_wit(t).is_some() => flat_count += 1,
            _ => {
                return Err(format!(
                    "unsupported WIT export parameter type in `{}`",
                    func.name
                ));
            }
        }
    }
    let returns_string = matches!(func.result, Some(Type::String));
    let extra_i32 = u32::from(returns_string) * 2 + 1;
    let mut f = Function::new([(extra_i32, ValType::I32)]);
    let lifted_local = flat_count;
    let guest_res_local = flat_count + 1;
    let out_pair_local = flat_count + 2;

    f.instruction(&I::Call(rt.enter));

    let mut cur_param: u32 = 0;
    for param in &func.params {
        if param.ty == Type::String {
            f.instruction(&I::LocalGet(cur_param));
            f.instruction(&I::LocalGet(cur_param + 1));
            f.instruction(&I::Call(rt.lift_utf16));
            f.instruction(&I::LocalTee(lifted_local));
            f.instruction(&I::I32Eqz);
            f.instruction(&I::If(BlockType::Empty));
            f.instruction(&I::Unreachable);
            f.instruction(&I::End);
            f.instruction(&I::LocalGet(lifted_local));
            cur_param += 2;
        } else {
            f.instruction(&I::LocalGet(cur_param));
            cur_param += 1;
        }
    }
    f.instruction(&I::Call(target));

    match &func.result {
        Some(Type::String) => {
            f.instruction(&I::LocalSet(guest_res_local));
            for v in [0, 0, 4, 8] {
                f.instruction(&I::I32Const(v));
            }
            f.instruction(&I::Call(rt.realloc));
            f.instruction(&I::LocalSet(out_pair_local));
            f.instruction(&I::LocalGet(guest_res_local));
            f.instruction(&I::LocalGet(out_pair_local));
            f.instruction(&I::Call(rt.lower_utf16));
            f.instruction(&I::I32Eqz);
            f.instruction(&I::If(BlockType::Empty));
            f.instruction(&I::Unreachable);
            f.instruction(&I::End);
            f.instruction(&I::LocalGet(out_pair_local));
        }
        Some(t) if is_scalar_wit(t).is_some() => {}
        None => {
            f.instruction(&I::Drop);
        }
        _ => {
            return Err(format!(
                "unsupported WIT export return type in `{}`",
                func.name
            ));
        }
    }
    f.instruction(&I::End);
    Ok(f)
}
