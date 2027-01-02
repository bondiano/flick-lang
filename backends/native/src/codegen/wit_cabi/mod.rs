//! Full WIT Canonical ABI LLVM IR emitter (`#2542`).
//!
//! Emits `@cm32p2_realloc`, call-scoped arena frame entry/close helpers,
//! recursive linear-memory lift/lower functions, WIT import bridges, WIT export
//! wrappers + `cabi_post_*`, and WASI `wasi:cli/run@0.2.0#run` directly as an
//! LLVM CGU, paired with `wit-component` custom-section metadata for host-side
//! component encoding.

mod bridge;
mod export;
mod lift;
mod lower;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::rc::Rc;
use std::{iter, ptr};

use flick_backend::BuildRequest;
use flick_backend_support::specialize::{SpecializedProgram, SymbolId};
use flick_ir::{ItemKind, Program, Span, TypeRef};
use wit_component::{StringEncoding, metadata as wit_metadata};
use wit_parser::{Function as WitFunction, ManglingAndAbi, WorldKey};

use crate::component::world::{WitWorld, find_monomorphic_value};

use super::CodegenError;
use super::cgu::CguUnit;
use super::ir_writer::{FuncWriter, ModuleWriter, SourceIndex};
use super::runtime_calls::RuntimeEmitter;
use super::tail_trampoline::FnSig;
use super::target::TargetProfile;
use super::unboxed::UnboxedCatalog;
use super::wasm_err::WasmFailPlan;
use super::wit_shape::{WitCallShape, WitKind, WitShape, WitShapeBuilder};

use self::bridge::emit_import_bridge;
use self::export::{emit_wasi_export, emit_wit_export};
use self::lift::emit_lift_fn;
use self::lower::emit_lower_fn;

pub(super) const ABI: ManglingAndAbi = ManglingAndAbi::Standard32;

/// Metadata emitted by `backends/native` so the host `flick` CLI attaches the
/// `"component-type"` custom section and encodes a validated WebAssembly Component.
#[derive(Debug, Clone)]
pub struct WitComponentPack {
    /// Raw bytes produced by `wit_component::metadata::encode`.
    pub metadata_bytes: Vec<u8>,
    /// Output filename inside `dist/` (e.g. `"component.wasm"` or `"main.wasm"`).
    pub output_path: String,
    /// Output artifact ID matching any WASI `Launch` (`"component"` or `"command:<entry>"`).
    pub output_id: String,
    /// Whether this component is a `wasi:cli/command@0.2.0` executable.
    pub wasi_command: bool,
}

/// Emitted WIT Canonical ABI CGU + linker export list + component metadata.
pub struct EmittedWitCabi {
    pub cgu: CguUnit,
    pub exports: Vec<String>,
    pub pack: WitComponentPack,
}

/// How the symbol of every bridge to a function of the host starts.
pub(super) const BRIDGE_PREFIX: &str = "__flick_wit_bridge_";

/// Deterministic internal LLVM symbol name for a WIT import bridge function.
#[must_use]
pub fn wit_bridge_symbol(wit_mod: &str, wit_name: &str) -> String {
    let mut out = String::from(BRIDGE_PREFIX);
    for ch in wit_mod
        .bytes()
        .chain(iter::once(b'#'))
        .chain(wit_name.bytes())
    {
        if ch.is_ascii_alphanumeric() {
            out.push(char::from(ch));
        } else {
            let _ = write!(out, "_{ch:02x}");
        }
    }
    out
}

/// Validates and emits the WIT Canonical ABI LLVM CGU for `world`.
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "wires world, request, specialized roots, signatures, fail plan, and catalog"
)]
pub fn emit_wit_cabi_cgu(
    world: &WitWorld,
    request: &BuildRequest,
    program: &Program,
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    wasm_fail_plan: &WasmFailPlan,
    catalog: &mut UnboxedCatalog,
    profile: TargetProfile,
    sources: &SourceIndex,
    imported_wit_symbols: &[(String, String)],
) -> Result<EmittedWitCabi, CodegenError> {
    let mut mw = ModuleWriter::new(profile, false);
    let mut rt = RuntimeEmitter::new(profile);
    rt.require_wit_cabi(&mut mw);
    rt.require_trap(&mut mw);

    let mut wit_exports = Vec::new();
    emit_frame_helpers(&mut mw, &mut wit_exports);

    let mut helpers = HelperRegistry::new();

    // 1. Validate and emit WIT import bridges for every `wit:` foreign actually called.
    for (wit_mod, wit_name) in imported_wit_symbols {
        let (flick_ty, span) =
            find_foreign_sig(program, wit_mod, wit_name).map_err(CodegenError::program)?;
        world
            .check_foreign_grant(
                request,
                wit_mod,
                wit_name,
                flick_backend::Span {
                    file: span.file.index(),
                    start: span.start,
                    end: span.end,
                },
            )
            .map_err(|diags| {
                let d = &diags[0];
                CodegenError::at(span, d.message.clone())
            })?;
        let (iface, func) =
            find_world_import(world, wit_mod, wit_name).map_err(|e| CodegenError::at(span, e))?;
        let call_shape = {
            let mut builder = WitShapeBuilder::new(&world.resolve, world.id, program, catalog)
                .map_err(CodegenError::program)?;
            builder.pair_call(func, flick_ty).map_err(|e| {
                CodegenError::at(
                    span,
                    format!("invalid WIT import {wit_mod}#{wit_name}: {e}"),
                )
            })?
        };
        helpers.ensure_call(&call_shape, catalog, &mut mw, &mut rt)?;
        emit_import_bridge(
            world,
            iface,
            func,
            wit_mod,
            wit_name,
            &call_shape,
            &helpers,
            catalog,
            &mut mw,
            &mut rt,
        )?;
    }

    // 2. Validate and emit WIT exports (or WASI command entry).
    let (output_path, output_id) = if world.wasi_command {
        let entry = request
            .entries
            .first()
            .ok_or_else(|| CodegenError::program("the native/wasm32-wasi target needs an entry"))?;
        emit_wasi_export(
            world,
            entry,
            specialized,
            sigs,
            wasm_fail_plan,
            &mut mw,
            &mut rt,
            &mut wit_exports,
        )?;
        (
            format!("{}.wasm", entry.name),
            format!("command:{}", entry.name),
        )
    } else {
        for (idx, (iface, func)) in world.functions(false).into_iter().enumerate() {
            let export_name = world.name(iface, func);
            let host_exp = request
                .exports
                .iter()
                .find(|e| e.name == export_name)
                .ok_or_else(|| {
                    CodegenError::program(format!("missing WIT export {export_name}"))
                })?;
            let exp_span = Span {
                file: flick_ir::FileId::new(host_exp.span.file),
                start: host_exp.span.start,
                end: host_exp.span.end,
            };
            let flick_ty = find_monomorphic_value(program, &host_exp.symbol)
                .map_err(|e| CodegenError::at(exp_span, e))?;
            let call_shape = {
                let mut builder = WitShapeBuilder::new(&world.resolve, world.id, program, catalog)
                    .map_err(CodegenError::program)?;
                builder.pair_call(func, flick_ty).map_err(|e| {
                    CodegenError::at(exp_span, format!("invalid WIT export {export_name}: {e}"))
                })?
            };
            helpers.ensure_call(&call_shape, catalog, &mut mw, &mut rt)?;
            let root_key = (host_exp.symbol.module.clone(), host_exp.symbol.name.clone());
            let sym = specialized.roots.get(&root_key).ok_or_else(|| {
                CodegenError::at(
                    exp_span,
                    format!(
                        "WIT export `{export_name}` target `{}.{}` was not specialized",
                        root_key.0, root_key.1
                    ),
                )
            })?;
            let sig = sigs.get(sym).ok_or_else(|| {
                CodegenError::at(exp_span, format!("missing LLVM signature for `{sym}`"))
            })?;
            let trap_on_err = wasm_fail_plan.fn_may_fail(sym);
            emit_wit_export(
                world,
                iface,
                func,
                idx,
                &call_shape,
                sig,
                trap_on_err,
                &helpers,
                catalog,
                &mut mw,
                &mut rt,
                &mut wit_exports,
            )?;
        }
        ("component.wasm".to_owned(), "component".to_owned())
    };

    let metadata_bytes =
        wit_metadata::encode(&world.resolve, world.id, StringEncoding::UTF16, None, false)
            .map_err(|e| CodegenError::program(format!("WIT metadata encoding failed: {e:#}")))?;

    let emit_header = rt.usage.needs_header_type();
    let emit_cps = rt.usage.has_effects();
    let agg_defs = catalog.format_type_defs();
    let wasm_imports = mw.wasm_imports.clone();
    let llvm_ir = mw.finish(sources, emit_header, emit_cps, &agg_defs);

    let cgu = CguUnit {
        id: "wit_cabi".into(),
        filename: "wit_cabi.ll".into(),
        modules: Vec::new(),
        symbol_count: 0,
        deps: Vec::new(),
        llvm_ir,
        source_map: Vec::new(),
        wasm_imports,
        wit_bridge_imports: Vec::new(),
        runtime_usage: rt.usage,
        host_stack_records: Vec::new(),
        has_exports: true,
        has_main: false,
    };

    Ok(EmittedWitCabi {
        cgu,
        exports: wit_exports,
        pack: WitComponentPack {
            metadata_bytes,
            output_path,
            output_id,
            wasi_command: world.wasi_command,
        },
    })
}

fn emit_frame_helpers(mw: &mut ModuleWriter, wit_exports: &mut Vec<String>) {
    mw.push_global("@__flick_cabi_pending = internal global i32 0, align 4");
    mw.push_global("@__flick_cabi_active = internal global i32 0, align 4");

    let realloc_attr = mw.register_wasm_export_attr("cm32p2_realloc");
    mw.push_function(&format!(
        "define dso_local ptr @__flick_cm32p2_realloc(ptr %p, i32 %old, i32 %align, i32 %new) #{realloc_attr} {{\n\
         entry:\n\
         \x20 %pend = load i32, ptr @__flick_cabi_pending, align 4\n\
         \x20 %is0 = icmp eq i32 %pend, 0\n\
         \x20 br i1 %is0, label %set_mark, label %alloc\n\
         set_mark:\n\
         \x20 %m = call i32 @flick_arena_mark()\n\
         \x20 store i32 %m, ptr @__flick_cabi_pending, align 4\n\
         \x20 br label %alloc\n\
         alloc:\n\
         \x20 %r = call ptr @cabi_realloc(ptr %p, i32 %old, i32 %align, i32 %new)\n\
         \x20 ret ptr %r\n\
         }}"
    ));
    wit_exports.push("__flick_cm32p2_realloc".into());

    mw.push_function(
        "define internal void @__flick_cabi_enter() {\n\
         entry:\n\
         \x20 %pend = load i32, ptr @__flick_cabi_pending, align 4\n\
         \x20 %has = icmp ne i32 %pend, 0\n\
         \x20 br i1 %has, label %use_pend, label %fresh\n\
         use_pend:\n\
         \x20 br label %join\n\
         fresh:\n\
         \x20 %m = call i32 @flick_arena_mark()\n\
         \x20 br label %join\n\
         join:\n\
         \x20 %oldest = phi i32 [ %pend, %use_pend ], [ %m, %fresh ]\n\
         \x20 %frame = call ptr @cabi_realloc(ptr null, i32 0, i32 4, i32 8)\n\
         \x20 store i32 %oldest, ptr %frame, align 4\n\
         \x20 %prev = load i32, ptr @__flick_cabi_active, align 4\n\
         \x20 %prev_slot = getelementptr inbounds i8, ptr %frame, i32 4\n\
         \x20 store i32 %prev, ptr %prev_slot, align 4\n\
         \x20 %frame_i = ptrtoint ptr %frame to i32\n\
         \x20 store i32 %frame_i, ptr @__flick_cabi_active, align 4\n\
         \x20 store i32 0, ptr @__flick_cabi_pending, align 4\n\
         \x20 ret void\n\
         }",
    );

    mw.push_function(
        "define internal void @__flick_cabi_close() {\n\
         entry:\n\
         \x20 %act = load i32, ptr @__flick_cabi_active, align 4\n\
         \x20 %is0 = icmp eq i32 %act, 0\n\
         \x20 br i1 %is0, label %trap, label %pop\n\
         trap:\n\
         \x20 call void @llvm.trap()\n\
         \x20 unreachable\n\
         pop:\n\
         \x20 %frame = inttoptr i32 %act to ptr\n\
         \x20 %prev_slot = getelementptr inbounds i8, ptr %frame, i32 4\n\
         \x20 %prev = load i32, ptr %prev_slot, align 4\n\
         \x20 store i32 %prev, ptr @__flick_cabi_active, align 4\n\
         \x20 %oldest = load i32, ptr %frame, align 4\n\
         \x20 call void @flick_arena_reset(i32 %oldest)\n\
         \x20 store i32 0, ptr @__flick_cabi_pending, align 4\n\
         \x20 ret void\n\
         }",
    );
}

fn find_foreign_sig<'a>(
    program: &'a Program,
    wit_mod: &str,
    wit_name: &str,
) -> Result<(&'a TypeRef, Span), String> {
    for m in &program.modules {
        for item in &m.items {
            if let ItemKind::Foreign(f) = &item.kind
                && f.binding.module_export() == Some((wit_mod, wit_name))
                && let Some(ty) = &f.ty
            {
                return Ok((ty, item.span));
            }
        }
    }
    Err(format!(
        "missing Flick signature for imported {wit_mod}#{wit_name}"
    ))
}

fn find_world_import<'a>(
    world: &'a WitWorld,
    wit_mod: &str,
    wit_name: &str,
) -> Result<(Option<&'a WorldKey>, &'a WitFunction), String> {
    let iface = wit_mod
        .strip_prefix("wit:")
        .ok_or_else(|| format!("unsupported Wasm import {wit_mod}#{wit_name}"))?;
    world
        .functions(true)
        .into_iter()
        .find(|(k, f)| {
            let name = k.map_or_else(|| "$root".to_owned(), |wk| world.resolve.name_world_key(wk));
            name == iface && f.name == wit_name
        })
        .ok_or_else(|| format!("the selected WIT world has no import {iface}#{wit_name}"))
}

pub(super) struct HelperRegistry {
    by_shape: BTreeMap<usize, (String, String)>,
    keep_alive: Vec<Rc<WitShape>>,
    next_id: u32,
}

impl HelperRegistry {
    fn new() -> Self {
        Self {
            by_shape: BTreeMap::new(),
            keep_alive: Vec::new(),
            next_id: 0,
        }
    }

    pub(super) fn names(&self, shape: &WitShape) -> (&str, &str) {
        let key = ptr::from_ref(shape) as usize;
        let (l, r) = &self.by_shape[&key];
        (l.as_str(), r.as_str())
    }

    fn ensure_call(
        &mut self,
        call: &WitCallShape,
        catalog: &UnboxedCatalog,
        mw: &mut ModuleWriter,
        rt: &mut RuntimeEmitter,
    ) -> Result<(), CodegenError> {
        for shape in call.params.iter().chain(call.result.iter()) {
            self.ensure(shape, catalog, mw, rt)?;
        }
        Ok(())
    }

    fn ensure(
        &mut self,
        shape: &Rc<WitShape>,
        catalog: &UnboxedCatalog,
        mw: &mut ModuleWriter,
        rt: &mut RuntimeEmitter,
    ) -> Result<(), CodegenError> {
        let key = Rc::as_ptr(shape) as usize;
        if self.by_shape.contains_key(&key) {
            return Ok(());
        }
        match &shape.kind {
            WitKind::List { elem, .. } | WitKind::Identity(elem) => {
                self.ensure(elem, catalog, mw, rt)?;
            }
            WitKind::Product { members, .. } => {
                for m in members {
                    self.ensure(&m.shape, catalog, mw, rt)?;
                }
            }
            WitKind::Variant { cases, .. } => {
                for c in cases {
                    if let Some(m) = &c.payload {
                        self.ensure(&m.shape, catalog, mw, rt)?;
                    }
                }
            }
            _ => {}
        }
        let id = self.next_id;
        self.next_id += 1;
        let lift_name = format!("__flick_wit_lift_{id}");
        let lower_name = format!("__flick_wit_lower_{id}");
        self.by_shape
            .insert(key, (lift_name.clone(), lower_name.clone()));
        self.keep_alive.push(Rc::clone(shape));

        emit_lift_fn(&lift_name, shape, self, catalog, mw, rt);
        emit_lower_fn(&lower_name, shape, self, catalog, mw, rt);
        Ok(())
    }
}

pub(super) fn emit_byte_gep(fw: &mut FuncWriter, base: &str, offset: u32) -> String {
    if offset == 0 {
        return base.to_owned();
    }
    let p = fw.fresh_reg("wgep");
    fw.emit(&format!(
        "{p} = getelementptr inbounds i8, ptr {base}, i32 {offset}"
    ));
    p
}
