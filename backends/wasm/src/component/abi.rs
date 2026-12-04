//! Bind a specialized Flick module to the selected WIT world.

mod call;
mod convert;
mod flat;
mod rewrite;
mod shape;

use std::collections::BTreeMap;
use std::rc::Rc;
use std::{ptr, result};

use flick_backend::{BuildRequest, Entry, HostExport, Span, Symbol};
use flick_backend_support::Known;
use flick_ir::{IrType, ItemKind, Lang, Program, TypeRef};
use wasm_encoder::{BlockType, Instruction as I, ValType};
use wit_component::{ComponentEncoder, StringEncoding, embed_component_metadata};
use wit_parser::{
    Function, ManglingAndAbi, WasmExport, WasmExportKind, WasmImport, WorldKey, abi::AbiVariant,
};

use super::{Result, failure, world::World};
use call::{Call, Runtime, arrow, native, types};
use flat::{Body, mem};
use rewrite::{Adapters, Core};
use shape::{Kind, Shape, ShapeBuilder};

const ABI: ManglingAndAbi = ManglingAndAbi::Standard32;
type Checked<T> = result::Result<T, String>;

fn find<'a>(program: &'a Program, symbol: &Symbol) -> Checked<&'a TypeRef> {
    program
        .modules
        .iter()
        .find(|m| m.name == symbol.module)
        .and_then(|module| {
            module.items.iter().find_map(|item| match &item.kind {
                ItemKind::Value {
                    name,
                    ty,
                    dicts,
                    type_params,
                    ..
                } if name == &symbol.name && dicts.is_empty() && type_params.is_empty() => {
                    ty.as_ref()
                }
                _ => None,
            })
        })
        .ok_or_else(|| {
            format!(
                "Wasm export {}.{} needs a monomorphic Flick value",
                symbol.module, symbol.name
            )
        })
}

fn at(message: String, span: Span) -> Vec<flick_backend::Diagnostic> {
    let mut errors = failure(message);
    errors[0].span = Some(span);
    errors
}

pub(super) fn check_entry(program: &Program, symbol: &Symbol) -> Result<()> {
    let (param, result) = arrow(find(program, symbol).map_err(failure)?).map_err(failure)?;
    let lang = Known::of(&program.lang);
    let unit = |ty: &TypeRef| matches!(&**ty,IrType::Named{module,name,args} if args.is_empty()&&lang.is(Lang::Unit,module,name));
    if unit(param) && unit(result) {
        Ok(())
    } else {
        Err(failure(format!(
            "WASI entry {}.{} must take Unit and return Unit",
            symbol.module, symbol.name
        )))
    }
}

pub(super) fn check_export(
    world: &World,
    program: &Program,
    func: &Function,
    export: &HostExport,
) -> Result<()> {
    let mut builder = ShapeBuilder::new(&world.resolve, world.id, program).map_err(failure)?;
    let ty = find(program, &export.symbol).map_err(|e| at(e, export.span))?;
    Call::pair(&mut builder, func, ty).map(drop).map_err(|e| {
        at(
            format!("invalid WIT export {}: {e}", export.name),
            export.span,
        )
    })
}

struct Helpers {
    by_shape: BTreeMap<*const Shape, (u32, u32)>,
    // Shapes are interned by the builder. Keep synthetic or unshared shapes alive too.
    shapes: Vec<Rc<Shape>>,
}

impl Helpers {
    fn new() -> Self {
        Self {
            by_shape: BTreeMap::new(),
            shapes: vec![],
        }
    }
    fn ids(&self, shape: &Shape) -> (u32, u32) {
        self.by_shape[&ptr::from_ref(shape)]
    }

    fn register(
        &mut self,
        adapters: &mut Adapters<'_>,
        shape: &Rc<Shape>,
        runtime: Runtime,
    ) -> Checked<()> {
        if self.by_shape.contains_key(&Rc::as_ptr(shape)) {
            return Ok(());
        }
        match &shape.kind {
            Kind::List(inner) | Kind::Identity(inner) => self.register(adapters, inner, runtime)?,
            Kind::Product(members) => {
                for member in members {
                    self.register(adapters, &member.shape, runtime)?;
                }
            }
            Kind::Variant { cases, .. } => {
                for member in cases.iter().filter_map(|c| c.field.as_ref()) {
                    self.register(adapters, &member.shape, runtime)?;
                }
            }
            _ => {}
        }
        let ty = native(shape);
        let lift = adapters.define(
            vec![ValType::I32],
            vec![ty],
            convert::lift(shape, &|s| self.ids(s), runtime.heap)?,
        );
        let lower = adapters.define(
            vec![ty, ValType::I32],
            vec![],
            convert::lower(shape, &|s| self.ids(s), runtime.realloc)?,
        );
        self.by_shape.insert(Rc::as_ptr(shape), (lift, lower));
        self.shapes.push(Rc::clone(shape));
        Ok(())
    }

    fn call(&mut self, adapters: &mut Adapters<'_>, call: &Call, runtime: Runtime) -> Checked<()> {
        for shape in call.params.iter().chain(call.result.iter()) {
            self.register(adapters, shape, runtime)?;
        }
        Ok(())
    }
}

fn frames(adapters: &mut Adapters<'_>) -> Checked<(Runtime, u32)> {
    let core = adapters.core;
    let (mark, reset, realloc) = (
        core.function("flick_arena_mark")?,
        core.function("flick_arena_reset")?,
        core.function("cabi_realloc")?,
    );
    let pending = core.globals;
    let active = pending + 1;
    let mut track = Body::new(4);
    track.extend([
        I::GlobalGet(pending),
        I::I32Eqz,
        I::If(BlockType::Empty),
        I::Call(mark),
        I::GlobalSet(pending),
        I::End,
    ]);
    for param in 0..4 {
        track.get(param);
    }
    track.emit(I::Call(realloc));
    let tracked = adapters.define(vec![ValType::I32; 4], vec![ValType::I32], track.finish());
    adapters.export("cm32p2_realloc".into(), tracked);

    let mut begin = Body::new(0);
    begin.extend([
        I::GlobalGet(pending),
        I::If(BlockType::Result(ValType::I32)),
        I::GlobalGet(pending),
        I::Else,
        I::Call(mark),
        I::End,
    ]);
    let oldest = begin.save(ValType::I32);
    let frame = begin.allocate(realloc, 8, 4);
    begin.extend([
        I::LocalGet(frame),
        I::LocalGet(oldest),
        I::I32Store(mem(0)),
        I::LocalGet(frame),
        I::GlobalGet(active),
        I::I32Store(mem(4)),
        I::LocalGet(frame),
        I::GlobalSet(active),
        I::I32Const(0),
        I::GlobalSet(pending),
    ]);
    let enter = adapters.define(vec![], vec![], begin.finish());

    let mut end = Body::new(0);
    end.extend([
        I::GlobalGet(active),
        I::I32Eqz,
        I::If(BlockType::Empty),
        I::Unreachable,
        I::End,
        I::GlobalGet(active),
    ]);
    let frame = end.save(ValType::I32);
    end.extend([
        I::LocalGet(frame),
        I::I32Load(mem(4)),
        I::GlobalSet(active),
        I::LocalGet(frame),
        I::I32Load(mem(0)),
        I::Call(reset),
        I::I32Const(0),
        I::GlobalSet(pending),
    ]);
    let close = adapters.define(vec![], vec![], end.finish());
    Ok((
        Runtime {
            realloc,
            mark,
            reset,
            heap: convert::Heap {
                alloc: core.function("flick_rc_alloc")?,
                link: core.function("flick_rc_link")?,
                copy_edges: core.function("flick_rc_copy_edges")?,
                release: core.function("flick_release")?,
            },
            begin: enter,
            pending,
        },
        close,
    ))
}

fn foreign<'a>(program: &'a Program, module: &str, name: &str) -> Checked<(&'a TypeRef, Span)> {
    for ir in &program.modules {
        for item in &ir.items {
            if let ItemKind::Foreign(f) = &item.kind
                && f.binding.module_export() == Some((module, name))
                && let Some(ty) = &f.ty
            {
                return Ok((
                    ty,
                    Span {
                        file: item.span.file.index(),
                        start: item.span.start,
                        end: item.span.end,
                    },
                ));
            }
        }
    }
    Err(format!(
        "missing Flick signature for imported {module}#{name}"
    ))
}

fn world_import<'a>(
    world: &'a World,
    module: &str,
    name: &str,
) -> Checked<(Option<&'a WorldKey>, &'a Function)> {
    let interface = module
        .strip_prefix("wit:")
        .ok_or_else(|| format!("unsupported Wasm import {module}#{name}"))?;
    world
        .functions(true)
        .into_iter()
        .find(|(key, func)| {
            let interface_name = key.map_or_else(
                || "$root".to_owned(),
                |key| world.resolve.name_world_key(key),
            );
            interface_name == interface && func.name == name
        })
        .ok_or_else(|| format!("the selected WIT world has no import {interface}#{name}"))
}

pub(super) fn check_permission(
    request: &BuildRequest,
    grant: &str,
    name: &str,
    span: Span,
) -> Result<()> {
    let key = format!("plugin.grant.{grant}");
    if !request.target.options.iter().any(|o| o.key == key) {
        return Err(at(
            format!(
                "plugin hook {name} requires a {grant} permission in the authoring package's [plugins.<package>] table"
            ),
            span,
        ));
    }
    Ok(())
}

fn check_foreign_grant(
    world: &World,
    request: &BuildRequest,
    module: &str,
    name: &str,
    span: Span,
) -> Result<()> {
    if world.is_plugin() && module == "wit:flick:plugin/compiler@0.6.0" {
        let grant = match name {
            "fetch" => "net",
            "read-file" => "fs-read",
            "env" => "env",
            _ => return Ok(()),
        };
        check_permission(request, grant, name, span)?;
    }
    Ok(())
}

pub(super) fn check_imports(
    world: &World,
    request: &BuildRequest,
    program: &Program,
    core: &[u8],
) -> Result<()> {
    let core = Core::read(core).map_err(failure)?;
    let mut builder = ShapeBuilder::new(&world.resolve, world.id, program).map_err(failure)?;
    for (module, name) in &core.imports {
        let (ty, span) = foreign(program, module, name).map_err(failure)?;
        check_foreign_grant(world, request, module, name, span)?;
        let (_, func) = world_import(world, module, name).map_err(|e| at(e, span))?;
        Call::pair(&mut builder, func, ty)
            .map_err(|e| at(format!("invalid WIT import {module}#{name}: {e}"), span))?;
    }
    Ok(())
}

pub(super) fn package(
    world: &World,
    program: &Program,
    request: &BuildRequest,
    bytes: &[u8],
    entry: Option<&Entry>,
) -> Result<Vec<u8>> {
    let core = Core::read(bytes).map_err(failure)?;
    let mut adapters = Adapters::new(
        &core,
        world.resolve.wasm_export_name(ABI, WasmExport::Memory),
    );
    let (runtime, close) = frames(&mut adapters).map_err(failure)?;
    let mut builder = ShapeBuilder::new(&world.resolve, world.id, program).map_err(failure)?;
    let mut helpers = Helpers::new();
    for (index, (module, name)) in core.imports.iter().enumerate() {
        let (ty, span) = foreign(program, module, name).map_err(failure)?;
        check_foreign_grant(world, request, module, name, span)?;
        let (interface, func) = world_import(world, module, name).map_err(|e| at(e, span))?;
        let call = Call::pair(&mut builder, func, ty).map_err(|e| at(e, span))?;
        let sig = world.resolve.wasm_signature(AbiVariant::GuestImport, func);
        helpers
            .call(&mut adapters, &call, runtime)
            .map_err(failure)?;
        let implementation = call
            .import(
                &sig,
                u32::try_from(index).expect("Wasm import index"),
                runtime,
                &|s| helpers.ids(s),
            )
            .map_err(failure)?;
        let bridge = adapters.define(
            call.natural_params(),
            vec![call.natural_result()],
            implementation,
        );
        let (module, field) = world
            .resolve
            .wasm_import_name(ABI, WasmImport::Func { interface, func });
        adapters.import(
            module,
            field,
            types(&sig.params),
            types(&sig.results),
            bridge,
        );
    }
    for (interface, func) in world.functions(false) {
        let name = world.name(interface, func);
        let sig = world.resolve.wasm_signature(AbiVariant::GuestExport, func);
        let normal = if let Some(entry) = entry {
            let target = core
                .function(&format!("{}.{}", entry.symbol.module, entry.symbol.name))
                .map_err(failure)?;
            let mut body = Body::new(0);
            body.extend([
                I::Call(runtime.begin),
                I::I32Const(0),
                I::Call(target),
                I::Drop,
                I::I32Const(0),
            ]);
            body.finish()
        } else {
            let export = request
                .exports
                .iter()
                .find(|e| e.name == name)
                .ok_or_else(|| failure(format!("missing WIT export {name}")))?;
            let ty = find(program, &export.symbol).map_err(|e| at(e, export.span))?;
            let call = Call::pair(&mut builder, func, ty).map_err(|e| at(e, export.span))?;
            helpers
                .call(&mut adapters, &call, runtime)
                .map_err(failure)?;
            let target = core
                .function(&format!("{}.{}", export.symbol.module, export.symbol.name))
                .map_err(failure)?;
            call.export(&sig, target, runtime, &|s| helpers.ids(s))
                .map_err(failure)?
        };
        let idx = adapters.define(types(&sig.params), types(&sig.results), normal);
        let export_name = |kind| {
            world.resolve.wasm_export_name(
                ABI,
                WasmExport::Func {
                    interface,
                    func,
                    kind,
                },
            )
        };
        adapters.export(export_name(WasmExportKind::Normal), idx);
        let mut post = Body::new(sig.results.len());
        post.emit(I::Call(close));
        let idx = adapters.define(types(&sig.results), vec![], post.finish());
        adapters.export(export_name(WasmExportKind::PostReturn), idx);
    }
    encode_component(world, adapters.encode(bytes).map_err(failure)?)
}

fn encode_component(world: &World, mut module: Vec<u8>) -> Result<Vec<u8>> {
    embed_component_metadata(
        &mut module,
        &world.resolve,
        world.id,
        StringEncoding::UTF16,
        false,
    )
    .map_err(|e| failure(format!("WIT metadata: {e:#}")))?;
    ComponentEncoder::default()
        .module(&module)
        .and_then(|encoder| encoder.validate(true).encode())
        .map_err(|e| failure(format!("WIT component encoding: {e:#}")))
}
