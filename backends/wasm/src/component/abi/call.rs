//! Generate both directions of the synchronous WIT calling convention.

use std::rc::Rc;

use flick_backend_support::layout::{Primitive, TypeRepr};
use flick_ir::{IrType, TypeRef};
use wasm_encoder::{Function, Instruction as I, ValType};
use wit_parser::{
    Function as WitFunction,
    abi::{WasmSignature, WasmType},
};

use super::{
    convert::Heap,
    flat::{Body, Flat},
    shape::{Shape, ShapeBuilder},
};

pub(super) fn native(shape: &Shape) -> ValType {
    match shape.flick.repr {
        TypeRepr::Primitive(Primitive::Int64 | Primitive::UInt64 | Primitive::Closure) => {
            ValType::I64
        }
        TypeRepr::Primitive(Primitive::Float) => ValType::F64,
        TypeRepr::Primitive(Primitive::Float32) => ValType::F32,
        _ => ValType::I32,
    }
}

pub(super) fn types(lanes: &[WasmType]) -> Vec<ValType> {
    lanes
        .iter()
        .map(|lane| match lane {
            WasmType::I64 | WasmType::PointerOrI64 => ValType::I64,
            WasmType::F32 => ValType::F32,
            WasmType::F64 => ValType::F64,
            _ => ValType::I32,
        })
        .collect()
}

pub(super) struct Call {
    pub params: Vec<Rc<Shape>>,
    pub result: Option<Rc<Shape>>,
}

pub(super) fn arrow(ty: &TypeRef) -> Result<(&TypeRef, &TypeRef), String> {
    let IrType::Fun { param, result, .. } = &**ty else {
        return Err(format!("expected a Flick function, found {ty}"));
    };
    Ok((param, result))
}

impl Call {
    pub fn pair(
        builder: &mut ShapeBuilder<'_>,
        func: &WitFunction,
        mut ty: &TypeRef,
    ) -> Result<Self, String> {
        let mut params = Vec::new();
        if func.params.is_empty() {
            let (param, result) = arrow(ty)?;
            builder.unit(param)?;
            ty = result;
        }
        for param in &func.params {
            let (arg, result) = arrow(ty)?;
            params.push(
                builder
                    .shape(param.ty, arg)
                    .map_err(|e| format!("parameter {}: {e}", param.name))?,
            );
            ty = result;
        }
        let result = if let Some(result) = func.result {
            Some(
                builder
                    .shape(result, ty)
                    .map_err(|e| format!("result: {e}"))?,
            )
        } else {
            builder.unit(ty)?;
            None
        };
        Ok(Self { params, result })
    }

    pub fn natural_params(&self) -> Vec<ValType> {
        if self.params.is_empty() {
            vec![ValType::I32]
        } else {
            self.params.iter().map(|s| native(s)).collect()
        }
    }

    pub fn natural_result(&self) -> ValType {
        self.result.as_deref().map_or(ValType::I32, native)
    }

    fn record(&self) -> Result<(Vec<u32>, u32, u32), String> {
        let mut offsets = vec![];
        let mut end = 0u32;
        let mut align = 1;
        for param in &self.params {
            align = align.max(param.align);
            let at = end
                .checked_next_multiple_of(param.align)
                .ok_or("parameters exceed wasm32")?;
            offsets.push(at);
            end = at
                .checked_add(param.size)
                .ok_or("parameters exceed wasm32")?;
        }
        Ok((
            offsets,
            end.checked_next_multiple_of(align)
                .ok_or("parameters exceed wasm32")?,
            align,
        ))
    }

    pub fn export(
        &self,
        sig: &WasmSignature,
        target: u32,
        runtime: Runtime,
        ids: &dyn Fn(&Shape) -> (u32, u32),
    ) -> Result<Function, String> {
        let canonical = types(&sig.params);
        let mut body = Body::new(canonical.len());
        body.emit(I::Call(runtime.begin));
        let (offsets, _, _) = self.record()?;
        let mut first = 0;
        let mut owned_args = Vec::new();
        if self.params.is_empty() {
            body.emit(I::I32Const(0));
        }
        for (i, param) in self.params.iter().enumerate() {
            if sig.indirect_params {
                body.addr(0, offsets[i]);
            } else {
                let plan = Flat::new(param);
                let lanes = plan.types();
                if canonical.get(first..first + lanes.len()) != Some(lanes.as_slice()) {
                    return Err("canonical export parameter lanes disagree with WIT".into());
                }
                let regs = lanes
                    .into_iter()
                    .enumerate()
                    .map(|(i, ty)| (u32::try_from(first + i).expect("flat lane"), ty))
                    .collect::<Vec<_>>();
                first += regs.len();
                let ptr = body.allocate(runtime.realloc, param.size, param.align);
                plan.spill(&mut body, ptr, &regs);
                body.get(ptr);
            }
            body.emit(I::Call(ids(param).0));
            if param.owns_storage() {
                let arg = body.local(ValType::I32);
                body.emit(I::LocalTee(arg));
                owned_args.push(arg);
            }
        }
        // The raw export borrows the arguments and returns a distinct ownership
        // token, even when its result aliases an input or one of its fields.
        body.emit(I::Call(target));
        for arg in owned_args {
            body.extend([I::LocalGet(arg), I::Call(runtime.heap.release)]);
        }
        if let Some(result) = &self.result {
            let natural = body.save(native(result));
            let ptr = body.allocate(runtime.realloc, result.size, result.align);
            body.extend([
                I::LocalGet(natural),
                I::LocalGet(ptr),
                I::Call(ids(result).1),
            ]);
            if result.owns_storage() {
                body.extend([I::LocalGet(natural), I::Call(runtime.heap.release)]);
            }
            if sig.retptr {
                body.get(ptr);
            } else {
                let regs = reload_flat(&mut body, result, ptr);
                for (idx, _) in regs {
                    body.get(idx);
                }
            }
        } else {
            body.emit(I::Drop);
        }
        Ok(body.finish())
    }

    pub fn import(
        &self,
        sig: &WasmSignature,
        host: u32,
        runtime: Runtime,
        ids: &dyn Fn(&Shape) -> (u32, u32),
    ) -> Result<Function, String> {
        let mut body = Body::new(self.natural_params().len());
        body.emit(I::Call(runtime.mark));
        let mark = body.save(ValType::I32);
        let (offsets, size, align) = self.record()?;
        let record = body.allocate(runtime.realloc, size, align);
        let mut operands = Vec::new();
        for (i, param) in self.params.iter().enumerate() {
            body.addr(record, offsets[i]);
            let ptr = body.save(ValType::I32);
            body.extend([
                I::LocalGet(u32::try_from(i).expect("Wit arity")),
                I::LocalGet(ptr),
                I::Call(ids(param).1),
            ]);
            if !sig.indirect_params {
                operands.extend(reload_flat(&mut body, param, ptr));
            }
        }
        let result_ptr = self
            .result
            .as_ref()
            .map(|result| body.allocate(runtime.realloc, result.size, result.align));
        if sig.indirect_params {
            body.get(record);
        } else {
            for (reg, _) in &operands {
                body.get(*reg);
            }
        }
        if sig.retptr {
            body.get(result_ptr.ok_or("indirect import result without a WIT result")?);
        }
        body.emit(I::Call(host));
        // A host can lower owned return data using the exported allocator while this frame is active.
        body.extend([I::I32Const(0), I::GlobalSet(runtime.pending)]);
        if let (Some(result), Some(ptr)) = (&self.result, result_ptr) {
            if !sig.retptr {
                let plan = Flat::new(result);
                let mut regs: Vec<_> = plan
                    .types()
                    .into_iter()
                    .rev()
                    .map(|ty| (body.save(ty), ty))
                    .collect();
                regs.reverse();
                plan.spill(&mut body, ptr, &regs);
            }
            body.extend([I::LocalGet(ptr), I::Call(ids(result).0)]);
        } else {
            body.emit(I::I32Const(0));
        }
        // A lifted import result owns its storage independently of these
        // temporary canonical arguments, result slots and host allocations.
        body.extend([I::LocalGet(mark), I::Call(runtime.reset)]);
        Ok(body.finish())
    }
}

fn reload_flat(body: &mut Body, shape: &Shape, ptr: u32) -> Vec<(u32, ValType)> {
    let plan = Flat::new(shape);
    let regs = plan
        .types()
        .into_iter()
        .map(|ty| (body.local(ty), ty))
        .collect::<Vec<_>>();
    plan.reload(body, ptr, &regs);
    regs
}

#[derive(Copy, Clone)]
pub(super) struct Runtime {
    pub realloc: u32,
    pub mark: u32,
    pub reset: u32,
    pub heap: Heap,
    pub begin: u32,
    pub pending: u32,
}
