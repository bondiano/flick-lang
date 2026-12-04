//! Translate one value between Canonical ABI memory and the seed's native
//! register/linear-memory representation. Lift creates an owned Flick value;
//! lower borrows one and writes independent canonical storage into the call arena.
mod sequence;
#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests;
mod variant;

use std::result;

use flick_backend_support::layout::{FieldLayout, Primitive, TypeLayout, TypeRepr};
use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, ValType};
use wit_parser::Type;

use super::flat::Body;
use super::shape::{Kind, Member, Shape};

type Ids<'a> = &'a dyn Fn(&Shape) -> (u32, u32);
type Result<T> = result::Result<T, String>;

#[derive(Clone, Copy)]
pub(super) struct Heap {
    pub alloc: u32,
    pub link: u32,
    pub copy_edges: u32,
    pub release: u32,
}

pub(super) fn lift(shape: &Shape, ids: Ids<'_>, heap: Heap) -> Result<Function> {
    let mut body = Body::new(1);
    body.check_at(0, shape.size, shape.align);
    match &shape.kind {
        Kind::Scalar(ty) => body.read_scalar(*ty)?,
        Kind::String | Kind::Bytes | Kind::List(_) => body.lift_sequence(shape, ids, heap)?,
        Kind::Product(fields) => {
            let output = body.alloc_layout(&shape.flick, heap)?;
            for field in fields {
                body.lift_member(field, 0, output, ids, heap)?;
            }
            body.emit(I::LocalGet(output));
        }
        Kind::Flags(fields) => body.lift_flags(shape, fields, heap)?,
        Kind::Variant { width, cases, .. } => {
            body.lift_variant(shape, *width, cases, ids, heap)?;
        }
        Kind::Unit => body.emit(I::I32Const(0)),
        Kind::Identity(child) => body.extend([I::LocalGet(0), I::Call(ids(child).0)]),
    }
    Ok(body.finish())
}

pub(super) fn lower(shape: &Shape, ids: Ids<'_>, realloc: u32) -> Result<Function> {
    let mut body = Body::new(2);
    body.check_at(1, shape.size, shape.align);
    match &shape.kind {
        Kind::Scalar(ty) => body.write_scalar(*ty)?,
        Kind::String | Kind::Bytes | Kind::List(_) => body.lower_sequence(shape, ids, realloc)?,
        Kind::Product(fields) => {
            body.check_layout(0, &shape.flick)?;
            for field in fields {
                body.lower_member(field, 0, 1, ids)?;
            }
        }
        Kind::Flags(fields) => body.lower_flags(shape, fields)?,
        Kind::Variant { width, cases, .. } => body.lower_variant(shape, *width, cases, ids)?,
        Kind::Unit => {}
        Kind::Identity(child) => {
            body.extend([I::LocalGet(0), I::LocalGet(1), I::Call(ids(child).1)]);
        }
    }
    Ok(body.finish())
}

fn word(value: u64) -> Result<u32> {
    u32::try_from(value).map_err(|_| format!("layout exceeds wasm32: {value} bytes"))
}

fn mem(offset: u64, align: u32) -> MemArg {
    MemArg {
        offset,
        align,
        memory_index: 0,
    }
}

impl Body {
    fn trap_if(&mut self) {
        self.extend([I::If(BlockType::Empty), I::Unreachable, I::End]);
    }

    fn alloc_layout(&mut self, layout: &TypeLayout, heap: Heap) -> Result<u32> {
        Ok(self.heap_alloc(word(layout.size)?, word(layout.align)?, heap))
    }

    fn heap_alloc(&mut self, size: u32, align: u32, heap: Heap) -> u32 {
        self.extend([
            I::I32Const(size.cast_signed()),
            I::I32Const(align.cast_signed()),
            I::Call(heap.alloc),
        ]);
        self.save(ValType::I32)
    }

    fn transfer_edge(&mut self, parent: u32, child: u32, edge: u32, heap: Heap) {
        self.extend([
            I::LocalGet(parent),
            I::LocalGet(child),
            I::Call(edge),
            I::LocalGet(child),
            I::Call(heap.release),
        ]);
    }

    // A by-value field owns the copied child's references; a pointer field
    // owns the child itself. Transfer either after storing its bytes.
    fn store_lifted(
        &mut self,
        parent: u32,
        shape: &Shape,
        indirect: bool,
        heap: Heap,
    ) -> Result<()> {
        if !shape.owns_storage() {
            return self.store_internal(&shape.flick, indirect);
        }
        let child = self.local(ValType::I32);
        self.emit(I::LocalTee(child));
        self.store_internal(&shape.flick, indirect)?;
        let edge = if indirect || matches!(shape.flick.repr, TypeRepr::Primitive(_)) {
            heap.link
        } else {
            heap.copy_edges
        };
        self.transfer_edge(parent, child, edge, heap);
        Ok(())
    }

    fn align_at(&mut self, base: u32, align: u32) {
        if align > 1 {
            self.extend([
                I::LocalGet(base),
                I::I32Const((align - 1).cast_signed()),
                I::I32And,
            ]);
            self.trap_if();
        }
    }

    // Consume an i64 end address. Wasm's native loads allow unaligned
    // addresses, and arithmetic on i32 would wrap before the bounds test.
    fn check_end(&mut self) {
        self.extend([
            I::MemorySize(0),
            I::I64ExtendI32U,
            I::I64Const(16),
            I::I64Shl,
            I::I64GtU,
        ]);
        self.trap_if();
    }

    fn check_at(&mut self, base: u32, size: u32, align: u32) {
        self.align_at(base, align);
        self.extend([
            I::LocalGet(base),
            I::I64ExtendI32U,
            I::I64Const(i64::from(size)),
            I::I64Add,
        ]);
        self.check_end();
    }

    fn check_layout(&mut self, base: u32, layout: &TypeLayout) -> Result<()> {
        self.check_at(base, word(layout.size)?, word(layout.align)?);
        Ok(())
    }

    fn read_scalar(&mut self, ty: Type) -> Result<()> {
        self.extend([I::LocalGet(0), scalar_load(ty)?]);
        self.normalize(ty);
        Ok(())
    }

    fn write_scalar(&mut self, ty: Type) -> Result<()> {
        self.extend([I::LocalGet(1), I::LocalGet(0)]);
        self.normalize(ty);
        self.emit(scalar_store(ty)?);
        Ok(())
    }

    fn normalize(&mut self, ty: Type) {
        match ty {
            // Canonical bool lifts every nonzero byte to true.
            Type::Bool => self.extend([I::I32Eqz, I::I32Eqz]),
            Type::Char => {
                let code = self.save(ValType::I32);
                self.extend([
                    I::LocalGet(code),
                    I::I32Const(0x0010_ffff),
                    I::I32GtU,
                    I::LocalGet(code),
                    I::I32Const(0xd800),
                    I::I32Sub,
                    I::I32Const(0x800),
                    I::I32LtU,
                    I::I32Or,
                ]);
                self.trap_if();
                self.emit(I::LocalGet(code));
            }
            _ => {}
        }
    }

    fn lift_member(
        &mut self,
        member: &Member,
        source: u32,
        output: u32,
        ids: Ids<'_>,
        heap: Heap,
    ) -> Result<()> {
        self.addr(output, word(member.flick.offset)?);
        self.addr(source, member.canonical);
        self.emit(I::Call(ids(&member.shape).0));
        self.store_lifted(output, &member.shape, member.flick.is_pointer(), heap)
    }

    fn lower_member(
        &mut self,
        member: &Member,
        source: u32,
        output: u32,
        ids: Ids<'_>,
    ) -> Result<()> {
        self.addr(source, word(member.flick.offset)?);
        self.load_internal(&member.shape.flick, member.flick.is_pointer())?;
        self.addr(output, member.canonical);
        self.emit(I::Call(ids(&member.shape).1));
        Ok(())
    }

    // Stack: destination address and a natural value. A natural aggregate is
    // represented by its address; by-value aggregate fields contain its bytes.
    fn store_internal(&mut self, layout: &TypeLayout, indirect: bool) -> Result<()> {
        if indirect {
            self.emit(I::I32Store(mem(0, 2)));
        } else if layout.size == 0 {
            self.extend([I::Drop, I::Drop]);
        } else if let TypeRepr::Primitive(kind) = layout.repr {
            self.emit(match kind {
                Primitive::Float => I::F64Store(mem(0, 3)),
                Primitive::Float32 => I::F32Store(mem(0, 2)),
                _ => match layout.size {
                    1 => I::I32Store8(mem(0, 0)),
                    2 => I::I32Store16(mem(0, 1)),
                    4 => I::I32Store(mem(0, 2)),
                    8 => I::I64Store(mem(0, 3)),
                    width => return Err(format!("invalid primitive field width {width}")),
                },
            });
        } else {
            self.extend([
                I::I32Const(word(layout.size)?.cast_signed()),
                I::MemoryCopy {
                    src_mem: 0,
                    dst_mem: 0,
                },
            ]);
        }
        Ok(())
    }

    // Stack: address of a Flick field. Inline aggregate values already have
    // the representation the direct function expects on its operand stack.
    fn load_internal(&mut self, layout: &TypeLayout, indirect: bool) -> Result<()> {
        if indirect {
            self.emit(I::I32Load(mem(0, 2)));
        } else if let TypeRepr::Primitive(kind) = layout.repr {
            if layout.size == 0 {
                self.extend([I::Drop, I::I32Const(0)]);
                return Ok(());
            }
            self.emit(match kind {
                Primitive::Float => I::F64Load(mem(0, 3)),
                Primitive::Float32 => I::F32Load(mem(0, 2)),
                Primitive::Int8 => I::I32Load8S(mem(0, 0)),
                Primitive::Int16 => I::I32Load16S(mem(0, 1)),
                _ => match layout.size {
                    1 => I::I32Load8U(mem(0, 0)),
                    2 => I::I32Load16U(mem(0, 1)),
                    4 => I::I32Load(mem(0, 2)),
                    8 => I::I64Load(mem(0, 3)),
                    width => return Err(format!("invalid primitive field width {width}")),
                },
            });
        }
        Ok(())
    }

    fn lift_flags(&mut self, shape: &Shape, fields: &[FieldLayout], heap: Heap) -> Result<()> {
        let output = self.alloc_layout(&shape.flick, heap)?;
        for (index, field) in fields.iter().enumerate() {
            self.emit(I::LocalGet(output));
            self.extend([
                I::LocalGet(0),
                I::I32Load8U(mem((index / 8) as u64, 0)),
                I::I32Const(1 << (index % 8)),
                I::I32And,
                I::I32Eqz,
                I::I32Eqz,
                I::I32Store8(mem(field.offset, 0)),
            ]);
        }
        self.emit(I::LocalGet(output));
        Ok(())
    }

    fn lower_flags(&mut self, shape: &Shape, fields: &[FieldLayout]) -> Result<()> {
        self.check_layout(0, &shape.flick)?;
        // Clear all unused bits, including padding to the next u32 word.
        self.extend([
            I::LocalGet(1),
            I::I32Const(0),
            I::I32Const(shape.size.cast_signed()),
            I::MemoryFill(0),
        ]);
        for (byte, chunk) in fields.chunks(8).enumerate() {
            self.extend([I::LocalGet(1), I::I32Const(0)]);
            for (bit, field) in chunk.iter().enumerate() {
                self.extend([
                    I::LocalGet(0),
                    I::I32Load8U(mem(field.offset, 0)),
                    I::I32Eqz,
                    I::I32Eqz,
                    I::I32Const(i32::try_from(bit).expect("bit in byte")),
                    I::I32Shl,
                    I::I32Or,
                ]);
            }
            self.emit(I::I32Store8(mem(byte as u64, 0)));
        }
        Ok(())
    }
}

fn scalar_load(ty: Type) -> Result<I<'static>> {
    Ok(match ty {
        Type::Bool | Type::U8 => I::I32Load8U(mem(0, 0)),
        Type::S8 => I::I32Load8S(mem(0, 0)),
        Type::U16 => I::I32Load16U(mem(0, 1)),
        Type::S16 => I::I32Load16S(mem(0, 1)),
        Type::Char | Type::U32 | Type::S32 => I::I32Load(mem(0, 2)),
        Type::U64 | Type::S64 => I::I64Load(mem(0, 3)),
        Type::F32 => I::F32Load(mem(0, 2)),
        Type::F64 => I::F64Load(mem(0, 3)),
        _ => return Err(format!("unsupported WIT scalar {ty:?}")),
    })
}

fn scalar_store(ty: Type) -> Result<I<'static>> {
    Ok(match ty {
        Type::Bool | Type::U8 | Type::S8 => I::I32Store8(mem(0, 0)),
        Type::U16 | Type::S16 => I::I32Store16(mem(0, 1)),
        Type::Char | Type::U32 | Type::S32 => I::I32Store(mem(0, 2)),
        Type::U64 | Type::S64 => I::I64Store(mem(0, 3)),
        Type::F32 => I::F32Store(mem(0, 2)),
        Type::F64 => I::F64Store(mem(0, 3)),
        _ => return Err(format!("unsupported WIT scalar {ty:?}")),
    })
}
