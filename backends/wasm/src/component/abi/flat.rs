//! Spill and reload the Canonical ABI's flat operands through their WIT memory layout.

use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, ValType};
use wit_parser::Type;

use super::shape::{Kind, Shape};

pub(super) struct Body {
    arity: u32,
    locals: Vec<ValType>,
    ops: Vec<I<'static>>,
}

impl Body {
    pub fn new(arity: usize) -> Self {
        Self {
            arity: u32::try_from(arity).expect("Wasm arity"),
            locals: vec![],
            ops: vec![],
        }
    }

    pub fn get(&mut self, local: u32) {
        self.emit(I::LocalGet(local));
    }

    pub fn extend(&mut self, ops: impl IntoIterator<Item = I<'static>>) {
        self.ops.extend(ops);
    }

    pub fn emit(&mut self, op: I<'static>) {
        self.ops.push(op);
    }

    pub fn local(&mut self, ty: ValType) -> u32 {
        let next = self.arity + u32::try_from(self.locals.len()).expect("wasm local count");
        self.locals.push(ty);
        next
    }

    pub fn save(&mut self, ty: ValType) -> u32 {
        let slot = self.local(ty);
        self.emit(I::LocalSet(slot));
        slot
    }

    pub fn addr(&mut self, base: u32, offset: u32) {
        self.get(base);
        if offset != 0 {
            self.extend([I::I32Const(offset.cast_signed()), I::I32Add]);
        }
    }

    pub fn allocate(&mut self, realloc: u32, size: u32, align: u32) -> u32 {
        self.extend([
            I::I32Const(0),
            I::I32Const(0),
            I::I32Const(align.cast_signed()),
            I::I32Const(size.max(1).cast_signed()),
            I::Call(realloc),
        ]);
        self.save(ValType::I32)
    }

    pub fn finish(self) -> Function {
        let mut func = Function::new_with_locals_types(self.locals);
        for op in self.ops {
            func.instruction(&op);
        }
        func.instruction(&I::End);
        func
    }
}

pub(super) fn mem(offset: u32) -> MemArg {
    MemArg {
        offset: u64::from(offset),
        align: 0,
        memory_index: 0,
    }
}

#[derive(Copy, Clone)]
struct Lane {
    ty: ValType,
    width: u32,
    signed: bool,
}

impl Lane {
    fn int(width: u32) -> Self {
        Self {
            ty: ValType::I32,
            width,
            signed: false,
        }
    }
    fn scalar(t: Type) -> Self {
        match t {
            Type::Bool | Type::U8 => Self::int(1),
            Type::U16 => Self::int(2),
            Type::S8 => Self {
                signed: true,
                ..Self::int(1)
            },
            Type::S16 => Self {
                signed: true,
                ..Self::int(2)
            },
            Type::S64 | Type::U64 => Self {
                ty: ValType::I64,
                width: 8,
                signed: false,
            },
            Type::F32 => Self {
                ty: ValType::F32,
                width: 4,
                signed: false,
            },
            Type::F64 => Self {
                ty: ValType::F64,
                width: 8,
                signed: false,
            },
            _ => Self::int(4),
        }
    }

    fn store(self, at: u32) -> I<'static> {
        let m = mem(at);
        match (self.ty, self.width) {
            (ValType::I32, 1) => I::I32Store8(m),
            (ValType::I32, 2) => I::I32Store16(m),
            (ValType::I32, _) => I::I32Store(m),
            (ValType::I64, _) => I::I64Store(m),
            (ValType::F32, _) => I::F32Store(m),
            (ValType::F64, _) => I::F64Store(m),
            _ => unreachable!("canonical lane"),
        }
    }

    fn load(self, at: u32) -> I<'static> {
        let m = mem(at);
        match (self.ty, self.width, self.signed) {
            (ValType::I32, 1, true) => I::I32Load8S(m),
            (ValType::I32, 1, false) => I::I32Load8U(m),
            (ValType::I32, 2, true) => I::I32Load16S(m),
            (ValType::I32, 2, false) => I::I32Load16U(m),
            (ValType::I32, ..) => I::I32Load(m),
            (ValType::I64, ..) => I::I64Load(m),
            (ValType::F32, ..) => I::F32Load(m),
            (ValType::F64, ..) => I::F64Load(m),
            _ => unreachable!("canonical lane"),
        }
    }
}

enum Field {
    Lane(u32, Lane),
    Variant {
        at: u32,
        tag: Lane,
        arms: Vec<Flat>,
        joined: Vec<ValType>,
    },
}

#[derive(Default)]
pub(super) struct Flat {
    fields: Vec<Field>,
}

impl Flat {
    pub fn new(shape: &Shape) -> Self {
        let mut flat = Self::default();
        flat.add(shape, 0);
        flat
    }

    fn add(&mut self, shape: &Shape, at: u32) {
        match &shape.kind {
            Kind::Scalar(ty) => self.fields.push(Field::Lane(at, Lane::scalar(*ty))),
            Kind::String | Kind::Bytes | Kind::List(_) => {
                self.fields.push(Field::Lane(at, Lane::int(4)));
                self.fields.push(Field::Lane(at + 4, Lane::int(4)));
            }
            Kind::Product(members) => {
                for member in members {
                    self.add(&member.shape, at + member.canonical);
                }
            }
            Kind::Flags(bits) => {
                for word in 0..bits.len().div_ceil(32) {
                    self.fields.push(Field::Lane(
                        at + u32::try_from(word).expect("flag word") * 4,
                        Lane::int(shape.size.min(4)),
                    ));
                }
            }
            Kind::Variant { width, cases, .. } => {
                let mut joined = vec![];
                let mut arms = vec![];
                for case in cases {
                    let mut arm = Self::default();
                    if let Some(member) = &case.field {
                        arm.add(&member.shape, at + member.canonical);
                    }
                    for (i, ty) in arm.types().into_iter().enumerate() {
                        if let Some(prev) = joined.get_mut(i) {
                            *prev = join(*prev, ty);
                        } else {
                            joined.push(ty);
                        }
                    }
                    arms.push(arm);
                }
                self.fields.push(Field::Variant {
                    at,
                    tag: Lane::int(*width),
                    arms,
                    joined,
                });
            }
            Kind::Unit => {}
            Kind::Identity(inner) => self.add(inner, at),
        }
    }

    pub fn types(&self) -> Vec<ValType> {
        let mut result = vec![];
        for field in &self.fields {
            match field {
                Field::Lane(_, lane) => result.push(lane.ty),
                Field::Variant { joined, .. } => {
                    result.push(ValType::I32);
                    result.extend(joined);
                }
            }
        }
        result
    }

    /// The caller assigns a register of the *enclosing* variant's joined type to each slot.
    pub fn spill(&self, body: &mut Body, ptr: u32, regs: &[(u32, ValType)]) {
        self.transfer(body, ptr, regs, true);
    }
    pub fn reload(&self, body: &mut Body, ptr: u32, regs: &[(u32, ValType)]) {
        self.transfer(body, ptr, regs, false);
    }

    fn transfer(&self, body: &mut Body, ptr: u32, regs: &[(u32, ValType)], spill: bool) {
        let mut slots = regs.iter().copied();
        for field in &self.fields {
            let (at, lane) = match field {
                Field::Lane(at, lane) => (*at, *lane),
                Field::Variant { at, tag, .. } => (*at, *tag),
            };
            let (slot, ty) = slots.next().expect("assigned canonical lane");
            body.get(ptr);
            if spill {
                body.get(slot);
                cast(body, ty, lane.ty);
                body.emit(lane.store(at));
            } else {
                body.emit(lane.load(at));
                cast(body, lane.ty, ty);
                body.emit(I::LocalSet(slot));
            }
            if let Field::Variant { arms, joined, .. } = field {
                let args: Vec<_> = slots.by_ref().take(joined.len()).collect();
                for (i, arm) in arms.iter().enumerate() {
                    if arm.fields.is_empty() {
                        continue;
                    }
                    body.get(slot);
                    cast(body, ty, ValType::I32);
                    body.extend([
                        I::I32Const(i32::try_from(i).expect("case index")),
                        I::I32Eq,
                        I::If(BlockType::Empty),
                    ]);
                    arm.transfer(body, ptr, &args, spill);
                    body.emit(I::End);
                }
            }
        }
    }
}

fn join(a: ValType, b: ValType) -> ValType {
    if a == b {
        a
    } else if matches!(a, ValType::F32 | ValType::I32) && matches!(b, ValType::F32 | ValType::I32) {
        ValType::I32
    } else {
        ValType::I64
    }
}

fn cast(body: &mut Body, from: ValType, to: ValType) {
    if from == to {
        return;
    }
    if from == ValType::F32 {
        body.emit(I::I32ReinterpretF32);
    }
    if from == ValType::F64 {
        body.emit(I::I64ReinterpretF64);
    }
    let wide = |ty| matches!(ty, ValType::I64 | ValType::F64);
    if wide(from) && !wide(to) {
        body.emit(I::I32WrapI64);
    }
    if !wide(from) && wide(to) {
        body.emit(I::I64ExtendI32U);
    }
    if to == ValType::F32 {
        body.emit(I::F32ReinterpretI32);
    }
    if to == ValType::F64 {
        body.emit(I::F64ReinterpretI64);
    }
}
