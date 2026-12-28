//! Component Model Canonical ABI flat-lane spill and reload in LLVM IR (`#2542`).

use wit_parser::Type;
use wit_parser::abi::WasmType;

use super::ir_writer::FuncWriter;
use super::types::LlvmType;
use super::wit_shape::{WitKind, WitShape};

/// A single Canonical ABI flat core-Wasm lane (`i32`, `i64`, `f32`, or `f64`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FlatTy {
    I32,
    I64,
    F32,
    F64,
}

impl FlatTy {
    #[must_use]
    pub const fn to_llvm(self) -> LlvmType {
        match self {
            Self::I32 => LlvmType::I32,
            Self::I64 => LlvmType::I64,
            Self::F32 => LlvmType::F32,
            Self::F64 => LlvmType::F64,
        }
    }

    #[must_use]
    pub const fn from_wit(ty: WasmType) -> Self {
        match ty {
            WasmType::I32 | WasmType::Pointer | WasmType::Length => Self::I32,
            WasmType::I64 | WasmType::PointerOrI64 => Self::I64,
            WasmType::F32 => Self::F32,
            WasmType::F64 => Self::F64,
        }
    }

    #[must_use]
    pub const fn ir_name(self) -> &'static str {
        match self {
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::F32 => "float",
            Self::F64 => "double",
        }
    }
}

#[derive(Copy, Clone)]
struct Lane {
    ty: FlatTy,
    width: u32,
    signed: bool,
}

impl Lane {
    const fn int(width: u32) -> Self {
        Self {
            ty: FlatTy::I32,
            width,
            signed: false,
        }
    }

    const fn scalar(t: Type) -> Self {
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
                ty: FlatTy::I64,
                width: 8,
                signed: false,
            },
            Type::F32 => Self {
                ty: FlatTy::F32,
                width: 4,
                signed: false,
            },
            Type::F64 => Self {
                ty: FlatTy::F64,
                width: 8,
                signed: false,
            },
            _ => Self::int(4),
        }
    }
}

enum Field {
    Lane(u32, Lane),
    Variant {
        at: u32,
        tag: Lane,
        arms: Vec<FlatPlan>,
        joined: Vec<FlatTy>,
    },
}

/// Canonical flat-lane plan for spilling/reloading a [`WitShape`] through linear memory.
#[derive(Default)]
pub struct FlatPlan {
    fields: Vec<Field>,
}

impl FlatPlan {
    #[must_use]
    pub fn new(shape: &WitShape) -> Self {
        let mut flat = Self::default();
        flat.add(shape, 0);
        flat
    }

    fn add(&mut self, shape: &WitShape, at: u32) {
        match &shape.kind {
            WitKind::Scalar(ty) => self.fields.push(Field::Lane(at, Lane::scalar(*ty))),
            WitKind::String | WitKind::Bytes | WitKind::List { .. } => {
                self.fields.push(Field::Lane(at, Lane::int(4)));
                self.fields.push(Field::Lane(at + 4, Lane::int(4)));
            }
            WitKind::Product { members, .. } => {
                for member in members {
                    self.add(&member.shape, at + member.canonical_offset);
                }
            }
            WitKind::Flags {
                bit_to_flick_slot, ..
            } => {
                for word in 0..bit_to_flick_slot.len().div_ceil(32) {
                    self.fields.push(Field::Lane(
                        at + u32::try_from(word).unwrap_or(0) * 4,
                        Lane::int(shape.size.min(4)),
                    ));
                }
            }
            WitKind::Variant { width, cases } => {
                let mut joined = Vec::new();
                let mut arms = Vec::with_capacity(cases.len());
                for case in cases {
                    let mut arm = Self::default();
                    if let Some(member) = &case.payload {
                        arm.add(&member.shape, at + member.canonical_offset);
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
            WitKind::Unit => {}
            WitKind::Identity(inner) => self.add(inner, at),
        }
    }

    #[must_use]
    pub fn types(&self) -> Vec<FlatTy> {
        let mut out = Vec::new();
        for field in &self.fields {
            match field {
                Field::Lane(_, lane) => out.push(lane.ty),
                Field::Variant { joined, .. } => {
                    out.push(FlatTy::I32);
                    out.extend(joined);
                }
            }
        }
        out
    }

    /// Spills flat SSA registers `regs` (`(ssa_name, joined_ty)`) into canonical
    /// linear memory starting at `ptr_reg`.
    pub fn emit_spill(&self, fw: &mut FuncWriter, ptr_reg: &str, regs: &[(String, FlatTy)]) {
        let mut iter = regs.iter();
        for field in &self.fields {
            let (at, lane) = match field {
                Field::Lane(at, lane) => (*at, *lane),
                Field::Variant { at, tag, .. } => (*at, *tag),
            };
            let (val_reg, val_ty) = iter.next().expect("assigned flat lane");
            let cast_reg = emit_flat_cast(fw, val_reg, *val_ty, lane.ty);
            emit_lane_store(fw, ptr_reg, at, lane, &cast_reg);
            if let Field::Variant { arms, joined, .. } = field {
                let sub_regs: Vec<(String, FlatTy)> =
                    iter.by_ref().take(joined.len()).cloned().collect();
                let tag_i32 = emit_flat_cast(fw, val_reg, *val_ty, FlatTy::I32);
                for (i, arm) in arms.iter().enumerate() {
                    if arm.fields.is_empty() {
                        continue;
                    }
                    let cmp = fw.fresh_reg("fsp.cmp");
                    let lbl_arm = fw.fresh_label("fsp.arm");
                    let lbl_next = fw.fresh_label("fsp.next");
                    fw.emit(&format!("{cmp} = icmp eq i32 {tag_i32}, {i}"));
                    fw.emit_term(&format!("br i1 {cmp}, label %{lbl_arm}, label %{lbl_next}"));
                    fw.start_block(&lbl_arm);
                    arm.emit_spill(fw, ptr_reg, &sub_regs);
                    fw.emit_term(&format!("br label %{lbl_next}"));
                    fw.start_block(&lbl_next);
                }
            }
        }
    }

    /// Reloads flat SSA registers from canonical linear memory starting at `ptr_reg`,
    /// writing each lane into the corresponding `alloca` slot `(slot_ptr, joined_ty)`.
    pub fn emit_reload_into_slots(
        &self,
        fw: &mut FuncWriter,
        ptr_reg: &str,
        slots: &[(String, FlatTy)],
    ) {
        let mut iter = slots.iter();
        for field in &self.fields {
            let (at, lane) = match field {
                Field::Lane(at, lane) => (*at, *lane),
                Field::Variant { at, tag, .. } => (*at, *tag),
            };
            let (slot_ptr, slot_ty) = iter.next().expect("assigned flat reload slot");
            let loaded = emit_lane_load(fw, ptr_reg, at, lane);
            let cast_reg = emit_flat_cast(fw, &loaded, lane.ty, *slot_ty);
            fw.emit(&format!(
                "store {} {cast_reg}, ptr {slot_ptr}",
                slot_ty.ir_name()
            ));
            if let Field::Variant { arms, joined, .. } = field {
                let sub_slots: Vec<(String, FlatTy)> =
                    iter.by_ref().take(joined.len()).cloned().collect();
                for (i, arm) in arms.iter().enumerate() {
                    if arm.fields.is_empty() {
                        continue;
                    }
                    let cmp = fw.fresh_reg("frl.cmp");
                    let lbl_arm = fw.fresh_label("frl.arm");
                    let lbl_next = fw.fresh_label("frl.next");
                    fw.emit(&format!("{cmp} = icmp eq i32 {loaded}, {i}"));
                    fw.emit_term(&format!("br i1 {cmp}, label %{lbl_arm}, label %{lbl_next}"));
                    fw.start_block(&lbl_arm);
                    arm.emit_reload_into_slots(fw, ptr_reg, &sub_slots);
                    fw.emit_term(&format!("br label %{lbl_next}"));
                    fw.start_block(&lbl_next);
                }
            }
        }
    }

    /// Reloads all flat lanes from `ptr_reg`, returning `(ssa_reg, flat_ty)` pairs.
    pub fn emit_reload(&self, fw: &mut FuncWriter, ptr_reg: &str) -> Vec<(String, FlatTy)> {
        let tys = self.types();
        let mut slots = Vec::with_capacity(tys.len());
        for ty in &tys {
            let slot = fw.fresh_reg("fslot");
            fw.emit_alloca(&slot, ty.ir_name());
            fw.emit(&format!(
                "store {} {}, ptr {slot}",
                ty.ir_name(),
                ty.to_llvm().zero_lit()
            ));
            slots.push((slot, *ty));
        }
        self.emit_reload_into_slots(fw, ptr_reg, &slots);
        slots
            .into_iter()
            .map(|(slot, ty)| {
                let reg = fw.fresh_reg("flane");
                fw.emit(&format!("{reg} = load {}, ptr {slot}", ty.ir_name()));
                (reg, ty)
            })
            .collect()
    }
}

const fn join(a: FlatTy, b: FlatTy) -> FlatTy {
    match (a, b) {
        (FlatTy::I32, FlatTy::I32 | FlatTy::F32) | (FlatTy::F32, FlatTy::I32) => FlatTy::I32,
        (FlatTy::F32, FlatTy::F32) => FlatTy::F32,
        (FlatTy::F64, FlatTy::F64) => FlatTy::F64,
        _ => FlatTy::I64,
    }
}

fn emit_flat_cast(fw: &mut FuncWriter, val: &str, from: FlatTy, to: FlatTy) -> String {
    if from == to {
        return val.to_owned();
    }
    let mut cur = val.to_owned();
    let mut cur_ty = from;
    if cur_ty == FlatTy::F32 {
        let r = fw.fresh_reg("fc");
        fw.emit(&format!("{r} = bitcast float {cur} to i32"));
        cur = r;
        cur_ty = FlatTy::I32;
    } else if cur_ty == FlatTy::F64 {
        let r = fw.fresh_reg("fc");
        fw.emit(&format!("{r} = bitcast double {cur} to i64"));
        cur = r;
        cur_ty = FlatTy::I64;
    }
    let wide = |t| matches!(t, FlatTy::I64 | FlatTy::F64);
    if wide(cur_ty) && !wide(to) {
        let r = fw.fresh_reg("fc");
        fw.emit(&format!("{r} = trunc i64 {cur} to i32"));
        cur = r;
    } else if !wide(cur_ty) && wide(to) {
        let r = fw.fresh_reg("fc");
        fw.emit(&format!("{r} = zext i32 {cur} to i64"));
        cur = r;
    }
    if to == FlatTy::F32 {
        let r = fw.fresh_reg("fc");
        fw.emit(&format!("{r} = bitcast i32 {cur} to float"));
        cur = r;
    } else if to == FlatTy::F64 {
        let r = fw.fresh_reg("fc");
        fw.emit(&format!("{r} = bitcast i64 {cur} to double"));
        cur = r;
    }
    cur
}

fn emit_byte_gep(fw: &mut FuncWriter, base: &str, offset: u32) -> String {
    if offset == 0 {
        return base.to_owned();
    }
    let p = fw.fresh_reg("fgep");
    fw.emit(&format!(
        "{p} = getelementptr inbounds i8, ptr {base}, i32 {offset}"
    ));
    p
}

fn emit_lane_store(fw: &mut FuncWriter, base: &str, offset: u32, lane: Lane, val: &str) {
    let p = emit_byte_gep(fw, base, offset);
    match (lane.ty, lane.width) {
        (FlatTy::I32, 1) => {
            let t = fw.fresh_reg("fst8");
            fw.emit(&format!("{t} = trunc i32 {val} to i8"));
            fw.emit(&format!("store i8 {t}, ptr {p}"));
        }
        (FlatTy::I32, 2) => {
            let t = fw.fresh_reg("fst16");
            fw.emit(&format!("{t} = trunc i32 {val} to i16"));
            fw.emit(&format!("store i16 {t}, ptr {p}"));
        }
        (FlatTy::I32, _) => fw.emit(&format!("store i32 {val}, ptr {p}")),
        (FlatTy::I64, _) => fw.emit(&format!("store i64 {val}, ptr {p}")),
        (FlatTy::F32, _) => fw.emit(&format!("store float {val}, ptr {p}")),
        (FlatTy::F64, _) => fw.emit(&format!("store double {val}, ptr {p}")),
    }
}

fn emit_lane_load(fw: &mut FuncWriter, base: &str, offset: u32, lane: Lane) -> String {
    let p = emit_byte_gep(fw, base, offset);
    match (lane.ty, lane.width, lane.signed) {
        (FlatTy::I32, 1, true) => {
            let raw = fw.fresh_reg("fld8");
            let ext = fw.fresh_reg("fld8s");
            fw.emit(&format!("{raw} = load i8, ptr {p}"));
            fw.emit(&format!("{ext} = sext i8 {raw} to i32"));
            ext
        }
        (FlatTy::I32, 1, false) => {
            let raw = fw.fresh_reg("fld8");
            let ext = fw.fresh_reg("fld8u");
            fw.emit(&format!("{raw} = load i8, ptr {p}"));
            fw.emit(&format!("{ext} = zext i8 {raw} to i32"));
            ext
        }
        (FlatTy::I32, 2, true) => {
            let raw = fw.fresh_reg("fld16");
            let ext = fw.fresh_reg("fld16s");
            fw.emit(&format!("{raw} = load i16, ptr {p}"));
            fw.emit(&format!("{ext} = sext i16 {raw} to i32"));
            ext
        }
        (FlatTy::I32, 2, false) => {
            let raw = fw.fresh_reg("fld16");
            let ext = fw.fresh_reg("fld16u");
            fw.emit(&format!("{raw} = load i16, ptr {p}"));
            fw.emit(&format!("{ext} = zext i16 {raw} to i32"));
            ext
        }
        (FlatTy::I32, ..) => {
            let r = fw.fresh_reg("fld32");
            fw.emit(&format!("{r} = load i32, ptr {p}"));
            r
        }
        (FlatTy::I64, ..) => {
            let r = fw.fresh_reg("fld64");
            fw.emit(&format!("{r} = load i64, ptr {p}"));
            r
        }
        (FlatTy::F32, ..) => {
            let r = fw.fresh_reg("fldf32");
            fw.emit(&format!("{r} = load float, ptr {p}"));
            r
        }
        (FlatTy::F64, ..) => {
            let r = fw.fresh_reg("fldf64");
            fw.emit(&format!("{r} = load double, ptr {p}"));
            r
        }
    }
}
