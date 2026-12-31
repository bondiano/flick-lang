//! Concrete tuple value structs (`Tup_...`) and typed `Prelude.Ordering`
//! (`int8`: `-1` for `LT`, `0` for `EQ`, `1` for `GT`) on Go typed paths.

use std::fmt::Write;

use flick_backend_support::Known;
use flick_ir::{Constructor, IrType, Lang, Rep};
use flick_pretty::{Document, DocumentArena, docvec};
use serde::{Deserialize, Serialize};

use super::adt::{AdtShape, align_up, native_size_align};
use super::arith::Native;
use super::go_type::{GoType, MAX_LAYOUT_DEPTH, OptRepr, TypeDecls, unfold_head};
use super::layout::call;
use super::record::RecordShape;
pub(super) use super::tuple_subst::{could_be_go_type_under_subst, reaches_recursive_alias};

/// Maximum estimated 64-bit Go struct size (in bytes) for passing a tuple by value.
const MAX_TUPLE_BYTES: usize = 128;

/// Which `Ordering` constructor a [`Constructor`] is, if any.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum OrdCon {
    Lt,
    Eq,
    Gt,
}

impl OrdCon {
    pub(super) const fn go_lit(self) -> &'static str {
        match self {
            OrdCon::Lt => "int8(-1)",
            OrdCon::Eq => "int8(0)",
            OrdCon::Gt => "int8(1)",
        }
    }

    pub(super) const fn erased_singleton(self) -> &'static str {
        match self {
            OrdCon::Lt => "flickrt.LT",
            OrdCon::Eq => "flickrt.EQ",
            OrdCon::Gt => "flickrt.GT",
        }
    }
}

pub(super) fn prelude_mod<'a>(lang: &'a Known<'a>) -> &'a str {
    lang.get(Lang::Prelude).map_or("Prelude", |(m, _)| m)
}

pub(super) fn is_ordering_type(lang: &Known, module: &str, name: &str) -> bool {
    module == prelude_mod(lang) && name == "Ordering"
}

pub(super) fn ord_con_of(lang: &Known, c: &Constructor) -> Option<OrdCon> {
    if c.arity != 0 || c.dicts != 0 || c.rep != Rep::Tagged {
        return None;
    }
    if !is_ordering_type(lang, &c.module, &c.ty) {
        return None;
    }
    match c.name.as_str() {
        "LT" => Some(OrdCon::Lt),
        "EQ" => Some(OrdCon::Eq),
        "GT" => Some(OrdCon::Gt),
        _ => None,
    }
}

/// One element slot in a concrete `TupleShape` (including boxed `flickrt.Value`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) enum TupleSlot {
    Value,
    Scalar(Native),
    Ordering,
    Opt(OptRepr),
    Record(RecordShape),
    Adt(Box<AdtShape>),
    Tuple(Box<TupleShape>),
    List(Box<GoType>),
}

impl TupleSlot {
    pub(super) fn of_depth(
        lang: &Known,
        decls: &TypeDecls,
        ty: &IrType,
        depth: usize,
    ) -> Option<TupleSlot> {
        if depth + 1 > MAX_LAYOUT_DEPTH {
            return None;
        }
        let unfolded = unfold_head(decls, ty).ok()?;
        match &*unfolded {
            IrType::Tuple(items) => {
                if let Some(t) = TupleShape::of_depth(lang, decls, Some(&unfolded), depth + 1) {
                    return Some(TupleSlot::Tuple(Box::new(t)));
                }
                if TupleShape::could_be_tuple_under_subst(lang, decls, items, depth + 1) {
                    return None;
                }
                Some(TupleSlot::Value)
            }
            IrType::Record { .. } => RecordShape::of_depth(lang, decls, Some(&unfolded), depth + 1)
                .map(TupleSlot::Record),
            IrType::Fun { .. } => Some(TupleSlot::Value),
            IrType::Named { module, name, args } => {
                if args.is_empty() && is_ordering_type(lang, module, name) {
                    return Some(TupleSlot::Ordering);
                }
                if let Some(n) = Native::of(lang, Some(&unfolded)) {
                    return Some(TupleSlot::Scalar(n));
                }
                if lang.is(Lang::Option, module, name) {
                    return OptRepr::of_depth(lang, decls, Some(&unfolded), depth + 1)
                        .map(TupleSlot::Opt);
                }
                if lang.is(Lang::List, module, name) {
                    if args.len() != 1 {
                        return None;
                    }
                    if let Some(GoType::List(elem)) =
                        super::list_typed::list_of_depth(lang, decls, &unfolded, depth + 1)
                    {
                        return Some(TupleSlot::List(elem));
                    }
                    if could_be_go_type_under_subst(lang, decls, &args[0], depth + 1) {
                        return None;
                    }
                    return Some(TupleSlot::Value);
                }
                if lang.is(Lang::Errors, module, name)
                    || lang.is(Lang::ServiceImpl, module, name)
                    || lang.is(Lang::Field, module, name)
                {
                    return None;
                }
                if let Some(a) = AdtShape::of_depth(lang, decls, Some(&unfolded), depth + 1) {
                    return Some(TupleSlot::Adt(Box::new(a)));
                }
                if AdtShape::could_be_adt_under_subst(lang, decls, &unfolded) {
                    return None;
                }
                Some(TupleSlot::Value)
            }
            IrType::Var(_) | IrType::App { .. } | IrType::Forall { .. } | IrType::Exists { .. } => {
                None
            }
        }
    }

    pub(super) fn go_type(&self) -> String {
        match self {
            TupleSlot::Value => "flickrt.Value".to_owned(),
            TupleSlot::Scalar(n) => n.go().to_owned(),
            TupleSlot::Ordering => "int8".to_owned(),
            TupleSlot::Opt(r) => r.go_type(),
            TupleSlot::Record(r) => r.go_type(),
            TupleSlot::Adt(a) => a.go_type(),
            TupleSlot::Tuple(t) => t.go_type(),
            TupleSlot::List(elem) => format!("[]{}", elem.go_type()),
        }
    }

    pub(super) fn to_go_type(&self) -> Option<GoType> {
        match self {
            TupleSlot::Value => None,
            TupleSlot::Scalar(n) => Some(GoType::Scalar(*n)),
            TupleSlot::Ordering => Some(GoType::Ordering),
            TupleSlot::Opt(r) => Some(GoType::Opt(r.clone())),
            TupleSlot::Record(r) => Some(GoType::Record(r.clone())),
            TupleSlot::Adt(a) => Some(GoType::Adt((**a).clone())),
            TupleSlot::Tuple(t) => Some(GoType::Tuple((**t).clone())),
            TupleSlot::List(elem) => Some(GoType::List(elem.clone())),
        }
    }

    pub(super) fn contains_value(&self) -> bool {
        match self {
            TupleSlot::Value => true,
            TupleSlot::Scalar(_) | TupleSlot::Ordering => false,
            TupleSlot::Opt(r) => r.contains_value(),
            TupleSlot::Record(r) => r.contains_value(),
            TupleSlot::Adt(a) => a.contains_value(),
            TupleSlot::Tuple(t) => t.contains_value(),
            TupleSlot::List(elem) => elem.contains_value(),
        }
    }

    pub(super) fn has_pointers(&self) -> bool {
        match self {
            TupleSlot::Value
            | TupleSlot::Scalar(Native::String | Native::BigInt)
            | TupleSlot::List(_) => true,
            TupleSlot::Scalar(_) | TupleSlot::Ordering => false,
            TupleSlot::Opt(r) => r.has_pointers(),
            TupleSlot::Record(r) => r.has_pointers(),
            TupleSlot::Adt(a) => a.has_pointers(),
            TupleSlot::Tuple(t) => t.has_pointers(),
        }
    }

    pub(super) fn size_align(&self) -> (usize, usize) {
        match self {
            TupleSlot::Value => (16, 8),
            TupleSlot::Scalar(n) => native_size_align(*n),
            TupleSlot::Ordering => (1, 1),
            TupleSlot::Opt(r) => r.size_align(),
            TupleSlot::Record(r) => r.size_align(),
            TupleSlot::Adt(a) => a.size_align(),
            TupleSlot::Tuple(t) => t.size_align(),
            TupleSlot::List(_) => (24, 8),
        }
    }

    pub(super) fn layout_rank(&self) -> u8 {
        if matches!(self, TupleSlot::Value) {
            return 0;
        }
        if self.has_pointers() {
            return 1;
        }
        match self.size_align().1 {
            8 => 2,
            4 => 3,
            2 => 4,
            _ => 5,
        }
    }

    pub(super) fn is_go_comparable(&self) -> bool {
        match self {
            TupleSlot::Value
            | TupleSlot::Scalar(Native::Float | Native::Float32 | Native::BigInt)
            | TupleSlot::List(_) => false,
            TupleSlot::Scalar(_) | TupleSlot::Ordering => true,
            TupleSlot::Opt(r) => r.is_go_comparable(),
            TupleSlot::Record(r) => r.is_go_comparable(),
            TupleSlot::Adt(a) => a.is_go_comparable(),
            TupleSlot::Tuple(t) => t.is_go_comparable(),
        }
    }

    fn short_tag(&self) -> &'static str {
        match self {
            TupleSlot::Value => "val",
            TupleSlot::Scalar(Native::Int) => "i32",
            TupleSlot::Scalar(Native::Float) => "f64",
            TupleSlot::Scalar(Native::Bool) => "b",
            TupleSlot::Scalar(Native::String) => "str",
            TupleSlot::Scalar(Native::Int8) => "i8",
            TupleSlot::Scalar(Native::Int16) => "i16",
            TupleSlot::Scalar(Native::Int64) => "i64",
            TupleSlot::Scalar(Native::UInt8) => "u8",
            TupleSlot::Scalar(Native::UInt16) => "u16",
            TupleSlot::Scalar(Native::UInt32) => "u32",
            TupleSlot::Scalar(Native::UInt64) => "u64",
            TupleSlot::Scalar(Native::Float32) => "f32",
            TupleSlot::Scalar(Native::BigInt) => "big",
            TupleSlot::Ordering => "ord",
            TupleSlot::Opt(_) => "opt",
            TupleSlot::Record(_) => "rec",
            TupleSlot::Adt(_) => "adt",
            TupleSlot::Tuple(_) => "tup",
            TupleSlot::List(_) => "lst",
        }
    }

    fn feed_hash(&self, feed: &mut impl FnMut(&[u8])) {
        match self {
            TupleSlot::Value => feed(&[0]),
            TupleSlot::Scalar(n) => feed(&[1, *n as u8]),
            TupleSlot::Ordering => feed(&[2]),
            TupleSlot::Opt(r) => {
                feed(&[3]);
                let s = r.go_type();
                feed(&(s.len() as u64).to_le_bytes());
                feed(s.as_bytes());
            }
            TupleSlot::Record(r) => {
                feed(&[4]);
                feed(&r.shape_hash().to_le_bytes());
            }
            TupleSlot::Adt(a) => {
                feed(&[5]);
                feed(&a.shape_hash().to_le_bytes());
            }
            TupleSlot::Tuple(t) => {
                feed(&[6]);
                feed(&t.shape_hash().to_le_bytes());
            }
            TupleSlot::List(elem) => {
                feed(&[7]);
                let s = elem.go_type();
                feed(&(s.len() as u64).to_le_bytes());
                feed(s.as_bytes());
            }
        }
    }
}

/// Concrete Go struct layout of a non-empty tuple `(T0, T1, ...)`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) struct TupleShape {
    pub(super) fields: Vec<TupleSlot>,
}

impl TupleShape {
    pub(super) fn of(lang: &Known, decls: &TypeDecls, ty: Option<&IrType>) -> Option<TupleShape> {
        Self::of_depth(lang, decls, ty, 0)
    }

    pub(super) fn of_depth(
        lang: &Known,
        decls: &TypeDecls,
        ty: Option<&IrType>,
        depth: usize,
    ) -> Option<TupleShape> {
        let raw_ty = ty?;
        decls.cached_tuple(raw_ty, depth, || {
            Self::of_depth_uncached(lang, decls, raw_ty, depth)
        })
    }

    fn of_depth_uncached(
        lang: &Known,
        decls: &TypeDecls,
        ty: &IrType,
        depth: usize,
    ) -> Option<TupleShape> {
        if depth > MAX_LAYOUT_DEPTH {
            return None;
        }
        let unfolded = unfold_head(decls, ty).ok()?;
        let IrType::Tuple(items) = &*unfolded else {
            return None;
        };
        if items.is_empty() || reaches_recursive_alias(decls, &unfolded) {
            return None;
        }
        let mut fields = Vec::with_capacity(items.len());
        for item in items {
            fields.push(TupleSlot::of_depth(lang, decls, item, depth + 1)?);
        }
        let shape = TupleShape { fields };
        let (size, _) = shape.size_align();
        (size <= MAX_TUPLE_BYTES).then_some(shape)
    }

    /// Whether an `IrType::Tuple(items)` that is not currently a `TupleShape`
    /// could instantiate to a `TupleShape` under some type substitution.
    pub(super) fn could_be_tuple_under_subst(
        lang: &Known,
        decls: &TypeDecls,
        items: &[flick_ir::TypeRef],
        depth: usize,
    ) -> bool {
        if items.is_empty() || depth > MAX_LAYOUT_DEPTH {
            return false;
        }
        if items.iter().any(|t| reaches_recursive_alias(decls, t)) {
            return false;
        }
        items.iter().all(|t| {
            TupleSlot::of_depth(lang, decls, t, depth + 1).is_some()
                || could_be_go_type_under_subst(lang, decls, t, depth + 1)
        })
    }

    pub(super) fn contains_value(&self) -> bool {
        self.fields.iter().any(TupleSlot::contains_value)
    }

    pub(super) fn has_pointers(&self) -> bool {
        self.fields.iter().any(TupleSlot::has_pointers)
    }

    pub(super) fn is_go_comparable(&self) -> bool {
        self.fields.iter().all(TupleSlot::is_go_comparable)
    }

    pub(super) fn size_align(&self) -> (usize, usize) {
        let mut order: Vec<usize> = (0..self.fields.len()).collect();
        order.sort_by_key(|&i| (self.fields[i].layout_rank(), i));
        let mut offset = 0usize;
        let mut max_align = 1usize;
        for i in order {
            let (sz, al) = self.fields[i].size_align();
            max_align = max_align.max(al);
            offset = align_up(offset, al) + sz;
        }
        (align_up(offset, max_align), max_align)
    }

    pub(super) fn shape_hash(&self) -> u64 {
        const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
        const PRIME: u64 = 0x0100_0000_01b3;
        let mut h = OFFSET;
        let mut feed = |bytes: &[u8]| {
            for &b in bytes {
                h ^= u64::from(b);
                h = h.wrapping_mul(PRIME);
            }
        };
        feed(&(self.fields.len() as u64).to_le_bytes());
        for slot in &self.fields {
            slot.feed_hash(&mut feed);
        }
        h
    }

    pub(super) fn go_type(&self) -> String {
        let mut prefix = String::new();
        for slot in self.fields.iter().take(3) {
            if !prefix.is_empty() {
                prefix.push('_');
            }
            prefix.push_str(slot.short_tag());
        }
        if self.fields.len() > 3 {
            let _ = write!(prefix, "_n{}", self.fields.len());
        }
        format!("Tup_{prefix}_{:016x}", self.shape_hash())
    }

    pub(super) fn box_fn(&self) -> String {
        format!("Box_{}", self.go_type())
    }

    pub(super) fn unbox_fn(&self) -> String {
        format!("As_{}", self.go_type())
    }

    pub(super) fn eq_fn(&self) -> String {
        format!("Eq_{}", self.go_type())
    }

    pub(super) fn equal_with_fn(&self) -> String {
        format!("EqualWith_{}", self.go_type())
    }

    pub(super) fn cmp_fn(&self) -> String {
        format!("Cmp_{}", self.go_type())
    }

    pub(super) fn hash_fn(&self) -> String {
        format!("Hash_{}", self.go_type())
    }

    pub(super) fn show_fn(&self) -> String {
        format!("Show_{}", self.go_type())
    }

    pub(super) fn field_go_type(&self, idx: usize) -> Option<GoType> {
        self.fields.get(idx).and_then(TupleSlot::to_go_type)
    }

    pub(super) fn box_doc<'a>(&self, a: &'a DocumentArena<'a>, v: Document<'a>) -> Document<'a> {
        call(a, a.alloc_str(&self.box_fn()), [v])
    }

    pub(super) fn unbox_doc<'a>(&self, a: &'a DocumentArena<'a>, v: Document<'a>) -> Document<'a> {
        call(a, a.alloc_str(&self.unbox_fn()), [v])
    }

    pub(super) fn eq_doc<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        lhs: Document<'a>,
        rhs: Document<'a>,
    ) -> Document<'a> {
        if self.is_go_comparable() {
            docvec![a, "(", lhs, " == ", rhs, ")"]
        } else {
            call(a, a.alloc_str(&self.eq_fn()), [lhs, rhs])
        }
    }
}
