//! Closed record shapes as dedicated Go structs carried by value.

use std::fmt::Write;

use flick_backend_support::Known;
use flick_ir::{Expr, IrType, Lang};
use flick_pretty::{Document, DocumentArena, docvec};
use serde::{Deserialize, Serialize};

use super::adt::{AdtShape, align_up, native_size_align};
use super::arith::Native;
use super::go_type::{GoType, MAX_LAYOUT_DEPTH, TypeDecls, unfold_head};
use super::layout::call;
use super::once::canonical_key_cmp;
use super::tuple::{TupleShape, could_be_go_type_under_subst, is_ordering_type};

/// The Go storage slot of one field in a closed record shape.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) enum RecordSlot {
    Value,
    Scalar(Native),
    Ordering,
    Record(RecordShape),
    Adt(AdtShape),
    Tuple(TupleShape),
    List(Box<GoType>),
}

impl RecordSlot {
    pub(super) fn go_type(&self) -> String {
        match self {
            RecordSlot::Value => "flickrt.Value".to_owned(),
            RecordSlot::Scalar(n) => n.go().to_owned(),
            RecordSlot::Ordering => "int8".to_owned(),
            RecordSlot::Record(r) => r.go_type(),
            RecordSlot::Adt(a) => a.go_type(),
            RecordSlot::Tuple(t) => t.go_type(),
            RecordSlot::List(elem) => format!("[]{}", elem.go_type()),
        }
    }

    pub(super) fn to_go_type(&self) -> Option<GoType> {
        match self {
            RecordSlot::Value => None,
            RecordSlot::Scalar(n) => Some(GoType::Scalar(*n)),
            RecordSlot::Ordering => Some(GoType::Ordering),
            RecordSlot::Record(r) => Some(GoType::Record(r.clone())),
            RecordSlot::Adt(a) => Some(GoType::Adt(a.clone())),
            RecordSlot::Tuple(t) => Some(GoType::Tuple(t.clone())),
            RecordSlot::List(elem) => Some(GoType::List(elem.clone())),
        }
    }

    pub(super) fn contains_value(&self) -> bool {
        match self {
            RecordSlot::Value => true,
            RecordSlot::Scalar(_) | RecordSlot::Ordering => false,
            RecordSlot::Record(r) => r.contains_value(),
            RecordSlot::Adt(a) => a.contains_value(),
            RecordSlot::Tuple(t) => t.contains_value(),
            RecordSlot::List(elem) => elem.contains_value(),
        }
    }

    pub(super) fn has_pointers(&self) -> bool {
        match self {
            RecordSlot::Value
            | RecordSlot::Scalar(Native::String | Native::BigInt)
            | RecordSlot::List(_) => true,
            RecordSlot::Scalar(_) | RecordSlot::Ordering => false,
            RecordSlot::Record(r) => r.has_pointers(),
            RecordSlot::Adt(a) => a.has_pointers(),
            RecordSlot::Tuple(t) => t.has_pointers(),
        }
    }

    pub(super) fn size_align(&self) -> (usize, usize) {
        match self {
            RecordSlot::Value => (16, 8),
            RecordSlot::Scalar(n) => native_size_align(*n),
            RecordSlot::Ordering => (1, 1),
            RecordSlot::Record(r) => r.size_align(),
            RecordSlot::Adt(a) => a.size_align(),
            RecordSlot::Tuple(t) => t.size_align(),
            RecordSlot::List(_) => (24, 8),
        }
    }

    pub(super) fn layout_rank(&self) -> u8 {
        match self {
            RecordSlot::Value => 0,
            RecordSlot::Scalar(n) => layout_rank(Some(*n)),
            RecordSlot::Ordering => 5,
            RecordSlot::Record(_)
            | RecordSlot::Adt(_)
            | RecordSlot::Tuple(_)
            | RecordSlot::List(_) => {
                if self.has_pointers() {
                    1
                } else {
                    match self.size_align().1 {
                        8 => 2,
                        4 => 3,
                        2 => 4,
                        _ => 5,
                    }
                }
            }
        }
    }

    pub(super) fn is_go_comparable(&self) -> bool {
        match self {
            RecordSlot::Value
            | RecordSlot::Scalar(Native::Float | Native::Float32 | Native::BigInt)
            | RecordSlot::List(_) => false,
            RecordSlot::Scalar(_) | RecordSlot::Ordering => true,
            RecordSlot::Record(r) => r.is_go_comparable(),
            RecordSlot::Adt(a) => a.is_go_comparable(),
            RecordSlot::Tuple(t) => t.is_go_comparable(),
        }
    }
}

/// Structural layout of a closed record shape in canonical label order.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) struct RecordShape {
    pub(super) fields: Vec<(String, RecordSlot)>,
}

enum FieldSlot {
    Slot(RecordSlot),
    Erased,
}

impl RecordShape {
    pub(super) fn of(lang: &Known, decls: &TypeDecls, ty: Option<&IrType>) -> Option<RecordShape> {
        Self::of_depth(lang, decls, ty, 0)
    }

    pub(super) fn of_depth(
        lang: &Known,
        decls: &TypeDecls,
        ty: Option<&IrType>,
        depth: usize,
    ) -> Option<RecordShape> {
        let raw_ty = ty?;
        decls.cached_record(raw_ty, depth, || {
            Self::of_depth_uncached(lang, decls, raw_ty, depth)
        })
    }

    fn of_depth_uncached(
        lang: &Known,
        decls: &TypeDecls,
        ty: &IrType,
        depth: usize,
    ) -> Option<RecordShape> {
        if depth > MAX_LAYOUT_DEPTH {
            return None;
        }
        let unfolded = unfold_head(decls, ty).ok()?;
        let IrType::Record { fields, tail: None } = &*unfolded else {
            return None;
        };
        let mut out = Vec::with_capacity(fields.len());
        for (label, field_ty) in fields {
            let slot = match Self::field_slot(lang, decls, field_ty, depth + 1) {
                FieldSlot::Slot(s) => s,
                FieldSlot::Erased => return None,
            };
            out.push((label.clone(), slot));
        }
        out.sort_by(|a, b| canonical_key_cmp(&a.0, &b.0));
        if out.windows(2).any(|w| w[0].0 == w[1].0) {
            return None;
        }
        Some(RecordShape { fields: out })
    }

    /// Record shape for a constructor declared over a closed record (`own::records`),
    /// stored inside an erased `T_Module__Ctor` struct. Unlike [`Self::of`], which
    /// requires substitution invariance across polymorphic and monomorphic call sites,
    /// `T_Module__Ctor` is one declaration-site Go struct shared across all
    /// instantiations, so substitution-dependent fields fall back to
    /// [`RecordSlot::Value`] while concrete invariant fields stay unboxed.
    pub(super) fn of_own_ctor(
        lang: &Known,
        decls: &TypeDecls,
        ty: Option<&IrType>,
    ) -> Option<RecordShape> {
        let unfolded = unfold_head(decls, ty?).ok()?;
        let IrType::Record { fields, tail: None } = &*unfolded else {
            return None;
        };
        let mut out = Vec::with_capacity(fields.len());
        for (label, field_ty) in fields {
            let slot = match Self::field_slot(lang, decls, field_ty, 1) {
                FieldSlot::Slot(s) => s,
                FieldSlot::Erased => RecordSlot::Value,
            };
            out.push((label.clone(), slot));
        }
        out.sort_by(|a, b| canonical_key_cmp(&a.0, &b.0));
        if out.windows(2).any(|w| w[0].0 == w[1].0) {
            return None;
        }
        Some(RecordShape { fields: out })
    }

    pub(super) fn from_labels(labels: &[String]) -> RecordShape {
        let mut out: Vec<(String, RecordSlot)> = labels
            .iter()
            .map(|l| (l.clone(), RecordSlot::Value))
            .collect();
        out.sort_by(|a, b| canonical_key_cmp(&a.0, &b.0));
        RecordShape { fields: out }
    }

    fn field_slot(lang: &Known, decls: &TypeDecls, field_ty: &IrType, depth: usize) -> FieldSlot {
        if depth > MAX_LAYOUT_DEPTH {
            return FieldSlot::Erased;
        }
        let Ok(unfolded) = unfold_head(decls, field_ty) else {
            return FieldSlot::Erased;
        };
        match &*unfolded {
            IrType::Var(_) | IrType::App { .. } | IrType::Exists { .. } | IrType::Forall { .. } => {
                FieldSlot::Erased
            }
            IrType::Tuple(items) => {
                if let Some(tup) = TupleShape::of_depth(lang, decls, Some(&unfolded), depth + 1) {
                    return FieldSlot::Slot(RecordSlot::Tuple(tup));
                }
                if TupleShape::could_be_tuple_under_subst(lang, decls, items, depth + 1) {
                    return FieldSlot::Erased;
                }
                FieldSlot::Slot(RecordSlot::Value)
            }
            IrType::Record { fields, tail } => {
                if tail.is_some() {
                    return FieldSlot::Erased;
                }
                if let Some(rec) = RecordShape::of_depth(lang, decls, Some(&unfolded), depth) {
                    return FieldSlot::Slot(RecordSlot::Record(rec));
                }
                if fields.iter().any(|(_, t)| {
                    matches!(
                        Self::field_slot(lang, decls, t, depth + 1),
                        FieldSlot::Erased
                    )
                }) {
                    return FieldSlot::Erased;
                }
                FieldSlot::Slot(RecordSlot::Value)
            }
            IrType::Fun { .. } => FieldSlot::Slot(RecordSlot::Value),
            IrType::Named { module, name, args } => {
                if args.is_empty() && is_ordering_type(lang, module, name) {
                    return FieldSlot::Slot(RecordSlot::Ordering);
                }
                if let Some(native) = Native::of(lang, Some(&unfolded)) {
                    return FieldSlot::Slot(RecordSlot::Scalar(native));
                }
                if lang.is(Lang::List, module, name) {
                    if args.len() != 1 {
                        return FieldSlot::Erased;
                    }
                    if let Some(elem) = GoType::of_depth(lang, decls, Some(&args[0]), depth + 1) {
                        return FieldSlot::Slot(RecordSlot::List(Box::new(elem)));
                    }
                    if could_be_go_type_under_subst(lang, decls, &args[0], depth + 1) {
                        return FieldSlot::Erased;
                    }
                    return FieldSlot::Slot(RecordSlot::Value);
                }
                if lang.is(Lang::Errors, module, name)
                    || lang.is(Lang::ServiceImpl, module, name)
                    || lang.is(Lang::Field, module, name)
                {
                    return FieldSlot::Erased;
                }
                if let Some(adt) = AdtShape::of_depth(lang, decls, Some(&unfolded), depth) {
                    return FieldSlot::Slot(RecordSlot::Adt(adt));
                }
                if AdtShape::could_be_adt_under_subst(lang, decls, &unfolded) {
                    return FieldSlot::Erased;
                }
                FieldSlot::Slot(RecordSlot::Value)
            }
        }
    }

    pub(super) fn contains_value(&self) -> bool {
        self.fields.iter().any(|(_, s)| s.contains_value())
    }

    pub(super) fn has_pointers(&self) -> bool {
        self.fields.iter().any(|(_, s)| s.has_pointers())
    }

    pub(super) fn size_align(&self) -> (usize, usize) {
        let mut order: Vec<usize> = (0..self.fields.len()).collect();
        order.sort_by_key(|&i| (self.fields[i].1.layout_rank(), i));
        let mut offset = 0usize;
        let mut max_align = 1usize;
        for i in order {
            let (sz, al) = self.fields[i].1.size_align();
            max_align = max_align.max(al);
            offset = align_up(offset, al) + sz;
        }
        (align_up(offset, max_align), max_align)
    }

    pub(super) fn go_type(&self) -> String {
        if self.fields.is_empty() {
            return "R_empty".to_owned();
        }
        let mut prefix = String::new();
        for (label, _) in self.fields.iter().take(3) {
            let clean: String = label
                .chars()
                .filter(char::is_ascii_alphanumeric)
                .take(12)
                .collect();
            if !clean.is_empty() {
                if !prefix.is_empty() {
                    prefix.push('_');
                }
                prefix.push_str(&clean);
            }
        }
        if self.fields.len() > 3 {
            if !prefix.is_empty() {
                prefix.push('_');
            }
            let _ = write!(prefix, "n{}", self.fields.len());
        }
        let hash = self.shape_hash();
        if prefix.is_empty() {
            format!("R_{hash:016x}")
        } else {
            format!("R_{prefix}_{hash:016x}")
        }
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
        for (label, slot) in &self.fields {
            feed(&(label.len() as u64).to_le_bytes());
            feed(label.as_bytes());
            feed(&[0xff]);
            match slot {
                RecordSlot::Value => feed(&[0]),
                RecordSlot::Scalar(n) => feed(&[1, slot_tag(Some(*n))]),
                RecordSlot::Adt(a) => {
                    feed(&[2]);
                    feed(&a.shape_hash().to_le_bytes());
                }
                RecordSlot::Ordering => feed(&[3]),
                RecordSlot::Tuple(t) => {
                    feed(&[5]);
                    feed(&t.shape_hash().to_le_bytes());
                }
                RecordSlot::Record(r) => {
                    feed(&[6]);
                    feed(&r.shape_hash().to_le_bytes());
                }
                RecordSlot::List(elem) => {
                    feed(&[7]);
                    let s = elem.go_type();
                    feed(&(s.len() as u64).to_le_bytes());
                    feed(s.as_bytes());
                }
            }
        }
        h
    }

    pub(super) fn unbox_fn(&self) -> String {
        format!("As_{}", self.go_type())
    }

    pub(super) fn eq_fn(&self) -> String {
        format!("Eq_{}", self.go_type())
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

    pub(super) fn index_of(&self, label: &str) -> Option<usize> {
        self.fields.iter().position(|(l, _)| l == label)
    }

    pub(super) fn field_go_type(&self, i: usize) -> Option<GoType> {
        self.fields.get(i)?.1.to_go_type()
    }

    pub(super) fn matches_literal(&self, fields: &[(String, Expr)]) -> bool {
        if fields.len() != self.fields.len() {
            return false;
        }
        let mut seen = vec![false; self.fields.len()];
        for (label, _) in fields {
            let Some(i) = self.index_of(label) else {
                return false;
            };
            if seen[i] {
                return false;
            }
            seen[i] = true;
        }
        true
    }

    pub(super) fn matches_update(&self, fields: &[(String, Expr)]) -> bool {
        fields
            .iter()
            .all(|(label, _)| self.index_of(label).is_some())
    }

    pub(super) fn is_go_comparable(&self) -> bool {
        self.fields.iter().all(|(_, slot)| slot.is_go_comparable())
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

fn slot_tag(slot: Option<Native>) -> u8 {
    match slot {
        None => 0,
        Some(Native::Int) => 1,
        Some(Native::Float) => 2,
        Some(Native::Bool) => 3,
        Some(Native::String) => 4,
        Some(Native::Int8) => 5,
        Some(Native::Int16) => 6,
        Some(Native::Int64) => 7,
        Some(Native::UInt8) => 8,
        Some(Native::UInt16) => 9,
        Some(Native::UInt32) => 10,
        Some(Native::UInt64) => 11,
        Some(Native::Float32) => 12,
        Some(Native::BigInt) => 13,
    }
}

/// Struct field packing order: pointer-bearing fields first to minimize Go GC
/// `ptrdata`, then scalar fields by descending alignment (`8`, `4`, `2`, `1` bytes).
pub(super) fn layout_rank(slot: Option<Native>) -> u8 {
    match slot {
        None => 0,
        Some(Native::String | Native::BigInt) => 1,
        Some(Native::Float | Native::Int64 | Native::UInt64) => 2,
        Some(Native::Int | Native::UInt32 | Native::Float32) => 3,
        Some(Native::Int16 | Native::UInt16) => 4,
        Some(Native::Int8 | Native::UInt8 | Native::Bool) => 5,
    }
}

/// Go expression comparing two fields with `strictZero` (used in `EqualRecord`
/// and `EqualConstructed`).
pub(super) fn equal_with_expr(lhs: &str, rhs: &str, slot: &RecordSlot) -> String {
    super::slot_ops::record_slot_equal_with_expr(lhs, rhs, slot)
}
