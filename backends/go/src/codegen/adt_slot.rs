//! Payload slot layout for closed ADTs (`AdtSlot`), including boxed
//! `flickrt.Value` slots for opaque/erased fields such as `HashMap` or closures.

use flick_backend_support::Known;
use flick_ir::{IrType, Lang};
use serde::{Deserialize, Serialize};

use super::adt::AdtShape;
use super::arith::Native;
use super::go_type::{GoType, MAX_LAYOUT_DEPTH, OptRepr, TypeDecls, unfold_head};
use super::record::RecordShape;
use super::tuple::{TupleShape, could_be_go_type_under_subst, is_ordering_type};

/// A payload slot inside a closed ADT struct (`A_...` or `*AR_...`), allowing
/// `flickrt.Value` alongside unboxed scalars, records, tuples, lists, and ADTs.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) enum AdtSlot {
    Value,
    Scalar(Native),
    Ordering,
    Opt(OptRepr),
    Record(RecordShape),
    Adt(Box<AdtShape>),
    Tuple(Box<TupleShape>),
    List(Box<GoType>),
    Unit,
}

impl AdtSlot {
    pub(super) fn of_depth(
        lang: &Known,
        decls: &TypeDecls,
        ty: &IrType,
        depth: usize,
    ) -> Option<AdtSlot> {
        if depth + 1 > MAX_LAYOUT_DEPTH {
            return None;
        }
        let unfolded = unfold_head(decls, ty).ok()?;
        match &*unfolded {
            IrType::Tuple(items) => {
                if let Some(t) = TupleShape::of_depth(lang, decls, Some(&unfolded), depth + 1) {
                    return Some(AdtSlot::Tuple(Box::new(t)));
                }
                if TupleShape::could_be_tuple_under_subst(lang, decls, items, depth + 1) {
                    return None;
                }
                Some(AdtSlot::Value)
            }
            IrType::Record { .. } => {
                RecordShape::of_depth(lang, decls, Some(&unfolded), depth + 1).map(AdtSlot::Record)
            }
            IrType::Fun { .. } => Some(AdtSlot::Value),
            IrType::Named { module, name, args } => {
                if args.is_empty() && lang.is(Lang::Unit, module, name) {
                    return Some(AdtSlot::Unit);
                }
                if args.is_empty() && is_ordering_type(lang, module, name) {
                    return Some(AdtSlot::Ordering);
                }
                if let Some(native) = Native::of(lang, Some(&unfolded)) {
                    return Some(AdtSlot::Scalar(native));
                }
                if lang.is(Lang::Option, module, name) {
                    return OptRepr::of_depth(lang, decls, Some(&unfolded), depth + 1)
                        .map(AdtSlot::Opt);
                }
                if lang.is(Lang::List, module, name) {
                    if args.len() != 1 {
                        return None;
                    }
                    if let Some(GoType::List(elem)) =
                        super::list_typed::list_of_depth(lang, decls, &unfolded, depth + 1)
                    {
                        return Some(AdtSlot::List(elem));
                    }
                    if could_be_go_type_under_subst(lang, decls, &args[0], depth + 1) {
                        return None;
                    }
                    return Some(AdtSlot::Value);
                }
                if lang.is(Lang::Errors, module, name)
                    || lang.is(Lang::ServiceImpl, module, name)
                    || lang.is(Lang::Field, module, name)
                {
                    return None;
                }
                if let Some(a) = AdtShape::of_depth(lang, decls, Some(&unfolded), depth + 1) {
                    return Some(AdtSlot::Adt(Box::new(a)));
                }
                if AdtShape::could_be_adt_under_subst(lang, decls, &unfolded) {
                    return None;
                }
                Some(AdtSlot::Value)
            }
            IrType::Var(_) | IrType::App { .. } | IrType::Forall { .. } | IrType::Exists { .. } => {
                None
            }
        }
    }

    pub(super) fn go_type(&self) -> String {
        match self {
            AdtSlot::Value => "flickrt.Value".to_owned(),
            AdtSlot::Scalar(n) => n.go().to_owned(),
            AdtSlot::Ordering => "int8".to_owned(),
            AdtSlot::Opt(r) => r.go_type(),
            AdtSlot::Record(r) => r.go_type(),
            AdtSlot::Adt(a) => a.go_type(),
            AdtSlot::Tuple(t) => t.go_type(),
            AdtSlot::List(elem) => format!("[]{}", elem.go_type()),
            AdtSlot::Unit => "flickrt.UnitType".to_owned(),
        }
    }

    pub(super) fn to_go_type(&self) -> Option<GoType> {
        match self {
            AdtSlot::Value | AdtSlot::Unit => None,
            AdtSlot::Scalar(n) => Some(GoType::Scalar(*n)),
            AdtSlot::Ordering => Some(GoType::Ordering),
            AdtSlot::Opt(r) => Some(GoType::Opt(r.clone())),
            AdtSlot::Record(r) => Some(GoType::Record(r.clone())),
            AdtSlot::Adt(a) => Some(GoType::Adt((**a).clone())),
            AdtSlot::Tuple(t) => Some(GoType::Tuple((**t).clone())),
            AdtSlot::List(elem) => Some(GoType::List(elem.clone())),
        }
    }

    pub(super) fn contains_value(&self) -> bool {
        match self {
            AdtSlot::Value => true,
            AdtSlot::Scalar(_) | AdtSlot::Ordering | AdtSlot::Unit => false,
            AdtSlot::Opt(r) => r.contains_value(),
            AdtSlot::Record(r) => r.contains_value(),
            AdtSlot::Adt(a) => a.contains_value(),
            AdtSlot::Tuple(t) => t.contains_value(),
            AdtSlot::List(elem) => elem.contains_value(),
        }
    }

    pub(super) fn has_pointers(&self) -> bool {
        match self {
            AdtSlot::Value
            | AdtSlot::Scalar(Native::String | Native::BigInt)
            | AdtSlot::List(_) => true,
            AdtSlot::Scalar(_) | AdtSlot::Ordering | AdtSlot::Unit => false,
            AdtSlot::Opt(r) => r.has_pointers(),
            AdtSlot::Record(r) => r.has_pointers(),
            AdtSlot::Adt(a) => a.has_pointers(),
            AdtSlot::Tuple(t) => t.has_pointers(),
        }
    }

    pub(super) fn size_align(&self) -> (usize, usize) {
        match self {
            AdtSlot::Value => (16, 8),
            AdtSlot::Scalar(n) => native_size_align(*n),
            AdtSlot::Ordering => (1, 1),
            AdtSlot::Opt(r) => r.size_align(),
            AdtSlot::Record(r) => r.size_align(),
            AdtSlot::Adt(a) => a.size_align(),
            AdtSlot::Tuple(t) => t.size_align(),
            AdtSlot::List(_) => (24, 8),
            AdtSlot::Unit => (0, 1),
        }
    }

    pub(super) fn layout_rank(&self) -> u8 {
        if matches!(self, AdtSlot::Value) {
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
            AdtSlot::Value
            | AdtSlot::Scalar(Native::Float | Native::Float32 | Native::BigInt)
            | AdtSlot::List(_) => false,
            AdtSlot::Scalar(_) | AdtSlot::Ordering | AdtSlot::Unit => true,
            AdtSlot::Opt(r) => r.is_go_comparable(),
            AdtSlot::Record(r) => r.is_go_comparable(),
            AdtSlot::Adt(a) => a.is_go_comparable(),
            AdtSlot::Tuple(t) => t.is_go_comparable(),
        }
    }

    pub(super) fn feed_hash(&self, feed: &mut impl FnMut(&[u8])) {
        match self {
            AdtSlot::Value => feed(&[0]),
            AdtSlot::Unit => feed(&[1]),
            AdtSlot::Scalar(n) => feed(&[2, *n as u8]),
            AdtSlot::Opt(r) => {
                feed(&[3]);
                let s = r.go_type();
                feed(&(s.len() as u64).to_le_bytes());
                feed(s.as_bytes());
            }
            AdtSlot::Record(r) => {
                feed(&[4]);
                feed(&r.shape_hash().to_le_bytes());
            }
            AdtSlot::Adt(a) => {
                feed(&[5]);
                feed(&a.shape_hash().to_le_bytes());
            }
            AdtSlot::Ordering => feed(&[6]),
            AdtSlot::Tuple(t) => {
                feed(&[7]);
                feed(&t.shape_hash().to_le_bytes());
            }
            AdtSlot::List(elem) => {
                feed(&[8]);
                let s = elem.go_type();
                feed(&(s.len() as u64).to_le_bytes());
                feed(s.as_bytes());
            }
        }
    }
}

pub(super) fn native_size_align(n: Native) -> (usize, usize) {
    match n {
        Native::String => (16, 8),
        Native::Float | Native::Int64 | Native::UInt64 | Native::BigInt => (8, 8),
        Native::Int | Native::UInt32 | Native::Float32 => (4, 4),
        Native::Int16 | Native::UInt16 => (2, 2),
        Native::Int8 | Native::UInt8 | Native::Bool => (1, 1),
    }
}

pub(super) fn align_up(offset: usize, align: usize) -> usize {
    if align <= 1 {
        offset
    } else {
        (offset + align - 1) & !(align - 1)
    }
}

pub(super) fn struct_size_align(slots: &[AdtSlot], has_discriminant: bool) -> (usize, usize) {
    let mut offset = 0usize;
    let mut max_align = 1usize;
    for slot in slots {
        let (sz, al) = slot.size_align();
        max_align = max_align.max(al);
        offset = align_up(offset, al) + sz;
    }
    if has_discriminant {
        offset += 1;
    }
    (align_up(offset, max_align), max_align)
}
