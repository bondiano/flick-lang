//! Allocation-free concrete `Option` Go layouts (`flickrt.OptBool`,
//! `flickrt.OptRef`, `flickrt.Opt[T]`).

use flick_backend_support::Known;
use flick_ir::{IrType, Lang, Rep};
use flick_pretty::{Document, DocumentArena, docvec};
use serde::{Deserialize, Serialize};

use super::adt::{AdtShape, align_up};
use super::arith::Native;
use super::go_type::{GoType, MAX_LAYOUT_DEPTH, TypeDecls, unboxed_scalar, unfold_head};
use super::layout::{Code, call};
use super::record::RecordShape;
use super::tuple::{TupleShape, could_be_go_type_under_subst, is_ordering_type};

/// Which `Option` constructor a [`Constructor`] is, if any.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum OptCon {
    Some,
    None,
}

/// The payload slot of a presence-flag `flickrt.Opt[T]`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) enum OptPayload {
    Int,
    Float,
    String,
    BigInt,
    Ordering,
    /// Concrete payload whose Go type is `flickrt.Value` and may hold `nil`
    /// (for example `Unknown`, `JsValue`, opaque foreign types, or aliases).
    Value,
    /// Concrete pointer ADT carried as `*AR_...` (`Opt[*AR_...]` distinguishes
    /// `None` from `Some NilCtor` without boxing).
    Adt(Box<AdtShape>),
    /// Closed record carried by value as `R_...`.
    Record(Box<RecordShape>),
    /// Concrete tuple carried by value as `Tup_...`.
    Tuple(Box<TupleShape>),
    /// Concrete `List T` carried as a Go slice `[]T` (`Opt[[]T]` distinguishes
    /// `None` from `Some []` without heap allocation).
    List(Box<GoType>),
    /// Nested concrete `Option`, distinguishing every level including `Some None`.
    Nested(Box<OptRepr>),
}

impl OptPayload {
    pub(super) fn go_type(&self) -> String {
        match self {
            OptPayload::Int => "int32".to_owned(),
            OptPayload::Float => "float64".to_owned(),
            OptPayload::String => "string".to_owned(),
            OptPayload::BigInt => "*big.Int".to_owned(),
            OptPayload::Ordering => "int8".to_owned(),
            OptPayload::Value => "flickrt.Value".to_owned(),
            OptPayload::Adt(a) => a.go_type(),
            OptPayload::Record(r) => r.go_type(),
            OptPayload::Tuple(t) => t.go_type(),
            OptPayload::List(elem) => format!("[]{}", elem.go_type()),
            OptPayload::Nested(inner) => inner.go_type(),
        }
    }

    pub(super) fn size_align(&self) -> (usize, usize) {
        match self {
            OptPayload::Ordering => (1, 1),
            OptPayload::Int => (4, 4),
            OptPayload::Float | OptPayload::BigInt | OptPayload::Adt(_) => (8, 8),
            OptPayload::String | OptPayload::Value => (16, 8),
            OptPayload::List(_) => (24, 8),
            OptPayload::Record(r) => r.size_align(),
            OptPayload::Tuple(t) => t.size_align(),
            OptPayload::Nested(inner) => inner.size_align(),
        }
    }
}

/// The allocation-free Go layout of a concrete `Option T`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) enum OptRepr {
    /// 1-byte sentinel `flickrt.OptBool` (`0 = None`, `1 = Some(false)`, `2 = Some(true)`).
    BoolSentinel,
    /// `flickrt.OptRef` (`struct{ val flickrt.Value }`, `nil` sentinel for `None`).
    /// Used only when the concrete non-`Option` payload is guaranteed non-nil.
    RefSentinel,
    /// Presence-flag struct `flickrt.Opt[T]` (`{ Val T; Ok bool }`).
    Flag(OptPayload),
}

/// Built-in lang types whose Go `flickrt.Value` representation is guaranteed
/// non-nil for every valid value (never `nil` interface).
const NON_NIL_LANG: &[Lang] = &[
    Lang::Unit,
    Lang::Bytes,
    Lang::Seq,
    Lang::Ref,
    Lang::Schema,
    Lang::Url,
    Lang::PureCodec,
    Lang::Eff,
    Lang::Lazy,
    Lang::FuncRef,
    Lang::Layer,
    Lang::Codec,
    Lang::Result,
    Lang::Exit,
    Lang::Failure,
    Lang::Json,
    Lang::SchemaError,
    Lang::AppError,
];

impl OptRepr {
    /// Computes the typed `Option` Go layout for `ty` when `ty` is a concrete
    /// `Option T` eligible for allocation-free representation.
    pub(super) fn of(lang: &Known, decls: &TypeDecls, ty: Option<&IrType>) -> Option<OptRepr> {
        Self::of_depth(lang, decls, ty, 0)
    }

    pub(super) fn of_depth(
        lang: &Known,
        decls: &TypeDecls,
        ty: Option<&IrType>,
        depth: usize,
    ) -> Option<OptRepr> {
        let raw_ty = ty?;
        decls.cached_opt(raw_ty, depth, || {
            Self::of_depth_uncached(lang, decls, raw_ty, depth)
        })
    }

    fn of_depth_uncached(
        lang: &Known,
        decls: &TypeDecls,
        ty: &IrType,
        depth: usize,
    ) -> Option<OptRepr> {
        if depth > MAX_LAYOUT_DEPTH {
            return None;
        }
        let unfolded = unfold_head(decls, ty).ok()?;
        let IrType::Named { module, name, args } = &*unfolded else {
            return None;
        };
        if !lang.is(Lang::Option, module, name) || args.len() != 1 {
            return None;
        }
        Self::for_payload(lang, decls, &args[0], depth + 1)
    }

    fn for_payload(
        lang: &Known,
        decls: &TypeDecls,
        payload: &IrType,
        depth: usize,
    ) -> Option<OptRepr> {
        if depth > MAX_LAYOUT_DEPTH {
            return None;
        }
        let unfolded = unfold_head(decls, payload).ok()?;
        match &*unfolded {
            IrType::Var(_) | IrType::App { .. } | IrType::Exists { .. } => None,
            IrType::Forall { constraints, .. } => {
                (!constraints.is_empty()).then_some(OptRepr::RefSentinel)
            }
            IrType::Tuple(items) => {
                if let Some(tup) = TupleShape::of_depth(lang, decls, Some(&unfolded), depth + 1) {
                    return Some(OptRepr::Flag(OptPayload::Tuple(Box::new(tup))));
                }
                if TupleShape::could_be_tuple_under_subst(lang, decls, items, depth + 1) {
                    return None;
                }
                Some(OptRepr::RefSentinel)
            }
            IrType::Record { .. } => {
                let rec = RecordShape::of_depth(lang, decls, Some(&unfolded), depth + 1)?;
                Some(OptRepr::Flag(OptPayload::Record(Box::new(rec))))
            }
            IrType::Fun { .. } => Some(OptRepr::RefSentinel),
            IrType::Named { module, name, args } => {
                if let Some((field, _)) = unboxed_scalar(lang, decls, module, name, depth) {
                    return Self::for_payload(lang, decls, field, depth + 1);
                }
                if lang.is(Lang::Option, module, name) {
                    if args.len() != 1 {
                        return None;
                    }
                    let inner = Self::for_payload(lang, decls, &args[0], depth + 1)?;
                    return Some(OptRepr::Flag(OptPayload::Nested(Box::new(inner))));
                }
                if lang.is(Lang::List, module, name) {
                    if args.len() != 1 {
                        return None;
                    }
                    if let Some(elem) = GoType::of_depth(lang, decls, Some(&args[0]), depth + 1) {
                        return Some(OptRepr::Flag(OptPayload::List(Box::new(elem))));
                    }
                    if could_be_go_type_under_subst(lang, decls, &args[0], depth + 1) {
                        return None;
                    }
                    return Some(OptRepr::RefSentinel);
                }
                if lang.is(Lang::Errors, module, name)
                    || lang.is(Lang::ServiceImpl, module, name)
                    || lang.is(Lang::Field, module, name)
                {
                    return None;
                }
                if args.is_empty() {
                    if is_ordering_type(lang, module, name) {
                        return Some(OptRepr::Flag(OptPayload::Ordering));
                    }
                    if lang.is(Lang::Int, module, name) {
                        return Some(OptRepr::Flag(OptPayload::Int));
                    }
                    if lang.is(Lang::Float, module, name) {
                        return Some(OptRepr::Flag(OptPayload::Float));
                    }
                    if lang.is(Lang::String, module, name) {
                        return Some(OptRepr::Flag(OptPayload::String));
                    }
                    if lang.is(Lang::BigInt, module, name) {
                        return Some(OptRepr::Flag(OptPayload::BigInt));
                    }
                    if lang.is(Lang::Bool, module, name) {
                        return Some(OptRepr::BoolSentinel);
                    }
                    if lang.is(Lang::Unknown, module, name)
                        || lang.is(Lang::JsValue, module, name)
                        || lang.is(Lang::Never, module, name)
                    {
                        return Some(OptRepr::Flag(OptPayload::Value));
                    }
                }
                if NON_NIL_LANG.iter().any(|&l| lang.is(l, module, name)) {
                    return Some(OptRepr::RefSentinel);
                }
                if let Some(adt) = AdtShape::of_depth(lang, decls, Some(&unfolded), depth + 1)
                    && adt.is_pointer()
                    && (!adt.parameterized
                        || super::adt_gen::is_recursive_decl(decls, module, name))
                {
                    return Some(OptRepr::Flag(OptPayload::Adt(Box::new(adt))));
                }
                if AdtShape::could_be_ptr_adt_under_subst(lang, decls, &unfolded) {
                    return None;
                }
                if let Some(info) = decls.get(&(module.as_str(), name.as_str()))
                    && !info.decl.constructors.is_empty()
                    && info.decl.constructors.iter().all(|c| c.rep != Rep::Unboxed)
                {
                    return Some(OptRepr::RefSentinel);
                }
                Some(OptRepr::Flag(OptPayload::Value))
            }
        }
    }

    pub(super) fn visit_go_types(&self, f: &mut impl FnMut(&GoType)) {
        match self {
            OptRepr::Flag(OptPayload::Adt(a)) => f(&GoType::Adt((**a).clone())),
            OptRepr::Flag(OptPayload::Record(r)) => f(&GoType::Record((**r).clone())),
            OptRepr::Flag(OptPayload::Tuple(t)) => f(&GoType::Tuple((**t).clone())),
            OptRepr::Flag(OptPayload::List(elem)) => f(elem),
            OptRepr::Flag(OptPayload::Nested(inner)) => inner.visit_go_types(f),
            OptRepr::BoolSentinel | OptRepr::RefSentinel | OptRepr::Flag(_) => {}
        }
    }

    pub(super) fn go_type(&self) -> String {
        match self {
            OptRepr::BoolSentinel => "flickrt.OptBool".to_owned(),
            OptRepr::RefSentinel => "flickrt.OptRef".to_owned(),
            OptRepr::Flag(p) => format!("flickrt.Opt[{}]", p.go_type()),
        }
    }

    /// The Go type of the payload carried inside `Some`, or `None` for `flickrt.Value`.
    pub(super) fn payload_go_type(&self) -> Option<GoType> {
        match self {
            OptRepr::BoolSentinel => Some(GoType::Scalar(Native::Bool)),
            OptRepr::RefSentinel | OptRepr::Flag(OptPayload::Value) => None,
            OptRepr::Flag(OptPayload::Int) => Some(GoType::Scalar(Native::Int)),
            OptRepr::Flag(OptPayload::Float) => Some(GoType::Scalar(Native::Float)),
            OptRepr::Flag(OptPayload::String) => Some(GoType::Scalar(Native::String)),
            OptRepr::Flag(OptPayload::BigInt) => Some(GoType::Scalar(Native::BigInt)),
            OptRepr::Flag(OptPayload::Ordering) => Some(GoType::Ordering),
            OptRepr::Flag(OptPayload::Adt(a)) => Some(GoType::Adt((**a).clone())),
            OptRepr::Flag(OptPayload::Record(r)) => Some(GoType::Record((**r).clone())),
            OptRepr::Flag(OptPayload::Tuple(t)) => Some(GoType::Tuple((**t).clone())),
            OptRepr::Flag(OptPayload::List(elem)) => Some(GoType::List(elem.clone())),
            OptRepr::Flag(OptPayload::Nested(inner)) => Some(GoType::Opt((**inner).clone())),
        }
    }

    pub(super) fn is_go_comparable(&self) -> bool {
        match self {
            OptRepr::BoolSentinel
            | OptRepr::Flag(OptPayload::Int | OptPayload::String | OptPayload::Ordering) => true,
            OptRepr::RefSentinel
            | OptRepr::Flag(
                OptPayload::Float | OptPayload::BigInt | OptPayload::Value | OptPayload::List(_),
            ) => false,
            OptRepr::Flag(OptPayload::Adt(a)) => a.is_go_comparable(),
            OptRepr::Flag(OptPayload::Record(r)) => r.is_go_comparable(),
            OptRepr::Flag(OptPayload::Tuple(t)) => t.is_go_comparable(),
            OptRepr::Flag(OptPayload::Nested(inner)) => inner.is_go_comparable(),
        }
    }

    pub(super) fn contains_value(&self) -> bool {
        match self {
            OptRepr::RefSentinel | OptRepr::Flag(OptPayload::Value) => true,
            OptRepr::BoolSentinel
            | OptRepr::Flag(
                OptPayload::Int
                | OptPayload::Float
                | OptPayload::String
                | OptPayload::BigInt
                | OptPayload::Ordering,
            ) => false,
            OptRepr::Flag(OptPayload::Adt(a)) => a.contains_value(),
            OptRepr::Flag(OptPayload::Record(r)) => r.contains_value(),
            OptRepr::Flag(OptPayload::Tuple(t)) => t.contains_value(),
            OptRepr::Flag(OptPayload::List(elem)) => elem.contains_value(),
            OptRepr::Flag(OptPayload::Nested(inner)) => inner.contains_value(),
        }
    }

    pub(super) fn has_pointers(&self) -> bool {
        match self {
            OptRepr::RefSentinel
            | OptRepr::Flag(
                OptPayload::String
                | OptPayload::BigInt
                | OptPayload::Value
                | OptPayload::Adt(_)
                | OptPayload::List(_),
            ) => true,
            OptRepr::BoolSentinel
            | OptRepr::Flag(OptPayload::Int | OptPayload::Float | OptPayload::Ordering) => false,
            OptRepr::Flag(OptPayload::Record(r)) => r.has_pointers(),
            OptRepr::Flag(OptPayload::Tuple(t)) => t.has_pointers(),
            OptRepr::Flag(OptPayload::Nested(inner)) => inner.has_pointers(),
        }
    }

    pub(super) fn size_align(&self) -> (usize, usize) {
        match self {
            OptRepr::BoolSentinel => (1, 1),
            OptRepr::RefSentinel => (16, 8),
            OptRepr::Flag(p) => {
                let (sz, al) = p.size_align();
                (align_up(sz + 1, al), al)
            }
        }
    }

    pub(super) fn none_code<'a>(&self, a: &'a DocumentArena<'a>) -> Code<'a> {
        match self {
            OptRepr::BoolSentinel => Code::leaf(a, "flickrt.OptBoolNone"),
            OptRepr::RefSentinel => Code::leaf(a, "flickrt.NoneRef"),
            OptRepr::Flag(p) => {
                let ty = a.alloc_str(&p.go_type());
                docvec![a, "flickrt.Opt[", ty, "]{}"].into()
            }
        }
    }

    pub(super) fn some_code<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        payload: Document<'a>,
    ) -> Code<'a> {
        match self {
            OptRepr::BoolSentinel => call(a, "flickrt.SomeBool", [payload]).into(),
            OptRepr::RefSentinel => call(a, "flickrt.SomeRef", [payload]).into(),
            OptRepr::Flag(p) => {
                let ty = a.alloc_str(&p.go_type());
                docvec![a, "flickrt.Opt[", ty, "]{Val: ", payload, ", Ok: true}"].into()
            }
        }
    }

    pub(super) fn is_some_doc<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        subj: Document<'a>,
    ) -> Document<'a> {
        match self {
            OptRepr::BoolSentinel | OptRepr::RefSentinel => docvec![a, subj, ".IsSome()"],
            OptRepr::Flag(_) => docvec![a, subj, ".Ok"],
        }
    }

    pub(super) fn is_none_doc<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        subj: Document<'a>,
    ) -> Document<'a> {
        match self {
            OptRepr::BoolSentinel | OptRepr::RefSentinel => docvec![a, subj, ".IsNone()"],
            OptRepr::Flag(_) => docvec![a, "!", subj, ".Ok"],
        }
    }

    pub(super) fn unwrap_doc<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        subj: Document<'a>,
    ) -> Document<'a> {
        match self {
            OptRepr::BoolSentinel | OptRepr::RefSentinel => docvec![a, subj, ".Unwrap()"],
            OptRepr::Flag(_) => docvec![a, subj, ".Val"],
        }
    }
}
