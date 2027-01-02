//! Typed Go representations beyond erased `flickrt.Value`: native Go scalars,
//! typed `Ordering`, allocation-free concrete `Option` layouts, closed record
//! value structs, concrete tuple value structs, and closed ADT structs / pointers.

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use flick_backend_support::Known;
use flick_ir::{IrType, Lang, Module, Rep, TypeDecl, TypeInterner, TypeRef};
use flick_pretty::{Document, DocumentArena};
use serde::{Deserialize, Serialize};

use super::adt::AdtShape;
use super::adt_ptr::in_ptr_builder;
use super::arith::Native;
use super::around::{Around, native_types};
pub(super) use super::fun_repr::FunRepr;
use super::layout::{Code, call};
use super::list_typed::{list_box_doc, list_of_depth, list_unbox_doc};
pub(super) use super::opt_repr::{OptCon, OptPayload, OptRepr};
use super::record::RecordShape;
use super::tuple::{TupleShape, is_ordering_type};

/// Maximum structural nesting depth when inspecting recursive type aliases.
pub(super) const MAX_LAYOUT_DEPTH: usize = 32;

/// Maximum consecutive head `opaque type alias` unfoldings before rejecting a cycle.
const MAX_HEAD_UNFOLDS: usize = 32;

/// Head-normalizes `ty` by unfolding top-level `opaque type alias` declarations.
///
/// Returns `Ok(ty)` when `ty` is not an `opaque type alias`, `Ok(unfolded)` when
/// unfolding reaches a non-alias head, or `Err(())` when `ty` is a cyclic head
/// alias or a partially applied higher-kinded alias.
pub(super) fn unfold_head<'t>(
    decls: &'t TypeDecls<'t>,
    ty: &'t IrType,
) -> Result<Cow<'t, IrType>, ()> {
    let mut cur: Cow<'t, IrType> = Cow::Borrowed(ty);
    for _ in 0..MAX_HEAD_UNFOLDS {
        let IrType::Named { module, name, args } = &*cur else {
            return Ok(cur);
        };
        let Some(info) = decls.get(&(module.as_str(), name.as_str())) else {
            return Ok(cur);
        };
        let Some(alias) = &info.decl.alias else {
            return Ok(cur);
        };
        let param_count = info.decl.params.len();
        if args.len() < param_count {
            return Err(());
        }
        if args.is_empty() {
            cur = Cow::Borrowed(&**alias);
            continue;
        }
        let subst: Vec<(&str, &TypeRef)> = info
            .decl
            .params
            .iter()
            .map(String::as_str)
            .zip(args[..param_count].iter())
            .collect();
        let mut interner = TypeInterner::new();
        let base = alias.substitute(&subst, &mut interner);
        let extra = &args[param_count..];
        cur = if extra.is_empty() {
            Cow::Owned((*base).clone())
        } else {
            match &*base {
                IrType::Named {
                    module: m,
                    name: n,
                    args: head_args,
                } => {
                    let mut all = head_args.clone();
                    all.extend_from_slice(extra);
                    Cow::Owned(IrType::Named {
                        module: m.clone(),
                        name: n.clone(),
                        args: all,
                    })
                }
                IrType::App {
                    head,
                    args: head_args,
                } => {
                    let mut all = head_args.clone();
                    all.extend_from_slice(extra);
                    Cow::Owned(IrType::App {
                        head: head.clone(),
                        args: all,
                    })
                }
                _ => Cow::Owned(IrType::App {
                    head: base,
                    args: extra.to_vec(),
                }),
            }
        };
    }
    Err(())
}

/// The field of an `unboxed type` over a scalar, which its values are at run
/// time, and that scalar.
pub(super) fn unboxed_scalar<'t>(
    lang: &Known,
    decls: &'t TypeDecls<'_>,
    module: &str,
    name: &str,
    depth: usize,
) -> Option<(&'t IrType, Native)> {
    let info = decls.get(&(module, name))?;
    let [only] = info.decl.constructors.as_slice() else {
        return None;
    };
    let [field] = only.fields.as_slice() else {
        return None;
    };
    if only.rep != Rep::Unboxed || info.native_repr {
        return None;
    }
    let scalar = GoType::of_depth(lang, decls, Some(field), depth + 1)?.as_scalar()?;
    Some((field, scalar))
}

/// Metadata for a module's `TypeDecl` needed for layout and tag computation.
#[derive(Debug, Clone, Copy)]
pub(crate) struct TypeDeclInfo<'a> {
    pub decl: &'a TypeDecl,
    pub own: bool,
    pub package: Option<&'a str>,
    /// Whether the module omitted constructors for this declared ADT (e.g.
    /// `@native when go`), so runtime values use an opaque Go runtime type
    /// instead of compiled Flick ADT structs.
    pub native_repr: bool,
}

#[derive(Default)]
struct LayoutCaches {
    recursive: HashMap<(String, String), bool>,
    go_type: HashMap<(bool, IrType), Option<GoType>>,
    adt: HashMap<IrType, Option<AdtShape>>,
    record: HashMap<IrType, Option<RecordShape>>,
    tuple: HashMap<IrType, Option<TupleShape>>,
    opt: HashMap<IrType, Option<OptRepr>>,
}

/// Type declarations indexed by `(module, type_name)` with per-pass layout caches.
#[derive(Default)]
pub(crate) struct TypeDecls<'a> {
    map: HashMap<(&'a str, &'a str), TypeDeclInfo<'a>>,
    /// What knows the declarations that are not in the map.
    around: Option<Rc<dyn Around + 'a>>,
    caches: RefCell<LayoutCaches>,
}

impl<'a> TypeDecls<'a> {
    /// The declarations `around` a module, asked for when they are needed.
    pub(crate) fn among(around: Rc<dyn Around + 'a>) -> Self {
        Self {
            around: Some(around),
            ..Self::default()
        }
    }

    pub(crate) fn get(&self, key: &(&str, &str)) -> Option<TypeDeclInfo<'_>> {
        (self.map.get(key).copied()).or_else(|| self.around.as_ref()?.type_info(key.0, key.1))
    }
}

#[cfg(test)]
impl<'a> TypeDecls<'a> {
    pub(crate) fn insert(
        &mut self,
        key: (&'a str, &'a str),
        val: TypeDeclInfo<'a>,
    ) -> Option<TypeDeclInfo<'a>> {
        self.caches.get_mut().clear();
        self.map.insert(key, val)
    }
}

impl TypeDecls<'_> {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(super) fn cached_is_recursive(
        &self,
        module: &str,
        name: &str,
        compute: impl FnOnce() -> bool,
    ) -> bool {
        let key = (module.to_owned(), name.to_owned());
        if let Some(&hit) = self.caches.borrow().recursive.get(&key) {
            return hit;
        }
        let val = compute();
        self.caches.borrow_mut().recursive.insert(key, val);
        val
    }

    pub(super) fn cached_adt(
        &self,
        ty: &IrType,
        depth: usize,
        compute: impl FnOnce() -> Option<AdtShape>,
    ) -> Option<AdtShape> {
        if depth != 0 || in_ptr_builder() {
            return compute();
        }
        if let Some(hit) = self.caches.borrow().adt.get(ty) {
            return hit.clone();
        }
        let val = compute();
        self.caches.borrow_mut().adt.insert(ty.clone(), val.clone());
        val
    }

    pub(super) fn cached_record(
        &self,
        ty: &IrType,
        depth: usize,
        compute: impl FnOnce() -> Option<RecordShape>,
    ) -> Option<RecordShape> {
        if depth != 0 || in_ptr_builder() {
            return compute();
        }
        if let Some(hit) = self.caches.borrow().record.get(ty) {
            return hit.clone();
        }
        let val = compute();
        self.caches
            .borrow_mut()
            .record
            .insert(ty.clone(), val.clone());
        val
    }

    pub(super) fn cached_tuple(
        &self,
        ty: &IrType,
        depth: usize,
        compute: impl FnOnce() -> Option<TupleShape>,
    ) -> Option<TupleShape> {
        if depth != 0 || in_ptr_builder() {
            return compute();
        }
        if let Some(hit) = self.caches.borrow().tuple.get(ty) {
            return hit.clone();
        }
        let val = compute();
        self.caches
            .borrow_mut()
            .tuple
            .insert(ty.clone(), val.clone());
        val
    }

    pub(super) fn cached_opt(
        &self,
        ty: &IrType,
        depth: usize,
        compute: impl FnOnce() -> Option<OptRepr>,
    ) -> Option<OptRepr> {
        if depth != 0 || in_ptr_builder() {
            return compute();
        }
        if let Some(hit) = self.caches.borrow().opt.get(ty) {
            return hit.clone();
        }
        let val = compute();
        self.caches.borrow_mut().opt.insert(ty.clone(), val.clone());
        val
    }
}

impl LayoutCaches {
    #[cfg(test)]
    fn clear(&mut self) {
        self.recursive.clear();
        self.go_type.clear();
        self.adt.clear();
        self.record.clear();
        self.tuple.clear();
        self.opt.clear();
    }
}

pub(crate) fn type_decls<'a>(own: &[&'a Module], builtins: &[&'a Module]) -> TypeDecls<'a> {
    let mut map = HashMap::new();
    for (is_own, slice) in [(true, own), (false, builtins)] {
        for m in slice {
            let native = native_types(m);
            for decl in &m.types {
                let native_repr = native.contains(&*decl.name);
                map.entry((m.name.as_str(), decl.name.as_str()))
                    .or_insert(TypeDeclInfo {
                        decl,
                        own: is_own,
                        package: m.package.as_deref(),
                        native_repr,
                    });
            }
        }
    }
    TypeDecls {
        map,
        ..TypeDecls::default()
    }
}

/// A Go value representation more specific than erased `flickrt.Value`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) enum GoType {
    /// Native Go scalar (`int32`, `float64`, `bool`, `string`, fixed-width): already valid
    /// as a `flickrt.Value` without explicit conversion.
    Scalar(Native),
    /// `Prelude.Ordering` carried as Go `int8` (`-1 = LT`, `0 = EQ`, `1 = GT`):
    /// converted via `flickrt.BoxOrdering` / `flickrt.AsOrdering` at `Value` boundaries
    /// so erased `Ordering` remains the preallocated `*flickrt.Data` singletons.
    Ordering,
    /// Allocation-free concrete `Option`: must be converted to `*flickrt.Data`
    /// before entering a `flickrt.Value` slot.
    Opt(OptRepr),
    /// Closed record shape struct carried by value: implements `flickrt.RecordView`
    /// with value receivers, so already valid as a `flickrt.Value` without conversion.
    Record(RecordShape),
    /// Closed ADT (by-value struct `A_...` for nonrecursive ADTs, typed Go
    /// pointer `*AR_...` for recursive ADTs): converted via `Box_A*` / `Box_AR*`
    /// before entering a `flickrt.Value` slot.
    Adt(AdtShape),
    /// Concrete non-empty tuple `(T0, T1, ...)` carried by value as `Tup_...`:
    /// converted via `Box_Tup_*` / `As_Tup_*` to/from `[]flickrt.Value` at boundaries.
    Tuple(TupleShape),
    /// Concrete `List T` carried unboxed as a Go slice `[]T`: converted to/from
    /// `[]flickrt.Value` at erased boundaries.
    List(Box<Self>),
    /// Concrete typed Go function value (`func(*flickrt.Fiber, ...) R`) in
    /// specialized code: converted to/from `flickrt.Fn`/`Fn2`/`Fn3`/`DirectOp1`
    /// at erased `flickrt.Value` boundaries.
    Fun(FunRepr),
}

/// A compiled Go expression together with its actual Go type (`None` means
/// erased `flickrt.Value`).
#[derive(Debug, Clone)]
pub(super) struct Typed<'a> {
    pub(super) code: Code<'a>,
    pub(super) ty: Option<GoType>,
}

/// What Go representation a caller wants from expression emission.
#[derive(Debug, Clone, Copy)]
pub(super) enum Want<'w> {
    /// An erased `flickrt.Value` (`Opt` and `Adt` are emitted or converted as erased values).
    Value,
    /// Any natural typed Go representation.
    Any,
    /// Exactly this typed Go representation.
    Exact(&'w GoType),
}

impl<'w> Want<'w> {
    pub(super) fn of(ty: Option<&'w GoType>) -> Self {
        match ty {
            Some(gt) => Want::Exact(gt),
            None => Want::Value,
        }
    }
}

impl GoType {
    pub(super) fn as_scalar(&self) -> Option<Native> {
        match self {
            GoType::Scalar(n) => Some(*n),
            GoType::Ordering
            | GoType::Opt(_)
            | GoType::Record(_)
            | GoType::Adt(_)
            | GoType::Tuple(_)
            | GoType::List(_)
            | GoType::Fun(_) => None,
        }
    }

    pub(super) fn needs_boxing(&self) -> bool {
        matches!(
            self,
            GoType::Ordering
                | GoType::Opt(_)
                | GoType::Adt(_)
                | GoType::Tuple(_)
                | GoType::List(_)
                | GoType::Fun(_)
        )
    }

    pub(super) fn is_go_comparable(&self) -> bool {
        match self {
            GoType::Scalar(Native::Float | Native::Float32 | Native::BigInt)
            | GoType::List(_)
            | GoType::Fun(_) => false,
            GoType::Scalar(_) | GoType::Ordering => true,
            GoType::Opt(r) => r.is_go_comparable(),
            GoType::Record(r) => r.is_go_comparable(),
            GoType::Adt(a) => a.is_go_comparable(),
            GoType::Tuple(t) => t.is_go_comparable(),
        }
    }

    pub(super) fn contains_value(&self) -> bool {
        match self {
            GoType::Scalar(_) | GoType::Ordering => false,
            GoType::Fun(_) => true,
            GoType::Opt(r) => r.contains_value(),
            GoType::Record(r) => r.contains_value(),
            GoType::Adt(a) => a.contains_value(),
            GoType::Tuple(t) => t.contains_value(),
            GoType::List(elem) => elem.contains_value(),
        }
    }

    pub(super) fn of(lang: &Known, decls: &TypeDecls, ty: Option<&IrType>) -> Option<GoType> {
        Self::of_depth(lang, decls, ty, 0)
    }

    pub(super) fn of_specialized(
        lang: &Known,
        decls: &TypeDecls,
        ty: Option<&IrType>,
    ) -> Option<GoType> {
        Self::of_specialized_depth(lang, decls, ty, 0)
    }

    pub(super) fn of_depth(
        lang: &Known,
        decls: &TypeDecls,
        ty: Option<&IrType>,
        depth: usize,
    ) -> Option<GoType> {
        Self::of_mode_depth(lang, decls, ty, depth, false)
    }

    pub(super) fn of_specialized_depth(
        lang: &Known,
        decls: &TypeDecls,
        ty: Option<&IrType>,
        depth: usize,
    ) -> Option<GoType> {
        Self::of_mode_depth(lang, decls, ty, depth, true)
    }

    fn of_mode_depth(
        lang: &Known,
        decls: &TypeDecls,
        ty: Option<&IrType>,
        depth: usize,
        allow_fun: bool,
    ) -> Option<GoType> {
        let raw_ty = ty?;
        if depth == 0 && !in_ptr_builder() {
            let key = (allow_fun, raw_ty.clone());
            if let Some(hit) = decls.caches.borrow().go_type.get(&key) {
                return hit.clone();
            }
            let val = Self::of_mode_depth_uncached(lang, decls, raw_ty, 0, allow_fun);
            decls.caches.borrow_mut().go_type.insert(key, val.clone());
            return val;
        }
        Self::of_mode_depth_uncached(lang, decls, raw_ty, depth, allow_fun)
    }

    fn of_mode_depth_uncached(
        lang: &Known,
        decls: &TypeDecls,
        ty: &IrType,
        depth: usize,
        allow_fun: bool,
    ) -> Option<GoType> {
        if depth > MAX_LAYOUT_DEPTH {
            return None;
        }
        let unfolded = unfold_head(decls, ty).ok()?;
        match &*unfolded {
            IrType::Tuple(_) => {
                TupleShape::of_depth(lang, decls, Some(&unfolded), depth).map(GoType::Tuple)
            }
            IrType::Record { .. } => {
                RecordShape::of_depth(lang, decls, Some(&unfolded), depth).map(GoType::Record)
            }
            IrType::Named { module, name, args } => {
                if args.is_empty() && is_ordering_type(lang, module, name) {
                    return Some(GoType::Ordering);
                }
                if let Some(native) = Native::of(lang, Some(&unfolded))
                    .or_else(|| Some(unboxed_scalar(lang, decls, module, name, depth)?.1))
                {
                    return Some(GoType::Scalar(native));
                }
                if lang.is(Lang::Option, module, name) {
                    return OptRepr::of_depth(lang, decls, Some(&unfolded), depth).map(GoType::Opt);
                }
                if lang.is(Lang::List, module, name) {
                    return list_of_depth(lang, decls, &unfolded, depth);
                }
                AdtShape::of_depth(lang, decls, Some(&unfolded), depth).map(GoType::Adt)
            }
            IrType::Fun { .. } if allow_fun => {
                FunRepr::of_depth(lang, decls, &unfolded, depth).map(GoType::Fun)
            }
            IrType::Var(_)
            | IrType::App { .. }
            | IrType::Fun { .. }
            | IrType::Forall { .. }
            | IrType::Exists { .. } => None,
        }
    }

    pub(super) fn go_type(&self) -> String {
        match self {
            GoType::Scalar(n) => n.go().to_owned(),
            GoType::Ordering => "int8".to_owned(),
            GoType::Opt(r) => r.go_type(),
            GoType::Record(s) => s.go_type(),
            GoType::Adt(s) => s.go_type(),
            GoType::Tuple(s) => s.go_type(),
            GoType::List(elem) => format!("[]{}", elem.go_type()),
            GoType::Fun(f) => f.go_type(),
        }
    }

    pub(super) fn unbox_doc<'a>(&self, a: &'a DocumentArena<'a>, v: Document<'a>) -> Document<'a> {
        match self {
            GoType::Scalar(n) => n.unbox(a, v),
            GoType::Ordering => call(a, "flickrt.AsOrdering", [v]),
            GoType::Opt(r) => r.unbox_doc(a, v),
            GoType::Record(s) => s.unbox_doc(a, v),
            GoType::Adt(s) => s.unbox_doc(a, v),
            GoType::Tuple(s) => s.unbox_doc(a, v),
            GoType::List(elem) => list_unbox_doc(a, v, elem).doc,
            GoType::Fun(f) => f.unbox_doc(a, v),
        }
    }

    pub(super) fn box_if_needed<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        v: Document<'a>,
    ) -> Document<'a> {
        match self {
            GoType::Scalar(_) | GoType::Record(_) => v,
            GoType::Ordering => call(a, "flickrt.BoxOrdering", [v]),
            GoType::Opt(r) => r.box_doc(a, v),
            GoType::Adt(s) => s.box_doc(a, v),
            GoType::Tuple(s) => s.box_doc(a, v),
            GoType::List(elem) => list_box_doc(a, v, elem).doc,
            GoType::Fun(f) => f.box_doc(a, v),
        }
    }
}
