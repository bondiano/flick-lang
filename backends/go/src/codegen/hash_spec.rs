//! Whole-program specialization lowerings for `"flick:rt"` canonical
//! `EqHash`, `HashSet.empty`, and `HashMap.empty` witnesses when `Hash`
//! dictionary evidence is statically resolved on scalar or derived key types,
//! plus shared key/value representation helpers for typed HAMT operations.

use std::iter;

use flick_ir::{Dict, Expr, ExprKind, IrType, Lang};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::adt::AdtOps;
use super::arith::Native;
use super::closures::returning;
use super::derive_ops::{TypedMethod, matches_target, target_of_go_type};
use super::go_type::{GoType, unfold_head};
use super::layout::{Code, call, closure};
use super::list_typed::elem_hash_fn_expr;
use super::scalar_ops::{ScalarMethod, scalar_instance_head};
use super::slot_opt_ops::{opt_as_fn, opt_box_fn};

/// Classification of a key type `K` for typed HAMT fast paths.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum HashKeyKind {
    Int,
    String,
    Comparable(GoType),
    Dynamic,
}

pub(super) fn classify_hash_key(gt: Option<&GoType>) -> HashKeyKind {
    match gt {
        Some(GoType::Scalar(Native::Int)) => HashKeyKind::Int,
        Some(GoType::Scalar(Native::String)) => HashKeyKind::String,
        Some(other) if other.is_go_comparable() => HashKeyKind::Comparable(other.clone()),
        _ => HashKeyKind::Dynamic,
    }
}

/// Go type parameter `V` stored inside `*flickrt.typedMap[K, V]`.
/// Only the 5 scalars with dedicated unboxed `Opt` payloads are stored unboxed;
/// all other concrete or polymorphic value types are stored as `flickrt.Value`.
pub(super) fn map_val_go_type(v: Option<&GoType>) -> Option<GoType> {
    match v {
        Some(GoType::Scalar(
            n @ (Native::Int | Native::Float | Native::Bool | Native::String | Native::BigInt),
        )) => Some(GoType::Scalar(*n)),
        _ => None,
    }
}

/// Go expression of type `func(K) flickrt.Value` (or `nil` when `K` is already
/// a valid `flickrt.Value`, i.e., scalars and closed records).
pub(super) fn key_box_fn_expr(gt: &GoType) -> String {
    match gt {
        GoType::Scalar(_) | GoType::Record(_) => "nil".to_owned(),
        GoType::Ordering => "flickrt.BoxOrdering".to_owned(),
        GoType::Adt(a) => a.box_fn(),
        GoType::Tuple(t) => t.box_fn(),
        GoType::Opt(r) => opt_box_fn(r),
        GoType::List(elem) => format!(
            "func(v []{}) flickrt.Value {{ return {} }}",
            elem.go_type(),
            super::list_typed::list_box_expr("v", elem)
        ),
        GoType::Fun(_) => unreachable!("functions are not comparable HashMap keys"),
    }
}

/// Go expression of type `func(flickrt.Value) K` (or `nil` when `v.(K)` works
/// directly for scalars).
pub(super) fn key_unbox_fn_expr(gt: &GoType) -> String {
    match gt {
        GoType::Scalar(_) => "nil".to_owned(),
        GoType::Ordering => "flickrt.AsOrdering".to_owned(),
        GoType::Record(r) => r.unbox_fn(),
        GoType::Adt(a) => a.unbox_fn(),
        GoType::Tuple(t) => t.unbox_fn(),
        GoType::Opt(r) => opt_as_fn(r),
        GoType::List(elem) => format!(
            "func(v flickrt.Value) []{} {{ return {} }}",
            elem.go_type(),
            super::list_typed::list_unbox_expr("v", elem, false)
        ),
        GoType::Fun(_) => unreachable!("functions are not unboxed HashMap keys or Opt payloads"),
    }
}

/// Go expression of type `func(flickrt.Value) V` for unboxing a map value into
/// a non-scalar concrete `GoType` inside `Opt[V]`.
pub(super) fn val_unbox_fn_expr(gt: &GoType) -> String {
    match gt {
        GoType::Scalar(n) => format!("flickrt.As{}", n.name()),
        _ => key_unbox_fn_expr(gt),
    }
}

impl<'a> Gen<'a> {
    /// Extracts `(key_go, val_go)` from a `HashMap w k v` IR type.
    pub(super) fn hashmap_kv_types(
        &self,
        ty: Option<&IrType>,
    ) -> Option<(Option<GoType>, Option<GoType>)> {
        let decls = self.decls?;
        let unfolded = unfold_head(decls, ty?).ok()?;
        let IrType::Named { args, .. } = unfolded.as_ref() else {
            return None;
        };
        if args.len() != 3 {
            return None;
        }
        Some((
            self.go_type_of(Some(&args[1])),
            self.go_type_of(Some(&args[2])),
        ))
    }

    /// Extracts `elem_go` from a `HashSet w a` IR type.
    pub(super) fn hashset_elem_type(&self, ty: Option<&IrType>) -> Option<GoType> {
        let decls = self.decls?;
        let unfolded = unfold_head(decls, ty?).ok()?;
        let IrType::Named { args, .. } = unfolded.as_ref() else {
            return None;
        };
        if args.len() != 2 {
            return None;
        }
        self.go_type_of(Some(&args[1]))
    }

    /// Lowers `HashMap.empty`, `HashSet.empty`, and `EqHash.canonical` applied to
    /// a static scalar or derived `Hash` dictionary into typed HAMT constructors
    /// for Go-comparable keys, or `HashMapEmptyDirect` / `HashSetEmptyDirect` /
    /// `EqHashDirect` for non-comparable keys (`Float`, `BigInt`, `List`, etc.).
    pub(super) fn try_direct_eq_hash(
        &mut self,
        e: &Expr,
        inner: &Expr,
        dicts: &[Dict],
    ) -> Option<Code<'a>> {
        if dicts.len() != 1 {
            return None;
        }
        let ExprKind::Global { module, name, .. } = &inner.kind else {
            return None;
        };
        let export = self.rt_foreign_export(module, name, 1)?;
        if !matches!(export, "hashMapEmpty" | "hashSetEmpty" | "eqHashCanonical") {
            return None;
        }
        let decls = self.decls?;
        let unfolded = unfold_head(decls, e.ty.as_deref()?).ok()?;
        let IrType::Named { args, .. } = unfolded.as_ref() else {
            return None;
        };
        let key_go = self.go_type_of(args.get(1).map(|v| &**v))?;
        let val_go = if export == "hashMapEmpty" {
            map_val_go_type(self.go_type_of(args.get(2).map(|v| &**v)).as_ref())
        } else {
            None
        };
        let dict = &dicts[0];
        let is_canonical_scalar = matches!(key_go, GoType::Scalar(n)
        if scalar_instance_head(dict, self.input.lang)
            .is_some_and(|(class, s)| {
                s == n
                    && self
                        .input
                        .lang
                        .get(Lang::Hash)
                        .is_some_and(|(_, c)| c == class)
            }));
        let is_canonical_derived = if is_canonical_scalar {
            false
        } else if let Some(target) = target_of_go_type(&key_go)
            && let Some(derived) = self.derived
        {
            let eq_super = Dict::Super {
                dict: Box::new(dict.clone()),
                class: "Eq".to_owned(),
            };
            matches_target(dict, Lang::Hash, &target, self.input.lang, derived)
                && matches_target(&eq_super, Lang::Eq, &target, self.input.lang, derived)
        } else {
            false
        };
        if !is_canonical_scalar && !is_canonical_derived {
            return None;
        }

        if let Some(code) = self.try_typed_empty_or_witness(export, &key_go, val_go.as_ref()) {
            return Some(code);
        }
        self.emit_direct_eq_hash_closures(export, &key_go)
    }

    fn emit_direct_eq_hash_closures(&mut self, export: &str, key_go: &GoType) -> Option<Code<'a>> {
        let a = self.a;
        let helper = match export {
            "hashMapEmpty" => "flickrt.HashMapEmptyDirect",
            "hashSetEmpty" => "flickrt.HashSetEmptyDirect",
            "eqHashCanonical" => "flickrt.EqHashDirect",
            _ => return None,
        };
        let (pa, pb, pk, eq_doc, hash_doc) = if let GoType::Scalar(n) = *key_go {
            let (pa, pb, pk) = (self.temp(), self.temp(), self.temp());
            let lhs = Code::from(n.unbox(a, a.text(pa)));
            let rhs = Code::from(n.unbox(a, a.text(pb)));
            let kv = Code::from(n.unbox(a, a.text(pk)));
            (
                pa,
                pb,
                pk,
                self.scalar_method_call(ScalarMethod::Eq(n), &[lhs, rhs])
                    .code
                    .doc,
                self.scalar_method_call(ScalarMethod::Hash(n), &[kv])
                    .code
                    .doc,
            )
        } else {
            let target = target_of_go_type(key_go)?;
            let (pa, pb, pk) = (self.temp(), self.temp(), self.temp());
            let gt = target.to_go_type();
            self.register_go_type(&gt);
            let lhs = Code::from(gt.unbox_doc(a, a.text(pa)));
            let rhs = Code::from(gt.unbox_doc(a, a.text(pb)));
            let kv = Code::from(gt.unbox_doc(a, a.text(pk)));
            (
                pa,
                pb,
                pk,
                self.typed_method_call(&TypedMethod::Eq(target.clone()), &[lhs, rhs])
                    .code
                    .doc,
                self.typed_method_call(&TypedMethod::Hash(target), &[kv])
                    .code
                    .doc,
            )
        };
        let eq_fn = closure(
            a,
            format!("func(_ *flickrt.Fiber, {pa}, {pb} flickrt.Value) bool"),
            returning(a, eq_doc),
        );
        let hash_fn = closure(
            a,
            format!("func(_ *flickrt.Fiber, {pk} flickrt.Value) int32"),
            returning(a, hash_doc),
        );
        Some(Code::call(call(a, helper, [eq_fn, hash_fn])))
    }

    fn try_typed_empty_or_witness(
        &mut self,
        export: &str,
        key_go: &GoType,
        val_go: Option<&GoType>,
    ) -> Option<Code<'a>> {
        let a = self.a;
        match classify_hash_key(Some(key_go)) {
            HashKeyKind::Int => match export {
                "hashMapEmpty" => {
                    let v_ty = self.go_type_name(val_go);
                    Some(Code::call(docvec![
                        a,
                        "flickrt.HashMapEmptyInt[",
                        v_ty,
                        "]()"
                    ]))
                }
                "hashSetEmpty" => Some(Code::call(call(
                    a,
                    "flickrt.HashSetEmptyInt",
                    iter::empty::<Document<'a>>(),
                ))),
                "eqHashCanonical" => Some(self.code("flickrt.EqHashInt")),
                _ => None,
            },
            HashKeyKind::String => match export {
                "hashMapEmpty" => {
                    let v_ty = self.go_type_name(val_go);
                    Some(Code::call(docvec![
                        a,
                        "flickrt.HashMapEmptyString[",
                        v_ty,
                        "]()"
                    ]))
                }
                "hashSetEmpty" => Some(Code::call(call(
                    a,
                    "flickrt.HashSetEmptyString",
                    iter::empty::<Document<'a>>(),
                ))),
                "eqHashCanonical" => Some(self.code("flickrt.EqHashString")),
                _ => None,
            },
            HashKeyKind::Comparable(kt) => {
                self.register_go_type_ops(&kt, AdtOps::HASH);
                let k_ty = a.alloc_str(&kt.go_type());
                let hash_fn = a.text(a.alloc_str(&elem_hash_fn_expr(&kt)));
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&kt)));
                let unbox_k = a.text(a.alloc_str(&key_unbox_fn_expr(&kt)));
                match export {
                    "hashMapEmpty" => {
                        let v_ty = self.go_type_name(val_go);
                        let callee =
                            a.alloc_str(&format!("flickrt.HashMapEmptyComparable[{k_ty}, {v_ty}]"));
                        Some(Code::call(call(a, callee, [hash_fn, box_k, unbox_k])))
                    }
                    "hashSetEmpty" => {
                        let callee =
                            a.alloc_str(&format!("flickrt.HashSetEmptyComparable[{k_ty}]"));
                        Some(Code::call(call(a, callee, [hash_fn, box_k, unbox_k])))
                    }
                    "eqHashCanonical" => {
                        let callee = a.alloc_str(&format!("flickrt.EqHashComparable[{k_ty}]"));
                        Some(Code::call(call(a, callee, [hash_fn, box_k, unbox_k])))
                    }
                    _ => None,
                }
            }
            HashKeyKind::Dynamic => None,
        }
    }
}
