//! Whole-program specialization lowerings for `"flick:rt"` canonical
//! `EqHash`, `HashSet.empty`, and `HashMap.empty` witnesses when `Hash`
//! dictionary evidence is statically resolved on scalar or derived key types.

use flick_ir::{Dict, Expr, ExprKind, IrType, Lang};

use super::Gen;
use super::closures::returning;
use super::derive_ops::{TypedMethod, matches_target, target_of_go_type};
use super::go_type::{GoType, unfold_head};
use super::layout::{Code, call, closure};
use super::scalar_ops::{ScalarMethod, scalar_instance_head};

impl<'a> Gen<'a> {
    /// Lowers `HashMap.empty`, `HashSet.empty`, and `EqHash.canonical` applied to
    /// a static scalar or derived `Hash` dictionary into `HashMapEmptyDirect`,
    /// `HashSetEmptyDirect`, or `EqHashDirect`.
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
        let helper = match export {
            "hashMapEmpty" => "flickrt.HashMapEmptyDirect",
            "hashSetEmpty" => "flickrt.HashSetEmptyDirect",
            "eqHashCanonical" => "flickrt.EqHashDirect",
            _ => return None,
        };
        let decls = self.decls?;
        let unfolded = unfold_head(decls, e.ty.as_deref()?).ok()?;
        let IrType::Named { args, .. } = unfolded.as_ref() else {
            return None;
        };
        let key_go = self.go_type_of(args.get(1).map(|v| &**v))?;
        let dict = &dicts[0];
        let a = self.a;
        let (pa, pb, pk, eq_doc, hash_doc) = if let GoType::Scalar(n) = key_go
            && let Some((class, s)) = scalar_instance_head(dict, self.input.lang)
            && s == n
            && self
                .input
                .lang
                .get(Lang::Hash)
                .is_some_and(|(_, c)| c == class)
        {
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
            let target = target_of_go_type(&key_go)?;
            let derived = self.derived?;
            let eq_super = Dict::Super {
                dict: Box::new(dict.clone()),
                class: "Eq".to_owned(),
            };
            if !matches_target(dict, Lang::Hash, &target, self.input.lang, derived)
                || !matches_target(&eq_super, Lang::Eq, &target, self.input.lang, derived)
            {
                return None;
            }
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
}
