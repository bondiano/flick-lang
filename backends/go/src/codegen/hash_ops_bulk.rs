//! Typed Go slice bulk operations (`HashMap.from_list`, `HashMap.insert_many`,
//! `HashMap.remove_many`) and typed `HashSet` operations (`insert`, `remove`,
//! `member`, `from_list`).

use flick_ir::{Expr, Stage};
use flick_pretty::Document;

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed};
use super::hash_ops::key_want_for;
use super::hash_spec::{HashKeyKind, classify_hash_key, key_box_fn_expr, map_val_go_type};
use super::layout::{Code, call};
use super::slot_ops::tuple_slot_box_expr;
use super::tuple::TupleShape;

impl<'a> Gen<'a> {
    pub(super) fn emit_hashmap_from_list(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(elem) = self.arg_expr_or_piped_ty(1, args, piped)? else {
            return None;
        };
        let GoType::Tuple(tup) = *elem else {
            return None;
        };
        if tup.fields.len() != 2 {
            return None;
        }
        let list_gt = GoType::List(Box::new(GoType::Tuple(tup.clone())));
        self.register_go_type(&list_gt);
        let k_slot_gt = tup.fields[0].to_go_type();
        let kind = classify_hash_key(k_slot_gt.as_ref());
        let unpack = self.pair_unpack_doc(&tup, &kind);
        let v = self.eval_list_args(args, piped, &[None, Some(list_gt)]);
        let fb = self.context();
        let a = self.a;
        let doc = match kind {
            HashKeyKind::Int => call(
                a,
                "flickrt.HashMapFromListIntSlice",
                [fb, v[0].doc, v[1].doc, unpack],
            ),
            HashKeyKind::String => call(
                a,
                "flickrt.HashMapFromListStringSlice",
                [fb, v[0].doc, v[1].doc, unpack],
            ),
            HashKeyKind::Comparable(kt) => {
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&kt)));
                call(
                    a,
                    "flickrt.HashMapFromListComparableSlice",
                    [fb, v[0].doc, v[1].doc, unpack, box_k],
                )
            }
            HashKeyKind::Dynamic => call(
                a,
                "flickrt.HashMapFromListSlice",
                [fb, v[0].doc, v[1].doc, unpack],
            ),
        };
        Some(Typed {
            code: Code::call(doc),
            ty: None,
        })
    }

    pub(super) fn emit_hashmap_set_many(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(elem) = self.arg_expr_or_piped_ty(0, args, piped)? else {
            return None;
        };
        let GoType::Tuple(tup) = *elem else {
            return None;
        };
        if tup.fields.len() != 2 {
            return None;
        }
        let list_gt = GoType::List(Box::new(GoType::Tuple(tup.clone())));
        self.register_go_type(&list_gt);
        let k_slot_gt = tup.fields[0].to_go_type();
        let kind = classify_hash_key(k_slot_gt.as_ref());
        let unpack = self.pair_unpack_doc(&tup, &kind);
        let v = self.eval_list_args(args, piped, &[Some(list_gt), None]);
        let fb = self.context();
        let a = self.a;
        let doc = match kind {
            HashKeyKind::Int => call(
                a,
                "flickrt.HashMapSetManyIntSlice",
                [fb, v[0].doc, v[1].doc, unpack],
            ),
            HashKeyKind::String => call(
                a,
                "flickrt.HashMapSetManyStringSlice",
                [fb, v[0].doc, v[1].doc, unpack],
            ),
            HashKeyKind::Comparable(kt) => {
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&kt)));
                call(
                    a,
                    "flickrt.HashMapSetManyComparableSlice",
                    [fb, v[0].doc, v[1].doc, unpack, box_k],
                )
            }
            HashKeyKind::Dynamic => call(
                a,
                "flickrt.HashMapSetManySlice",
                [fb, v[0].doc, v[1].doc, unpack],
            ),
        };
        Some(Typed {
            code: Code::call(doc),
            ty: None,
        })
    }

    fn pair_unpack_doc(&mut self, tup: &TupleShape, kind: &HashKeyKind) -> Document<'a> {
        let k_slot_gt = tup.fields[0].to_go_type();
        let v_slot_gt = tup.fields[1].to_go_type();
        let val_go = if matches!(kind, HashKeyKind::Dynamic) {
            None
        } else {
            map_val_go_type(v_slot_gt.as_ref())
        };
        let (k_out, k_expr) = match (kind, &k_slot_gt) {
            (HashKeyKind::Dynamic, _) | (_, None) => (
                "flickrt.Value".to_owned(),
                tuple_slot_box_expr("p.f0", &tup.fields[0]),
            ),
            (_, Some(kg)) => (kg.go_type(), "p.f0".to_owned()),
        };
        let (v_out, v_expr) = match &val_go {
            Some(vg) => (vg.go_type(), "p.f1".to_owned()),
            None => (
                "flickrt.Value".to_owned(),
                tuple_slot_box_expr("p.f1", &tup.fields[1]),
            ),
        };
        let p_ty = tup.go_type();
        let src = format!("func(p {p_ty}) ({k_out}, {v_out}) {{ return {k_expr}, {v_expr} }}");
        self.a.text(self.a.alloc_str(&src))
    }

    pub(super) fn emit_hashmap_remove_many(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let GoType::List(k_elem) = self.arg_expr_or_piped_ty(0, args, piped)? else {
            return None;
        };
        let list_gt = GoType::List(k_elem.clone());
        self.register_go_type(&list_gt);
        let v_go = self
            .hashmap_kv_types(e.ty.as_deref())
            .or_else(|| self.hashmap_kv_types(Self::last_arg_ty(args, piped_expr)))
            .and_then(|(_, v)| v);
        let val_go = map_val_go_type(v_go.as_ref());
        let v_ty = self.go_type_name(val_go.as_ref());
        let kind = classify_hash_key(Some(&k_elem));
        let v = self.eval_list_args(args, piped, &[Some(list_gt), None]);
        let fb = self.context();
        let a = self.a;
        let doc = match kind {
            HashKeyKind::Int => {
                let callee = a.alloc_str(&format!("flickrt.HashMapRemoveManyIntSlice[{v_ty}]"));
                call(a, callee, [fb, v[0].doc, v[1].doc])
            }
            HashKeyKind::String => {
                let callee = a.alloc_str(&format!("flickrt.HashMapRemoveManyStringSlice[{v_ty}]"));
                call(a, callee, [fb, v[0].doc, v[1].doc])
            }
            HashKeyKind::Comparable(kt) => {
                let k_ty = kt.go_type();
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&kt)));
                let callee = a.alloc_str(&format!(
                    "flickrt.HashMapRemoveManyComparableSlice[{k_ty}, {v_ty}]"
                ));
                call(a, callee, [fb, v[0].doc, v[1].doc, box_k])
            }
            HashKeyKind::Dynamic => {
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&k_elem)));
                call(
                    a,
                    "flickrt.HashMapRemoveManySlice",
                    [fb, v[0].doc, v[1].doc, box_k],
                )
            }
        };
        Some(Typed {
            code: Code::call(doc),
            ty: None,
        })
    }

    pub(super) fn emit_hashset_insert(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let k_go = self
            .hashset_elem_type(e.ty.as_deref())
            .or_else(|| self.hashset_elem_type(Self::last_arg_ty(args, piped_expr)))?;
        let kind = classify_hash_key(Some(&k_go));
        if matches!(kind, HashKeyKind::Dynamic) {
            return None;
        }
        let k_want = key_want_for(&kind);
        if let Some(ref kt) = k_want {
            self.register_go_type(kt);
        }
        let v = self.eval_list_args(args, piped, &[k_want, None]);
        let fb = self.context();
        let a = self.a;
        let doc = match kind {
            HashKeyKind::Int => call(a, "flickrt.HashSetInsertInt", [fb, v[0].doc, v[1].doc]),
            HashKeyKind::String => call(a, "flickrt.HashSetInsertString", [fb, v[0].doc, v[1].doc]),
            HashKeyKind::Comparable(kt) => {
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&kt)));
                call(
                    a,
                    "flickrt.HashSetInsertComparable",
                    [fb, v[0].doc, v[1].doc, box_k],
                )
            }
            HashKeyKind::Dynamic => unreachable!(),
        };
        Some(Typed {
            code: Code::call(doc),
            ty: None,
        })
    }

    pub(super) fn emit_hashset_remove(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let k_go = self
            .hashset_elem_type(e.ty.as_deref())
            .or_else(|| self.hashset_elem_type(Self::last_arg_ty(args, piped_expr)))?;
        let kind = classify_hash_key(Some(&k_go));
        if matches!(kind, HashKeyKind::Dynamic) {
            return None;
        }
        let k_want = key_want_for(&kind);
        if let Some(ref kt) = k_want {
            self.register_go_type(kt);
        }
        let v = self.eval_list_args(args, piped, &[k_want, None]);
        let fb = self.context();
        let a = self.a;
        let doc = match kind {
            HashKeyKind::Int => call(a, "flickrt.HashSetRemoveInt", [fb, v[0].doc, v[1].doc]),
            HashKeyKind::String => call(a, "flickrt.HashSetRemoveString", [fb, v[0].doc, v[1].doc]),
            HashKeyKind::Comparable(kt) => {
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&kt)));
                call(
                    a,
                    "flickrt.HashSetRemoveComparable",
                    [fb, v[0].doc, v[1].doc, box_k],
                )
            }
            HashKeyKind::Dynamic => unreachable!(),
        };
        Some(Typed {
            code: Code::call(doc),
            ty: None,
        })
    }

    pub(super) fn emit_hashset_member(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Typed<'a> {
        let k_go = self
            .hashset_elem_type(Self::last_arg_ty(args, piped_expr))
            .or_else(|| {
                args.first()
                    .and_then(|(x, _)| self.go_type_of(x.ty.as_deref()))
            });
        let kind = classify_hash_key(k_go.as_ref());
        let k_want = key_want_for(&kind);
        if let Some(ref kt) = k_want {
            self.register_go_type(kt);
        }
        let v = self.eval_list_args(args, piped, &[k_want, None]);
        let fb = self.context();
        let a = self.a;
        let doc = match kind {
            HashKeyKind::Int => call(a, "flickrt.HashSetMemberInt", [fb, v[0].doc, v[1].doc]),
            HashKeyKind::String => call(a, "flickrt.HashSetMemberString", [fb, v[0].doc, v[1].doc]),
            HashKeyKind::Comparable(kt) => {
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&kt)));
                call(
                    a,
                    "flickrt.HashSetMemberComparable",
                    [fb, v[0].doc, v[1].doc, box_k],
                )
            }
            HashKeyKind::Dynamic => call(a, "flickrt.HashSetMemberBool", [fb, v[0].doc, v[1].doc]),
        };
        Typed {
            code: Code::call(doc),
            ty: Some(GoType::Scalar(Native::Bool)),
        }
    }

    pub(super) fn emit_hashset_from_list(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(k_elem) = self.arg_expr_or_piped_ty(1, args, piped)? else {
            return None;
        };
        let list_gt = GoType::List(k_elem.clone());
        self.register_go_type(&list_gt);
        let kind = classify_hash_key(Some(&k_elem));
        let v = self.eval_list_args(args, piped, &[None, Some(list_gt)]);
        let fb = self.context();
        let a = self.a;
        let doc = match kind {
            HashKeyKind::Int => call(
                a,
                "flickrt.HashSetFromListIntSlice",
                [fb, v[0].doc, v[1].doc],
            ),
            HashKeyKind::String => call(
                a,
                "flickrt.HashSetFromListStringSlice",
                [fb, v[0].doc, v[1].doc],
            ),
            HashKeyKind::Comparable(kt) => {
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&kt)));
                call(
                    a,
                    "flickrt.HashSetFromListComparableSlice",
                    [fb, v[0].doc, v[1].doc, box_k],
                )
            }
            HashKeyKind::Dynamic => {
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&k_elem)));
                call(
                    a,
                    "flickrt.HashSetFromListSlice",
                    [fb, v[0].doc, v[1].doc, box_k],
                )
            }
        };
        Some(Typed {
            code: Code::call(doc),
            ty: None,
        })
    }
}
