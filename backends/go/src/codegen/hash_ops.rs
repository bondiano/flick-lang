//! Typed Go lowering for `"flick:rt"`, `"flick:HashMap"`, and `"flick:HashSet"`
//! dispatch and lookup/membership operations (`get`, `get_hash`, `has`, `has_hash`).

use flick_ir::{Binding as IrBinding, Expr, ExprKind, IrType, ItemKind, Stage};
use flick_pretty::Document;

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, OptPayload, OptRepr, Typed};
use super::hash_spec::{
    HashKeyKind, classify_hash_key, key_box_fn_expr, map_val_go_type, val_unbox_fn_expr,
};
use super::layout::{Code, call};
use super::list_cb_emit::cb_is_pure;

impl<'a> Gen<'a> {
    pub(super) fn builtin_hash_foreign(
        &self,
        module: &str,
        name: &str,
        depth: usize,
    ) -> Option<(&'a str, &'a str)> {
        if depth > 3
            || !matches!(module, "HashMap" | "HashSet")
            || self.input.own_module(module).is_some()
        {
            return None;
        }
        let m = self
            .input
            .builtins
            .iter()
            .copied()
            .find(|m| m.name == module)?;
        for item in &m.items {
            match &item.kind {
                ItemKind::Foreign(f) if f.name == name && f.dicts == 0 => {
                    if let IrBinding::Module { from, name: export } = &f.binding
                        && matches!(
                            from.as_str(),
                            "flick:rt" | "flick:HashMap" | "flick:HashSet"
                        )
                    {
                        return Some((from.as_str(), export.as_str()));
                    }
                    return None;
                }
                ItemKind::Value {
                    name: item_name,
                    dicts,
                    body,
                    ..
                } if item_name == name && dicts.is_empty() => {
                    if let ExprKind::Global {
                        module: m2,
                        name: n2,
                        ..
                    } = &body.kind
                    {
                        return self.builtin_hash_foreign(m2, n2, depth + 1);
                    }
                    return None;
                }
                _ => {}
            }
        }
        None
    }

    pub(super) fn hash_piped_arg_want(
        &self,
        head: &Expr,
        total_args: usize,
        piped_arg: &Expr,
    ) -> Option<GoType> {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        let (from, export) = self.builtin_hash_foreign(module, name, 0)?;
        if hash_op_arity(from, export)? != total_args {
            return None;
        }
        if matches!(
            (from, export),
            ("flick:HashMap", "flickFromList") | ("flick:rt", "hashSetFromList")
        ) {
            return self
                .predict_go_type(piped_arg, &[])
                .or_else(|| self.go_type_of(piped_arg.ty.as_deref()))
                .filter(|gt| matches!(gt, GoType::List(_)));
        }
        None
    }

    pub(super) fn hash_call_result_ty(
        &self,
        e: &Expr,
        head: &Expr,
        total_args: usize,
    ) -> Option<GoType> {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        let (from, export) = self.builtin_hash_foreign(module, name, 0)?;
        if hash_op_arity(from, export)? != total_args || !all_call_stages_pure(e) {
            return None;
        }
        match (from, export) {
            ("flick:rt", "hashMapGet") | ("flick:HashMap", "flickGetHash") => {
                self.opt_repr_of(e.ty.as_deref()).map(GoType::Opt)
            }
            ("flick:HashMap", "flickHas" | "flickHasHash") | ("flick:rt", "hashSetMember") => {
                Some(GoType::Scalar(Native::Bool))
            }
            ("flick:HashMap", "flickReduce") => {
                let (f_expr, m_expr) = call_args_1_2(e)?;
                if !cb_is_pure(f_expr, 3) {
                    return None;
                }
                let (k_go, _) = self.hashmap_kv_types(m_expr.ty.as_deref())?;
                if matches!(classify_hash_key(k_go.as_ref()), HashKeyKind::Dynamic) {
                    return None;
                }
                self.go_type_of(e.ty.as_deref())
            }
            _ => None,
        }
    }

    pub(super) fn try_typed_hash_call(
        &mut self,
        e: &Expr,
        head: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        if args.iter().any(|(_, s)| *s != Stage::Pure)
            || piped.is_some_and(|(_, s)| *s != Stage::Pure)
        {
            return None;
        }
        let (from, export) = self.builtin_hash_foreign(module, name, 0)?;
        if hash_op_arity(from, export)? != args.len() + usize::from(piped.is_some()) {
            return None;
        }
        match (from, export) {
            ("flick:rt", "hashMapGet") => self.emit_hashmap_get(e, args, piped, piped_expr),
            ("flick:HashMap", "flickGetHash") => self.emit_hashmap_get_hash(e, args, piped),
            ("flick:HashMap", "flickHas") => Some(self.emit_hashmap_has(args, piped, piped_expr)),
            ("flick:HashMap", "flickHasHash") => Some(self.emit_hashmap_has_hash(args, piped)),
            ("flick:rt", "hashMapInsert") => self.emit_hashmap_insert(e, args, piped, piped_expr),
            ("flick:rt", "hashMapRemove") => self.emit_hashmap_remove(e, args, piped, piped_expr),
            ("flick:HashMap", "flickModify") => {
                self.emit_hashmap_modify(e, args, piped, piped_expr)
            }
            ("flick:HashMap", "flickFromList") => self.emit_hashmap_from_list(args, piped),
            ("flick:HashMap", "flickSetMany") => self.emit_hashmap_set_many(args, piped),
            ("flick:HashMap", "flickRemoveMany") => {
                self.emit_hashmap_remove_many(e, args, piped, piped_expr)
            }
            ("flick:HashMap", "flickReduce") => {
                self.emit_hashmap_reduce(e, args, piped, piped_expr)
            }
            ("flick:rt", "hashSetInsert") => self.emit_hashset_insert(e, args, piped, piped_expr),
            ("flick:rt", "hashSetRemove") => self.emit_hashset_remove(e, args, piped, piped_expr),
            ("flick:rt", "hashSetMember") => {
                Some(self.emit_hashset_member(args, piped, piped_expr))
            }
            ("flick:rt", "hashSetFromList") => self.emit_hashset_from_list(args, piped),
            _ => None,
        }
    }

    pub(super) fn last_arg_ty<'b>(
        args: &[(&'b Expr, Stage)],
        piped_expr: Option<&'b Expr>,
    ) -> Option<&'b IrType> {
        piped_expr
            .or_else(|| args.last().map(|(x, _)| *x))
            .and_then(|x| x.ty.as_deref())
    }

    pub(super) fn eval_value_arg(
        &mut self,
        arg_opt: Option<&Expr>,
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Document<'a> {
        if let Some(ex) = arg_opt {
            self.expr(ex).doc
        } else {
            let (pv, _) = piped.expect("piped value argument");
            self.to_value(pv.clone()).doc
        }
    }

    fn emit_hashmap_get(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let repr = self.opt_repr_of(e.ty.as_deref())?;
        repr.visit_go_types(&mut |gt| self.register_go_type(gt));
        let m_ty = Self::last_arg_ty(args, piped_expr);
        let k_go = self
            .hashmap_kv_types(m_ty)
            .and_then(|(k, _)| k)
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
        let code = self.emit_get_call(fb, &repr, &kind, v[0].doc, v[1].doc);
        Some(Typed {
            code: Code::call(code),
            ty: Some(GoType::Opt(repr)),
        })
    }

    fn emit_get_call(
        &mut self,
        fb: Document<'a>,
        repr: &OptRepr,
        kind: &HashKeyKind,
        k_doc: Document<'a>,
        m_doc: Document<'a>,
    ) -> Document<'a> {
        let a = self.a;
        match repr {
            OptRepr::BoolSentinel => match kind {
                HashKeyKind::Int => call(a, "flickrt.HashMapGetIntBool", [fb, k_doc, m_doc]),
                HashKeyKind::String => call(a, "flickrt.HashMapGetStringBool", [fb, k_doc, m_doc]),
                HashKeyKind::Comparable(kt) => {
                    let box_k = a.text(a.alloc_str(&key_box_fn_expr(kt)));
                    call(
                        a,
                        "flickrt.HashMapGetComparableBool",
                        [fb, k_doc, m_doc, box_k],
                    )
                }
                HashKeyKind::Dynamic => call(a, "flickrt.HashMapGetBool", [fb, k_doc, m_doc]),
            },
            OptRepr::RefSentinel => match kind {
                HashKeyKind::Int => call(a, "flickrt.HashMapGetIntRef", [fb, k_doc, m_doc]),
                HashKeyKind::String => call(a, "flickrt.HashMapGetStringRef", [fb, k_doc, m_doc]),
                HashKeyKind::Comparable(kt) => {
                    let box_k = a.text(a.alloc_str(&key_box_fn_expr(kt)));
                    call(
                        a,
                        "flickrt.HashMapGetComparableRef",
                        [fb, k_doc, m_doc, box_k],
                    )
                }
                HashKeyKind::Dynamic => call(a, "flickrt.HashMapGetRef", [fb, k_doc, m_doc]),
            },
            OptRepr::Flag(
                p @ (OptPayload::Int
                | OptPayload::Float
                | OptPayload::String
                | OptPayload::BigInt
                | OptPayload::Value),
            ) => {
                let v_ty = p.go_type();
                match kind {
                    HashKeyKind::Int => {
                        let callee = a.alloc_str(&format!("flickrt.HashMapGetInt[{v_ty}]"));
                        call(a, callee, [fb, k_doc, m_doc])
                    }
                    HashKeyKind::String => {
                        let callee = a.alloc_str(&format!("flickrt.HashMapGetString[{v_ty}]"));
                        call(a, callee, [fb, k_doc, m_doc])
                    }
                    HashKeyKind::Comparable(kt) => {
                        let k_ty = kt.go_type();
                        let box_k = a.text(a.alloc_str(&key_box_fn_expr(kt)));
                        let callee =
                            a.alloc_str(&format!("flickrt.HashMapGetComparable[{k_ty}, {v_ty}]"));
                        call(a, callee, [fb, k_doc, m_doc, box_k])
                    }
                    HashKeyKind::Dynamic => {
                        let callee = a.alloc_str(&format!("flickrt.HashMapGetOpt[{v_ty}]"));
                        call(a, callee, [fb, k_doc, m_doc])
                    }
                }
            }
            OptRepr::Flag(p) => {
                let payload_gt = repr.payload_go_type().expect("unboxed OptPayload GoType");
                self.register_go_type(&payload_gt);
                let v_ty = p.go_type();
                let unbox_v = a.text(a.alloc_str(&val_unbox_fn_expr(&payload_gt)));
                match kind {
                    HashKeyKind::Int => {
                        let callee = a.alloc_str(&format!("flickrt.HashMapGetIntUnbox[{v_ty}]"));
                        call(a, callee, [fb, k_doc, m_doc, unbox_v])
                    }
                    HashKeyKind::String => {
                        let callee = a.alloc_str(&format!("flickrt.HashMapGetStringUnbox[{v_ty}]"));
                        call(a, callee, [fb, k_doc, m_doc, unbox_v])
                    }
                    HashKeyKind::Comparable(kt) => {
                        let k_ty = kt.go_type();
                        let box_k = a.text(a.alloc_str(&key_box_fn_expr(kt)));
                        let callee = a.alloc_str(&format!(
                            "flickrt.HashMapGetComparableUnbox[{k_ty}, {v_ty}]"
                        ));
                        call(a, callee, [fb, k_doc, m_doc, box_k, unbox_v])
                    }
                    HashKeyKind::Dynamic => {
                        let callee = a.alloc_str(&format!("flickrt.HashMapGetOptUnbox[{v_ty}]"));
                        call(a, callee, [fb, k_doc, m_doc, unbox_v])
                    }
                }
            }
        }
    }

    fn emit_hashmap_get_hash(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let repr = self.opt_repr_of(e.ty.as_deref())?;
        repr.visit_go_types(&mut |gt| self.register_go_type(gt));
        let v = self.eval_list_args(
            args,
            piped,
            &[None, Some(GoType::Scalar(Native::Int)), None],
        );
        let fb = self.context();
        let a = self.a;
        let doc = match &repr {
            OptRepr::BoolSentinel => call(
                a,
                "flickrt.HashMapGetHashBool",
                [fb, v[0].doc, v[1].doc, v[2].doc],
            ),
            OptRepr::RefSentinel => call(
                a,
                "flickrt.HashMapGetHashRef",
                [fb, v[0].doc, v[1].doc, v[2].doc],
            ),
            OptRepr::Flag(
                p @ (OptPayload::Int
                | OptPayload::Float
                | OptPayload::String
                | OptPayload::BigInt
                | OptPayload::Value),
            ) => {
                let callee = a.alloc_str(&format!("flickrt.HashMapGetHashOpt[{}]", p.go_type()));
                call(a, callee, [fb, v[0].doc, v[1].doc, v[2].doc])
            }
            OptRepr::Flag(p) => {
                let payload_gt = repr.payload_go_type()?;
                self.register_go_type(&payload_gt);
                let unbox_v = a.text(a.alloc_str(&val_unbox_fn_expr(&payload_gt)));
                let callee =
                    a.alloc_str(&format!("flickrt.HashMapGetHashOptUnbox[{}]", p.go_type()));
                call(a, callee, [fb, v[0].doc, v[1].doc, v[2].doc, unbox_v])
            }
        };
        Some(Typed {
            code: Code::call(doc),
            ty: Some(GoType::Opt(repr)),
        })
    }

    fn emit_hashmap_has(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Typed<'a> {
        let m_ty = Self::last_arg_ty(args, piped_expr);
        let (k_go, v_go) = self.hashmap_kv_types(m_ty).unwrap_or((None, None));
        let k_go = k_go.or_else(|| {
            args.first()
                .and_then(|(x, _)| self.go_type_of(x.ty.as_deref()))
        });
        let kind = classify_hash_key(k_go.as_ref());
        let k_want = key_want_for(&kind);
        if let Some(ref kt) = k_want {
            self.register_go_type(kt);
        }
        let val_go = map_val_go_type(v_go.as_ref());
        let v_ty = self.go_type_name(val_go.as_ref());
        let v = self.eval_list_args(args, piped, &[k_want, None]);
        let fb = self.context();
        let a = self.a;
        let doc = match kind {
            HashKeyKind::Int => {
                let callee = a.alloc_str(&format!("flickrt.HashMapHasInt[{v_ty}]"));
                call(a, callee, [fb, v[0].doc, v[1].doc])
            }
            HashKeyKind::String => {
                let callee = a.alloc_str(&format!("flickrt.HashMapHasString[{v_ty}]"));
                call(a, callee, [fb, v[0].doc, v[1].doc])
            }
            HashKeyKind::Comparable(kt) => {
                let k_ty = kt.go_type();
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&kt)));
                let callee = a.alloc_str(&format!("flickrt.HashMapHasComparable[{k_ty}, {v_ty}]"));
                call(a, callee, [fb, v[0].doc, v[1].doc, box_k])
            }
            HashKeyKind::Dynamic => call(a, "flickrt.HashMapHasBool", [fb, v[0].doc, v[1].doc]),
        };
        Typed {
            code: Code::call(doc),
            ty: Some(GoType::Scalar(Native::Bool)),
        }
    }

    fn emit_hashmap_has_hash(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Typed<'a> {
        let v = self.eval_list_args(
            args,
            piped,
            &[None, Some(GoType::Scalar(Native::Int)), None],
        );
        let fb = self.context();
        Typed {
            code: Code::call(call(
                self.a,
                "flickrt.HashMapHasHashBool",
                [fb, v[0].doc, v[1].doc, v[2].doc],
            )),
            ty: Some(GoType::Scalar(Native::Bool)),
        }
    }
}

pub(super) fn key_want_for(kind: &HashKeyKind) -> Option<GoType> {
    match kind {
        HashKeyKind::Int => Some(GoType::Scalar(Native::Int)),
        HashKeyKind::String => Some(GoType::Scalar(Native::String)),
        HashKeyKind::Comparable(kt) => Some(kt.clone()),
        HashKeyKind::Dynamic => None,
    }
}

pub(super) fn hash_op_arity(from: &str, export: &str) -> Option<usize> {
    match (from, export) {
        (
            "flick:rt",
            "hashMapGet" | "hashMapRemove" | "hashSetInsert" | "hashSetRemove" | "hashSetMember"
            | "hashSetFromList",
        )
        | ("flick:HashMap", "flickHas" | "flickFromList" | "flickSetMany" | "flickRemoveMany") => {
            Some(2)
        }
        ("flick:rt", "hashMapInsert")
        | ("flick:HashMap", "flickGetHash" | "flickHasHash" | "flickModify" | "flickReduce") => {
            Some(3)
        }
        _ => None,
    }
}

fn all_call_stages_pure(mut e: &Expr) -> bool {
    if let ExprKind::App {
        func,
        arg_first: true,
        stage,
        ..
    } = &e.kind
    {
        if *stage != Stage::Pure {
            return false;
        }
        e = func;
    }
    while let ExprKind::App {
        func,
        arg_first: false,
        stage,
        ..
    } = &e.kind
    {
        if *stage != Stage::Pure {
            return false;
        }
        e = func;
    }
    true
}

fn call_args_1_2(e: &Expr) -> Option<(&Expr, &Expr)> {
    let mut head = e;
    let mut piped = None;
    if let ExprKind::App {
        func,
        arg,
        arg_first: true,
        ..
    } = &e.kind
    {
        piped = Some(arg.as_ref());
        head = func;
    }
    let (_, spine) = head.spine();
    let f = spine.get(1)?.0;
    let m = piped.or_else(|| spine.get(2).map(|(x, _)| *x))?;
    Some((f, m))
}
