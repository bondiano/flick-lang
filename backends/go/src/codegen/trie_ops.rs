//! Typed Go lowering for `"flick:rt"` `Trie` lookup, mutation, bulk, and
//! prefix operations (`get`, `has`, `size`, `is_empty`, `insert`, `remove`,
//! `insert_many`, `from_list`, `remove_many`, `keys`, `keys_with_prefix`, and
//! `longest_prefix_of`). Callback ops (`modify`, `reduce`, `map`, `filter`)
//! live in `trie_ops_cb.rs`.

use flick_ir::{Binding as IrBinding, Expr, ExprKind, IrType, ItemKind, Stage};

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, OptPayload, OptRepr, Typed, unfold_head};
use super::hash_spec::{map_val_go_type, val_unbox_fn_expr};
use super::layout::{Code, call};
use super::list_cb_emit::cb_is_pure;
use super::slot_ops::tuple_slot_box_expr;

pub(super) fn trie_val_go_type(v: Option<&GoType>) -> Option<GoType> {
    map_val_go_type(v)
}

impl<'a> Gen<'a> {
    pub(super) fn builtin_trie_foreign(
        &self,
        module: &str,
        name: &str,
        depth: usize,
    ) -> Option<&'a str> {
        if depth > 3 || module != "Trie" || self.input.own_module(module).is_some() {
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
                        && from == "flick:rt"
                        && export.starts_with("trie")
                    {
                        return Some(export.as_str());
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
                        return self.builtin_trie_foreign(m2, n2, depth + 1);
                    }
                    return None;
                }
                _ => {}
            }
        }
        None
    }

    /// Extracts element Go type `v` from `Trie v`.
    pub(super) fn trie_val_type(&self, ty: Option<&IrType>) -> Option<GoType> {
        let decls = self.decls?;
        let unfolded = unfold_head(decls, ty?).ok()?;
        let IrType::Named { args, .. } = unfolded.as_ref() else {
            return None;
        };
        if args.len() != 1 {
            return None;
        }
        self.go_type_of(Some(&args[0]))
    }

    pub(super) fn trie_piped_arg_want(
        &self,
        head: &Expr,
        total_args: usize,
        piped_arg: &Expr,
    ) -> Option<GoType> {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        let export = self.builtin_trie_foreign(module, name, 0)?;
        if trie_op_arity(export)? != total_args {
            return None;
        }
        if matches!(export, "trieFromList") {
            return self
                .predict_go_type(piped_arg, &[])
                .or_else(|| self.go_type_of(piped_arg.ty.as_deref()))
                .filter(|gt| matches!(gt, GoType::List(_)));
        }
        None
    }

    pub(super) fn trie_call_result_ty(
        &self,
        e: &Expr,
        head: &Expr,
        total_args: usize,
    ) -> Option<GoType> {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        let export = self.builtin_trie_foreign(module, name, 0)?;
        if trie_op_arity(export)? != total_args || !trie_stages_pure(e) {
            return None;
        }
        match export {
            "trieGet" => self.opt_repr_of(e.ty.as_deref()).map(GoType::Opt),
            "trieHas" | "trieIsEmpty" => Some(GoType::Scalar(Native::Bool)),
            "trieSize" => Some(GoType::Scalar(Native::Int)),
            "trieKeys" | "trieKeysWithPrefix" => {
                Some(GoType::List(Box::new(GoType::Scalar(Native::String))))
            }
            "trieLongestPrefixOf" => {
                let repr = self.opt_repr_of(e.ty.as_deref())?;
                if matches!(repr, OptRepr::Flag(OptPayload::Tuple(ref ts)) if ts.fields.len() == 2)
                {
                    Some(GoType::Opt(repr))
                } else {
                    None
                }
            }
            "trieReduce" => {
                let f_expr = trie_call_arg(e, 1)?;
                if !cb_is_pure(f_expr, 3) {
                    return None;
                }
                self.go_type_of(e.ty.as_deref())
            }
            _ => None,
        }
    }

    pub(super) fn try_typed_trie_call(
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
        let export = self.builtin_trie_foreign(module, name, 0)?;
        if trie_op_arity(export)? != args.len() + usize::from(piped.is_some()) {
            return None;
        }
        match export {
            "trieGet" => self.emit_trie_get(e, args, piped),
            "trieHas" => Some(self.emit_trie_has(args, piped)),
            "trieSize" => Some(self.emit_trie_size(args, piped)),
            "trieIsEmpty" => Some(self.emit_trie_is_empty(args, piped)),
            "trieInsert" => self.emit_trie_insert(e, args, piped, piped_expr),
            "trieRemove" => self.emit_trie_remove(e, args, piped, piped_expr),
            "trieModify" => self.emit_trie_modify(e, args, piped, piped_expr),
            "trieRemoveMany" => Some(self.emit_trie_remove_many(e, args, piped, piped_expr)),
            "trieInsertMany" => self.emit_trie_insert_many(e, args, piped, piped_expr),
            "trieFromList" => self.emit_trie_from_list(e, args, piped),
            "trieKeys" => Some(self.emit_trie_keys(args, piped)),
            "trieKeysWithPrefix" => Some(self.emit_trie_keys_with_prefix(args, piped)),
            "trieLongestPrefixOf" => self.emit_trie_longest_prefix(e, args, piped, piped_expr),
            "trieReduce" => self.emit_trie_reduce(e, args, piped, piped_expr),
            "trieMap" => self.emit_trie_map(e, args, piped, piped_expr),
            "trieFilter" => self.emit_trie_filter(e, args, piped, piped_expr),
            _ => None,
        }
    }

    fn emit_trie_get(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let repr = self.opt_repr_of(e.ty.as_deref())?;
        repr.visit_go_types(&mut |gt| self.register_go_type(gt));
        let v = self.eval_list_args(args, piped, &[Some(GoType::Scalar(Native::String)), None]);
        let a = self.a;
        let doc = match &repr {
            OptRepr::BoolSentinel => call(a, "flickrt.TrieGetBool", [v[0].doc, v[1].doc]),
            OptRepr::RefSentinel => call(a, "flickrt.TrieGetRef", [v[0].doc, v[1].doc]),
            OptRepr::Flag(payload) => match payload {
                OptPayload::Int
                | OptPayload::Float
                | OptPayload::String
                | OptPayload::BigInt
                | OptPayload::Value => {
                    let v_ty = a.alloc_str(&payload.go_type());
                    let callee = a.alloc_str(&format!("flickrt.TrieGetTyped[{v_ty}]"));
                    call(a, callee, [v[0].doc, v[1].doc])
                }
                _ => {
                    let pay_gt = repr.payload_go_type()?;
                    self.register_go_type(&pay_gt);
                    let v_ty = pay_gt.go_type();
                    let unbox = a.text(a.alloc_str(&val_unbox_fn_expr(&pay_gt)));
                    let callee = a.alloc_str(&format!("flickrt.TrieGetUnbox[{v_ty}]"));
                    call(a, callee, [v[0].doc, v[1].doc, unbox])
                }
            },
        };
        Some(Typed {
            code: Code::call(doc),
            ty: Some(GoType::Opt(repr)),
        })
    }

    fn emit_trie_has(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Typed<'a> {
        let v = self.eval_list_args(args, piped, &[Some(GoType::Scalar(Native::String)), None]);
        Typed {
            code: Code::call(call(self.a, "flickrt.TrieHas", [v[0].doc, v[1].doc])),
            ty: Some(GoType::Scalar(Native::Bool)),
        }
    }

    fn emit_trie_size(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Typed<'a> {
        let v = self.eval_list_args(args, piped, &[None]);
        Typed {
            code: Code::call(call(self.a, "flickrt.TrieSize", [v[0].doc])),
            ty: Some(GoType::Scalar(Native::Int)),
        }
    }

    fn emit_trie_is_empty(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Typed<'a> {
        let v = self.eval_list_args(args, piped, &[None]);
        Typed {
            code: Code::call(call(self.a, "flickrt.TrieIsEmpty", [v[0].doc])),
            ty: Some(GoType::Scalar(Native::Bool)),
        }
    }

    fn emit_trie_insert(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let v_go = trie_val_go_type(
            self.trie_val_type(e.ty.as_deref())
                .or_else(|| self.trie_val_type(Self::last_arg_ty(args, piped_expr)))
                .as_ref(),
        )?;
        let v_ty = v_go.go_type();
        let v = self.eval_list_args(
            args,
            piped,
            &[Some(GoType::Scalar(Native::String)), Some(v_go), None],
        );
        let callee = self
            .a
            .alloc_str(&format!("flickrt.TrieInsertTyped[{v_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [v[0].doc, v[1].doc, v[2].doc])),
            ty: None,
        })
    }

    fn emit_trie_remove(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let v_go = trie_val_go_type(
            self.trie_val_type(e.ty.as_deref())
                .or_else(|| self.trie_val_type(Self::last_arg_ty(args, piped_expr)))
                .as_ref(),
        )?;
        let v_ty = v_go.go_type();
        let v = self.eval_list_args(args, piped, &[Some(GoType::Scalar(Native::String)), None]);
        let callee = self
            .a
            .alloc_str(&format!("flickrt.TrieRemoveTyped[{v_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [v[0].doc, v[1].doc])),
            ty: None,
        })
    }

    fn emit_trie_remove_many(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Typed<'a> {
        let keys_gt = GoType::List(Box::new(GoType::Scalar(Native::String)));
        let v_go = trie_val_go_type(
            self.trie_val_type(e.ty.as_deref())
                .or_else(|| self.trie_val_type(Self::last_arg_ty(args, piped_expr)))
                .as_ref(),
        );
        let v_ty = self.go_type_name(v_go.as_ref());
        let v = self.eval_list_args(args, piped, &[Some(keys_gt), None]);
        let callee = self
            .a
            .alloc_str(&format!("flickrt.TrieRemoveManySlice[{v_ty}]"));
        Typed {
            code: Code::call(call(self.a, callee, [v[0].doc, v[1].doc])),
            ty: None,
        }
    }

    fn emit_trie_insert_many(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let pairs_expr = args.first()?.0;
        let GoType::List(pair_gt) = self
            .predict_go_type(pairs_expr, &[])
            .or_else(|| self.go_type_of(pairs_expr.ty.as_deref()))?
        else {
            return None;
        };
        let GoType::Tuple(ts) = pair_gt.as_ref() else {
            return None;
        };
        if ts.fields.len() != 2 || ts.field_go_type(0) != Some(GoType::Scalar(Native::String)) {
            return None;
        }
        let v_go = trie_val_go_type(
            self.trie_val_type(e.ty.as_deref())
                .or_else(|| self.trie_val_type(Self::last_arg_ty(args, piped_expr)))
                .as_ref(),
        );
        if ts.field_go_type(1) != v_go && v_go.is_some() {
            return None;
        }
        self.register_go_type(&pair_gt);
        let p_ty = pair_gt.go_type();
        let v_ty = self.go_type_name(v_go.as_ref());
        let v_expr = if v_go.is_some() {
            "p.f1".to_owned()
        } else {
            tuple_slot_box_expr("p.f1", &ts.fields[1])
        };
        let list_gt = GoType::List(pair_gt);
        let v = self.eval_list_args(args, piped, &[Some(list_gt), None]);
        let unpack = self.a.text(self.a.alloc_str(&format!(
            "func(p {p_ty}) (string, {v_ty}) {{ return p.f0, {v_expr} }}"
        )));
        let callee = self
            .a
            .alloc_str(&format!("flickrt.TrieInsertManySlice[{p_ty}, {v_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [v[0].doc, v[1].doc, unpack])),
            ty: None,
        })
    }

    fn emit_trie_from_list(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let list_gt = if let Some((pv, _)) = piped {
            pv.ty.clone()?
        } else {
            let pairs_expr = args.first()?.0;
            self.predict_go_type(pairs_expr, &[])
                .or_else(|| self.go_type_of(pairs_expr.ty.as_deref()))?
        };
        let GoType::List(pair_gt) = list_gt.clone() else {
            return None;
        };
        let GoType::Tuple(ts) = pair_gt.as_ref() else {
            return None;
        };
        if ts.fields.len() != 2 || ts.field_go_type(0) != Some(GoType::Scalar(Native::String)) {
            return None;
        }
        let v_go = trie_val_go_type(self.trie_val_type(e.ty.as_deref()).as_ref());
        if ts.field_go_type(1) != v_go && v_go.is_some() {
            return None;
        }
        self.register_go_type(&pair_gt);
        let p_ty = pair_gt.go_type();
        let v_ty = self.go_type_name(v_go.as_ref());
        let v = self.eval_list_args(args, piped, &[Some(list_gt)]);
        let v_expr = if v_go.is_some() {
            "p.f1".to_owned()
        } else {
            tuple_slot_box_expr("p.f1", &ts.fields[1])
        };
        let unpack = self.a.text(self.a.alloc_str(&format!(
            "func(p {p_ty}) (string, {v_ty}) {{ return p.f0, {v_expr} }}"
        )));
        let callee = self
            .a
            .alloc_str(&format!("flickrt.TrieFromListSlice[{p_ty}, {v_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [v[0].doc, unpack])),
            ty: None,
        })
    }

    fn emit_trie_keys(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Typed<'a> {
        let v = self.eval_list_args(args, piped, &[None]);
        Typed {
            code: Code::call(call(self.a, "flickrt.TrieKeysSlice", [v[0].doc])),
            ty: Some(GoType::List(Box::new(GoType::Scalar(Native::String)))),
        }
    }

    fn emit_trie_keys_with_prefix(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Typed<'a> {
        let v = self.eval_list_args(args, piped, &[Some(GoType::Scalar(Native::String)), None]);
        Typed {
            code: Code::call(call(
                self.a,
                "flickrt.TrieKeysWithPrefixSlice",
                [v[0].doc, v[1].doc],
            )),
            ty: Some(GoType::List(Box::new(GoType::Scalar(Native::String)))),
        }
    }

    fn emit_trie_longest_prefix(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let repr = self.opt_repr_of(e.ty.as_deref())?;
        let OptRepr::Flag(OptPayload::Tuple(ref ts)) = repr else {
            return None;
        };
        if ts.fields.len() != 2 || ts.field_go_type(0) != Some(GoType::Scalar(Native::String)) {
            return None;
        }
        repr.visit_go_types(&mut |gt| self.register_go_type(gt));
        let tup_ty = ts.go_type();
        let val_gt = ts.field_go_type(1);
        let stored_v = trie_val_go_type(
            self.trie_val_type(Self::last_arg_ty(args, piped_expr))
                .or_else(|| val_gt.clone())
                .as_ref(),
        );
        if stored_v != val_gt && val_gt.is_some() {
            return None;
        }
        let v_ty = self.go_type_name(val_gt.as_ref());
        let unbox = match &val_gt {
            Some(gt) => self.a.text(self.a.alloc_str(&val_unbox_fn_expr(gt))),
            None => self.a.text("nil"),
        };
        let pack = self.a.text(self.a.alloc_str(&format!(
            "func(k string, v {v_ty}) {tup_ty} {{ return {tup_ty}{{f0: k, f1: v}} }}"
        )));
        let v = self.eval_list_args(args, piped, &[Some(GoType::Scalar(Native::String)), None]);
        let callee = self.a.alloc_str(&format!(
            "flickrt.TrieLongestPrefixOfTyped[{tup_ty}, {v_ty}]"
        ));
        Some(Typed {
            code: Code::call(call(self.a, callee, [v[0].doc, v[1].doc, pack, unbox])),
            ty: Some(GoType::Opt(repr)),
        })
    }
}

fn trie_op_arity(export: &str) -> Option<usize> {
    match export {
        "trieSize" | "trieIsEmpty" | "trieKeys" | "trieFromList" => Some(1),
        "trieGet"
        | "trieHas"
        | "trieRemove"
        | "trieRemoveMany"
        | "trieInsertMany"
        | "trieKeysWithPrefix"
        | "trieLongestPrefixOf"
        | "trieMap"
        | "trieFilter" => Some(2),
        "trieInsert" | "trieModify" | "trieReduce" => Some(3),
        _ => None,
    }
}

fn trie_stages_pure(mut e: &Expr) -> bool {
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

fn trie_call_arg(e: &Expr, idx: usize) -> Option<&Expr> {
    let head = match &e.kind {
        ExprKind::App {
            func,
            arg_first: true,
            ..
        } => func.as_ref(),
        _ => e,
    };
    head.spine().1.get(idx).map(|(x, _)| *x)
}
