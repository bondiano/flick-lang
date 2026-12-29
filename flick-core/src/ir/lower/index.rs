//! Lowering tight indexing (`xs[i]`, `map[k]`) and mutable index assignment
//! (`arr[i] = v`, `arr[i] op= v`) without introducing new backend opcodes.

use super::Lower;
use super::types::lang_bare;
use crate::ir::{Expr, ExprKind, Lit, Pat, Stage, Stmt};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang::{self, Lang};
use crate::types::{IndexWorker, Range};

fn fun_ty(
    param: Option<&flick_ir::TypeRef>,
    stage: Stage,
    result: Option<&flick_ir::TypeRef>,
) -> Option<flick_ir::TypeRef> {
    Some(flick_ir::TypeRef::new(flick_ir::IrType::Fun {
        param: param?.clone(),
        stage,
        result: result?.clone(),
    }))
}

fn app_expr(
    func: Expr,
    arg: Expr,
    stage: Stage,
    span: Span,
    ty: Option<flick_ir::TypeRef>,
) -> Expr {
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage,
            arg_first: false,
        },
        span,
        ty,
    )
}

impl Lower<'_> {
    /// Lowers `container[index]` to a built-in pure/local fast path or an
    /// `Index.index_get` dictionary call, preserving left-to-right evaluation.
    pub(super) fn index_expr(&mut self, node: &Node) -> Expr {
        let span = self.span(node);
        let key = node.range();
        let mut children = node.nodes();
        let (Some(container_node), Some(index_node)) = (children.next(), children.next()) else {
            return Expr::new(ExprKind::Lit(Lit::Unit), span);
        };
        let container = self.expr(container_node);
        let index = self.expr(index_node);
        let result_ty = self.ir_type(key);

        match self.typing.builtin_index.get(&key).copied() {
            Some(IndexWorker::ListGet) => {
                // `Instances.item_at : Int -> List a -> Option a`: bind container first
                // so left-to-right evaluation order (`container` before `index`) holds.
                let list_ty = container.ty.clone();
                let idx_ty = index.ty.clone();
                let xs_name = self.hidden("$xs");
                let xs_bt = list_ty
                    .clone()
                    .map_or_default(|t| vec![(xs_name.clone(), t)]);
                let bind_xs = Stmt::let_typed(Pat::Bind(xs_name.clone()), xs_bt, container);
                let item_at = lang::item(Lang::ListItemAt);
                let inner_ty = fun_ty(list_ty.as_ref(), Stage::Pure, result_ty.as_ref());
                let fn_ty = fun_ty(idx_ty.as_ref(), Stage::Pure, inner_ty.as_ref());
                let global = Expr::with_ty(
                    ExprKind::Global {
                        module: item_at.module.clone(),
                        name: item_at.name.clone(),
                        type_args: self.ir_type_args(key),
                    },
                    span,
                    fn_ty,
                );
                let step1 = app_expr(global, index, Stage::Pure, span, inner_ty);
                let xs_ref = Expr::with_ty(ExprKind::Local(xs_name), span, list_ty);
                let step2 = app_expr(step1, xs_ref, Stage::Pure, span, result_ty.clone());
                Expr::with_ty(
                    ExprKind::Block(vec![bind_xs], Box::new(step2)),
                    span,
                    result_ty,
                )
            }
            Some(IndexWorker::LocalArrayGet) => {
                let arr_ty = container.ty.clone();
                let idx_ty = index.ty.clone();
                let get_opt = lang::item(Lang::LocalArrayGetOption);
                let inner_ty = fun_ty(idx_ty.as_ref(), Stage::Sync, result_ty.as_ref());
                let fn_ty = fun_ty(arr_ty.as_ref(), Stage::Pure, inner_ty.as_ref());
                let global = Expr::with_ty(
                    ExprKind::Global {
                        module: get_opt.module.clone(),
                        name: get_opt.name.clone(),
                        type_args: self.ir_type_args(key),
                    },
                    span,
                    fn_ty,
                );
                let step1 = app_expr(global, container, Stage::Pure, span, inner_ty);
                app_expr(step1, index, Stage::Sync, span, result_ty)
            }
            Some(IndexWorker::Proven(op)) => {
                self.proven_index_call(key, op, container, index, span, result_ty)
            }
            _ => {
                let c_ty = container.ty.clone();
                let k_ty = index.ty.clone();
                let inner_ty = fun_ty(k_ty.as_ref(), Stage::Runtime, result_ty.as_ref());
                let fn_ty = fun_ty(c_ty.as_ref(), Stage::Pure, inner_ty.as_ref());
                let mut method = self.prelude_method(key, Lang::IndexGet);
                method.ty = fn_ty;
                let step1 = app_expr(method, container, Stage::Pure, span, inner_ty);
                let call = app_expr(step1, index, Stage::Runtime, span, result_ty);
                self.within(key, call)
            }
        }
    }

    /// Lowers `container[index] = value` and `container[index] op= value`.
    /// For compound assignment, evaluates `container` and `index` once left to
    /// right, reads the slot (bounds-checked), evaluates `rhs`, computes `op`,
    /// then stores the result.
    pub(super) fn assign_index(
        &mut self,
        node: &Node,
        target: &Node,
        value_node: Option<&Node>,
        compound: Option<K>,
    ) -> Stmt {
        let span = self.span(node);
        let key = node.range();
        let target_key = target.range();
        let mut children = target.nodes();
        let (Some(container_node), Some(index_node)) = (children.next(), children.next()) else {
            return Stmt::Expr(Expr::new(ExprKind::Lit(Lit::Unit), span));
        };
        let container = self.expr(container_node);
        let index = self.expr(index_node);
        let unit_ty = lang_bare(Lang::Unit);
        let use_local_array = matches!(
            self.typing.builtin_index.get(&target_key),
            Some(IndexWorker::LocalArrayMut)
        );

        let Some(base_op) = compound else {
            let value = value_node.map_or_else(
                || Expr::with_ty(ExprKind::Lit(Lit::Unit), span, unit_ty.clone()),
                |v| self.expr(v),
            );
            let call = if use_local_array {
                self.local_array_set_call(target_key, container, index, value, span, unit_ty)
            } else {
                self.index_mut_set_call(target_key, container, index, value, span, unit_ty)
            };
            return Stmt::Expr(self.within(key, call));
        };

        let c_ty = container.ty.clone();
        let k_ty = index.ty.clone();
        let op_ty = self.ir_type(target_key);

        let arr_name = self.hidden("$arr");
        let arr_bt = c_ty.clone().map_or_default(|t| vec![(arr_name.clone(), t)]);
        let bind_arr = Stmt::let_typed(Pat::Bind(arr_name.clone()), arr_bt, container);

        let idx_name = self.hidden("$idx");
        let idx_bt = k_ty.clone().map_or_default(|t| vec![(idx_name.clone(), t)]);
        let bind_idx = Stmt::let_typed(Pat::Bind(idx_name.clone()), idx_bt, index);

        let load_arr = Expr::with_ty(ExprKind::Local(arr_name.clone()), span, c_ty.clone());
        let load_idx = Expr::with_ty(ExprKind::Local(idx_name.clone()), span, k_ty.clone());
        let load = if use_local_array {
            self.local_array_get_call(target_key, load_arr, load_idx, span, op_ty.clone())
        } else {
            self.index_mut_read_call(target_key, load_arr, load_idx, span, op_ty.clone())
        };
        let old_name = self.hidden("$old");
        let old_bt = op_ty
            .clone()
            .map_or_default(|t| vec![(old_name.clone(), t)]);
        let bind_old = Stmt::let_typed(Pat::Bind(old_name.clone()), old_bt, load);

        let rhs = value_node.map_or_else(
            || Expr::with_ty(ExprKind::Lit(Lit::Unit), span, unit_ty.clone()),
            |v| self.expr(v),
        );
        let op_ty = op_ty.or_else(|| rhs.ty.clone());
        let lhs = Expr::with_ty(ExprKind::Local(old_name), span, op_ty.clone());
        let combined = self.compound_binary(key, base_op, lhs, rhs, op_ty, span);

        let store_arr = Expr::with_ty(ExprKind::Local(arr_name), span, c_ty);
        let store_idx = Expr::with_ty(ExprKind::Local(idx_name), span, k_ty);
        let store = if use_local_array {
            self.local_array_set_call(
                target_key,
                store_arr,
                store_idx,
                combined,
                span,
                unit_ty.clone(),
            )
        } else {
            self.index_mut_set_call(
                target_key,
                store_arr,
                store_idx,
                combined,
                span,
                unit_ty.clone(),
            )
        };
        let store = self.within(key, store);
        let block = Expr::with_ty(
            ExprKind::Block(vec![bind_arr, bind_idx, bind_old], Box::new(store)),
            span,
            unit_ty,
        );
        Stmt::Expr(block)
    }

    fn local_array_get_call(
        &self,
        key: Range,
        arr: Expr,
        idx: Expr,
        span: Span,
        elem_ty: Option<flick_ir::TypeRef>,
    ) -> Expr {
        let arr_ty = arr.ty.clone();
        let idx_ty = idx.ty.clone();
        let get_fn = lang::item(Lang::LocalArrayGet);
        let inner_ty = fun_ty(idx_ty.as_ref(), Stage::Runtime, elem_ty.as_ref());
        let fn_ty = fun_ty(arr_ty.as_ref(), Stage::Pure, inner_ty.as_ref());
        let global = Expr::with_ty(
            ExprKind::Global {
                module: get_fn.module.clone(),
                name: get_fn.name.clone(),
                type_args: self.ir_type_args(key),
            },
            span,
            fn_ty,
        );
        let step1 = app_expr(global, arr, Stage::Pure, span, inner_ty);
        app_expr(step1, idx, Stage::Runtime, span, elem_ty)
    }

    fn proven_index_call(
        &mut self,
        key: Range,
        op: Lang,
        container: Expr,
        index: Expr,
        span: Span,
        result_ty: Option<flick_ir::TypeRef>,
    ) -> Expr {
        let item = lang::item(op);
        let c_ty = container.ty.clone();
        let idx_ty = index.ty.clone();
        let inner_ty = fun_ty(c_ty.as_ref(), Stage::Pure, result_ty.as_ref());
        let fn_ty = fun_ty(idx_ty.as_ref(), Stage::Pure, inner_ty.as_ref());
        let global = Expr::with_ty(
            ExprKind::Global {
                module: item.module.clone(),
                name: item.name.clone(),
                type_args: self.ir_type_args(key),
            },
            span,
            fn_ty,
        );
        if matches!(container.kind, ExprKind::Local(_)) {
            let step1 = app_expr(global, index, Stage::Pure, span, inner_ty);
            app_expr(step1, container, Stage::Pure, span, result_ty)
        } else {
            // Preserve left-to-right evaluation (`container` before `index`).
            let xs_name = self.hidden("$xs");
            let xs_bt = c_ty.clone().map_or_default(|t| vec![(xs_name.clone(), t)]);
            let bind_xs = Stmt::let_typed(Pat::Bind(xs_name.clone()), xs_bt, container);
            let step1 = app_expr(global, index, Stage::Pure, span, inner_ty);
            let xs_ref = Expr::with_ty(ExprKind::Local(xs_name), span, c_ty);
            let step2 = app_expr(step1, xs_ref, Stage::Pure, span, result_ty.clone());
            Expr::with_ty(
                ExprKind::Block(vec![bind_xs], Box::new(step2)),
                span,
                result_ty,
            )
        }
    }

    fn local_array_set_call(
        &self,
        key: Range,
        arr: Expr,
        idx: Expr,
        val: Expr,
        span: Span,
        unit_ty: Option<flick_ir::TypeRef>,
    ) -> Expr {
        let arr_ty = arr.ty.clone();
        let idx_ty = idx.ty.clone();
        let val_ty = val.ty.clone();
        let set_fn = lang::item(Lang::LocalArraySet);
        let s3 = fun_ty(val_ty.as_ref(), Stage::Runtime, unit_ty.as_ref());
        let s2 = fun_ty(idx_ty.as_ref(), Stage::Pure, s3.as_ref());
        let s1 = fun_ty(arr_ty.as_ref(), Stage::Pure, s2.as_ref());
        let global = Expr::with_ty(
            ExprKind::Global {
                module: set_fn.module.clone(),
                name: set_fn.name.clone(),
                type_args: self.ir_type_args(key),
            },
            span,
            s1,
        );
        let step1 = app_expr(global, arr, Stage::Pure, span, s2);
        let step2 = app_expr(step1, idx, Stage::Pure, span, s3);
        app_expr(step2, val, Stage::Runtime, span, unit_ty)
    }

    fn index_mut_read_call(
        &self,
        key: Range,
        container: Expr,
        idx: Expr,
        span: Span,
        elem_ty: Option<flick_ir::TypeRef>,
    ) -> Expr {
        let c_ty = container.ty.clone();
        let k_ty = idx.ty.clone();
        let inner_ty = fun_ty(k_ty.as_ref(), Stage::Runtime, elem_ty.as_ref());
        let fn_ty = fun_ty(c_ty.as_ref(), Stage::Pure, inner_ty.as_ref());
        let name = lang::item(Lang::IndexReadSlot).name.clone();
        let dict = self.dictionaries(key).remove(0);
        let method = Expr::with_ty(
            ExprKind::Method {
                dict,
                name,
                type_args: Vec::new(),
            },
            span,
            fn_ty,
        );
        let step1 = app_expr(method, container, Stage::Pure, span, inner_ty);
        app_expr(step1, idx, Stage::Runtime, span, elem_ty)
    }

    fn index_mut_set_call(
        &self,
        key: Range,
        container: Expr,
        idx: Expr,
        val: Expr,
        span: Span,
        unit_ty: Option<flick_ir::TypeRef>,
    ) -> Expr {
        let c_ty = container.ty.clone();
        let k_ty = idx.ty.clone();
        let v_ty = val.ty.clone();
        let s3 = fun_ty(v_ty.as_ref(), Stage::Runtime, unit_ty.as_ref());
        let s2 = fun_ty(k_ty.as_ref(), Stage::Pure, s3.as_ref());
        let s1 = fun_ty(c_ty.as_ref(), Stage::Pure, s2.as_ref());
        let name = lang::item(Lang::IndexSet).name.clone();
        let dict = self.dictionaries(key).remove(0);
        let method = Expr::with_ty(
            ExprKind::Method {
                dict,
                name,
                type_args: Vec::new(),
            },
            span,
            s1,
        );
        let step1 = app_expr(method, container, Stage::Pure, span, s2);
        let step2 = app_expr(step1, idx, Stage::Pure, span, s3);
        app_expr(step2, val, Stage::Runtime, span, unit_ty)
    }
}
