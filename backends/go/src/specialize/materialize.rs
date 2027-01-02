//! Materializes `#743` [`SpecializedProgram`] items into `own` and `builtins`
//! [`flick_ir::Module`]s for Go emission.

use std::collections::BTreeMap;

use flick_backend_support::Known;
use flick_backend_support::specialize::{
    DefMode, SpecDict, SpecExpr, SpecExprKind, SpecializedDef, StreamSymbolIndex, SymbolId,
};
use flick_ir::{Expr, ExprKind, Item, ItemKind, Module, RecordField, Span, TypeRef};

use crate::codegen::{
    DerivedInstances, TypeDecls, is_native_derived_eq_ord_hash, is_scalar_method_head,
};

use super::parts::{
    binder_reps_to_types, spec_dict_to_ir, spec_expr_kind_tail, spec_pat_to_ir,
    unwrap_eta_box_lambda,
};

pub(super) struct SymbolMap<'a> {
    pub(super) index: &'a StreamSymbolIndex,
    pub(super) lang: &'a Known<'a>,
    pub(super) decls: &'a TypeDecls<'a>,
    pub(super) derived: &'a DerivedInstances,
}

impl SymbolMap<'_> {
    pub(super) fn resolve_def(&self, sym: &SymbolId) -> (String, String) {
        if let Some(pair) = self.index.defs.get(sym) {
            return pair.clone();
        }
        match sym.0.rsplit_once('.') {
            Some((m, n)) => (m.to_owned(), n.to_owned()),
            None => (String::new(), sym.0.clone()),
        }
    }

    pub(super) fn resolve_instance(
        &self,
        sym: &SymbolId,
        fallback_mod: &str,
        fallback_name: &str,
    ) -> (String, String) {
        self.index
            .instances
            .get(sym)
            .cloned()
            .unwrap_or_else(|| (fallback_mod.to_owned(), fallback_name.to_owned()))
    }

    pub(super) fn as_scalar_method(
        &self,
        sym: &SymbolId,
        span: Span,
        ty: Option<TypeRef>,
    ) -> Option<Expr> {
        let (dict, method, _) = self.index.direct_methods.get(sym)?;
        let probe = Expr {
            kind: ExprKind::Method {
                dict: dict.clone(),
                name: method.clone(),
                type_args: Vec::new(),
            },
            span,
            ty,
        };
        is_scalar_method_head(&probe, self.lang).then_some(probe)
    }

    fn as_derived_method_in_app(
        &self,
        sym: &SymbolId,
        arg_count: usize,
        span: Span,
        ty: Option<TypeRef>,
    ) -> Option<Expr> {
        let (dict, method, def_ty) = self.index.direct_methods.get(sym)?;
        let arity = match method.as_str() {
            "eq" | "compare" => 2,
            "hash" => 1,
            _ => return None,
        };
        if arg_count < arity {
            return None;
        }
        let check_ty = ty.as_deref().or(def_ty.as_deref());
        if !is_native_derived_eq_ord_hash(
            dict,
            method,
            check_ty,
            self.lang,
            self.decls,
            self.derived,
        ) {
            return None;
        }
        Some(Expr {
            kind: ExprKind::Method {
                dict: dict.clone(),
                name: method.clone(),
                type_args: Vec::new(),
            },
            span,
            ty,
        })
    }
}

pub(super) fn materialize_one_def(
    def: SpecializedDef,
    sym_map: &SymbolMap<'_>,
) -> Option<(String, String, Item)> {
    if !matches!(def.mode, DefMode::Specialized) {
        return None;
    }
    if sym_map
        .as_scalar_method(&def.symbol, def.span, def.ty.clone())
        .is_some()
    {
        return None;
    }
    let (target_mod, target_name) = sym_map.resolve_def(&def.symbol);
    let body = spec_expr_to_ir(&def.body, sym_map);
    drop(def.body);
    let new_item = Item {
        span: def.span,
        kind: ItemKind::Value {
            name: target_name.clone(),
            type_params: Vec::new(),
            dicts: def.runtime_dicts,
            dict_constraints: Vec::new(),
            ty: def.ty,
            inline: def.inline,
            optimize: def.optimize,
            body,
        },
    };
    Some((target_mod, target_name, new_item))
}

pub(super) fn apply_staged_to_split(
    own: &[&Module],
    builtins: &[&Module],
    staged: Vec<(String, String, Item)>,
) -> (Vec<Module>, Vec<Module>) {
    let mut own_out: Vec<Module> = own.iter().copied().cloned().collect();
    let mut builtins_out: Vec<Module> = builtins.iter().copied().cloned().collect();
    let own_idx: BTreeMap<String, usize> = own_out
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.clone(), i))
        .collect();
    let builtin_idx: BTreeMap<String, usize> = builtins_out
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.clone(), i))
        .collect();
    for (target_mod, target_name, new_item) in staged {
        if let Some(&i) = own_idx.get(&target_mod) {
            upsert_value_item(&mut own_out[i], &target_name, new_item);
        } else if let Some(&i) = builtin_idx.get(&target_mod) {
            upsert_value_item(&mut builtins_out[i], &target_name, new_item);
        }
    }
    (own_out, builtins_out)
}

pub(super) fn apply_staged_in_place(modules: &mut [Module], staged: Vec<(String, String, Item)>) {
    let mod_idx: BTreeMap<String, usize> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.clone(), i))
        .collect();
    for (target_mod, target_name, new_item) in staged {
        if let Some(&i) = mod_idx.get(&target_mod) {
            upsert_value_item(&mut modules[i], &target_name, new_item);
        }
    }
}

fn upsert_value_item(module: &mut Module, target_name: &str, new_item: Item) {
    if target_name.contains("$s_") || target_name.contains("$m_") {
        module.items.push(new_item);
        return;
    }
    if let Some(existing) = module
        .items
        .iter_mut()
        .find(|item| matches!(&item.kind, ItemKind::Value { name, .. } if name == target_name))
    {
        *existing = new_item;
    } else {
        module.items.push(new_item);
    }
}

fn wrap_dicts(
    base: Expr,
    dicts: &[SpecDict],
    sym_map: &SymbolMap<'_>,
    span: Span,
    ty: Option<TypeRef>,
) -> Expr {
    if dicts.is_empty() {
        return base;
    }
    let ir_dicts = dicts.iter().map(|d| spec_dict_to_ir(d, sym_map)).collect();
    Expr {
        kind: ExprKind::Dicts(Box::new(base), ir_dicts),
        span,
        ty,
    }
}

pub(super) fn spec_expr_to_ir(expr: &SpecExpr, sym_map: &SymbolMap<'_>) -> Expr {
    if let Some(inner) = unwrap_eta_box_lambda(expr) {
        return spec_expr_to_ir(inner, sym_map);
    }
    let span = expr.span;
    let ty = expr.ty.clone();
    match &expr.kind {
        SpecExprKind::Box {
            expr: inner,
            from_ty,
        } => {
            let mut e = spec_expr_to_ir(inner, sym_map);
            if e.ty.is_none() {
                e.ty = from_ty.clone().or(ty);
            }
            e
        }
        SpecExprKind::Unbox { expr: inner, to_ty } => {
            let mut e = spec_expr_to_ir(inner, sym_map);
            e.ty = Some(to_ty.clone());
            e
        }
        SpecExprKind::CallDirect { target, dicts } => {
            if dicts.is_empty()
                && let Some(method_expr) = sym_map.as_scalar_method(target, span, ty.clone())
            {
                return method_expr;
            }
            call_target_to_ir(target, dicts, sym_map, span, ty)
        }
        SpecExprKind::CallFallback { target, dicts } => {
            call_target_to_ir(target, dicts, sym_map, span, ty)
        }
        SpecExprKind::CallForeign {
            module,
            name,
            dicts,
            ..
        } => {
            let base = Expr {
                kind: ExprKind::Global {
                    module: module.clone(),
                    name: name.clone(),
                    type_args: Vec::new(),
                },
                span,
                ty: ty.clone(),
            };
            wrap_dicts(base, dicts, sym_map, span, ty)
        }
        SpecExprKind::Construct { ctor, dicts, .. } => {
            let base = Expr {
                kind: ExprKind::Con(ctor.clone()),
                span,
                ty: ty.clone(),
            };
            wrap_dicts(base, dicts, sym_map, span, ty)
        }
        SpecExprKind::Perform {
            effect,
            op,
            stages,
            dicts,
        } => {
            let base = Expr {
                kind: ExprKind::Perform {
                    effect: effect.clone(),
                    op: op.clone(),
                    stages: stages.clone(),
                },
                span,
                ty: ty.clone(),
            };
            wrap_dicts(base, dicts, sym_map, span, ty)
        }
        SpecExprKind::App { .. } => lower_app_to_ir(expr, sym_map),
        SpecExprKind::Binary(..) => lower_binary_to_ir(expr, sym_map),
        _ => Expr {
            kind: spec_expr_kind_rest(expr, sym_map),
            span,
            ty,
        },
    }
}

fn call_target_to_ir(
    target: &SymbolId,
    dicts: &[SpecDict],
    sym_map: &SymbolMap<'_>,
    span: Span,
    ty: Option<TypeRef>,
) -> Expr {
    let (module, name) = sym_map.resolve_def(target);
    let base = Expr {
        kind: ExprKind::Global {
            module,
            name,
            type_args: Vec::new(),
        },
        span,
        ty: ty.clone(),
    };
    wrap_dicts(base, dicts, sym_map, span, ty)
}

fn lower_app_to_ir(expr: &SpecExpr, sym_map: &SymbolMap<'_>) -> Expr {
    let mut spine = Vec::new();
    let mut cur = expr;
    while let SpecExprKind::App {
        func,
        arg,
        stage,
        arg_first,
    } = &cur.kind
    {
        spine.push((arg.as_ref(), *stage, *arg_first, cur.span, cur.ty.clone()));
        cur = func;
    }
    spine.reverse();

    let mut acc = if let SpecExprKind::CallDirect { target, dicts } = &cur.kind
        && dicts.is_empty()
        && let Some(derived_head) =
            sym_map.as_derived_method_in_app(target, spine.len(), cur.span, cur.ty.clone())
    {
        derived_head
    } else {
        spec_expr_to_ir(cur, sym_map)
    };

    for (arg, stage, arg_first, app_span, app_ty) in spine {
        acc = Expr {
            kind: ExprKind::App {
                func: Box::new(acc),
                arg: Box::new(spec_expr_to_ir(arg, sym_map)),
                stage,
                arg_first,
            },
            span: app_span,
            ty: app_ty,
        };
    }
    acc
}

fn lower_binary_to_ir(expr: &SpecExpr, sym_map: &SymbolMap<'_>) -> Expr {
    let mut spine = Vec::new();
    let mut cur = expr;
    while let SpecExprKind::Binary(op, lhs, rhs) = &cur.kind {
        spine.push((*op, rhs.as_ref(), cur.span, cur.ty.clone()));
        cur = lhs;
    }
    let mut acc = spec_expr_to_ir(cur, sym_map);
    for (op, rhs, bin_span, bin_ty) in spine.into_iter().rev() {
        acc = Expr {
            kind: ExprKind::Binary(op, Box::new(acc), Box::new(spec_expr_to_ir(rhs, sym_map))),
            span: bin_span,
            ty: bin_ty,
        };
    }
    acc
}

fn spec_expr_kind_rest(expr: &SpecExpr, sym_map: &SymbolMap<'_>) -> ExprKind {
    match &expr.kind {
        SpecExprKind::MethodCall { dict, name } => ExprKind::Method {
            dict: spec_dict_to_ir(dict, sym_map),
            name: name.clone(),
            type_args: Vec::new(),
        },
        SpecExprKind::FieldOffset {
            record,
            label,
            index,
            ..
        } => ExprKind::Field(
            Box::new(spec_expr_to_ir(record, sym_map)),
            RecordField {
                label: label.clone(),
                slot: Some(*index),
            },
        ),
        SpecExprKind::FieldByLabel { record, label } => ExprKind::Field(
            Box::new(spec_expr_to_ir(record, sym_map)),
            label.clone().into(),
        ),
        SpecExprKind::UpdateOffset { record, fields } => ExprKind::Update(
            Box::new(spec_expr_to_ir(record, sym_map)),
            fields
                .iter()
                .map(|(l, _, _, v)| (l.clone(), spec_expr_to_ir(v, sym_map)))
                .collect(),
        ),
        SpecExprKind::UpdateByLabel { record, fields } => ExprKind::Update(
            Box::new(spec_expr_to_ir(record, sym_map)),
            fields
                .iter()
                .map(|(l, v)| (l.clone(), spec_expr_to_ir(v, sym_map)))
                .collect(),
        ),
        SpecExprKind::RecordOverlay(l, r) => ExprKind::RecordOverlay(
            Box::new(spec_expr_to_ir(l, sym_map)),
            Box::new(spec_expr_to_ir(r, sym_map)),
        ),
        SpecExprKind::Lit(lit) => ExprKind::Lit(lit.clone()),
        SpecExprKind::Local(name) => ExprKind::Local(name.clone()),
        SpecExprKind::Var(name) => ExprKind::Var(name.clone()),
        SpecExprKind::ServiceTag(s) => ExprKind::ServiceTag(s.clone()),
        SpecExprKind::Label(l) => ExprKind::Label(l.clone()),
        SpecExprKind::Generate {
            body,
            strict,
            sync,
            limit,
        } => ExprKind::Generate {
            body: Box::new(spec_expr_to_ir(body, sym_map)),
            strict: *strict,
            sync: *sync,
            limit: limit
                .as_ref()
                .map(|l| Box::new(spec_expr_to_ir(l, sym_map))),
        },
        SpecExprKind::Each {
            stop,
            pat,
            binder_types,
            source,
            body,
        } => ExprKind::Each {
            stop: stop.as_ref().map(|s| Box::new(spec_expr_to_ir(s, sym_map))),
            pat: spec_pat_to_ir(pat),
            binder_types: binder_reps_to_types(binder_types),
            source: Box::new(spec_expr_to_ir(source, sym_map)),
            body: Box::new(spec_expr_to_ir(body, sym_map)),
        },
        SpecExprKind::Yield(inner) => ExprKind::Yield(Box::new(spec_expr_to_ir(inner, sym_map))),
        SpecExprKind::Loop { condition, body } => ExprKind::Loop {
            condition: Box::new(spec_expr_to_ir(condition, sym_map)),
            body: Box::new(spec_expr_to_ir(body, sym_map)),
        },
        SpecExprKind::ControlLoop {
            id,
            condition,
            body,
            iterable,
        } => ExprKind::ControlLoop {
            id: id.clone(),
            condition: condition
                .as_ref()
                .map(|c| Box::new(spec_expr_to_ir(c, sym_map))),
            body: Box::new(spec_expr_to_ir(body, sym_map)),
            iterable: *iterable,
        },
        SpecExprKind::LoopExit { id, value } => ExprKind::LoopExit {
            id: id.clone(),
            value: value
                .as_ref()
                .map(|v| Box::new(spec_expr_to_ir(v, sym_map))),
        },
        _ => spec_expr_kind_tail(expr, sym_map),
    }
}
