//! Work-item processors for specialized values, fallback values, direct
//! instance methods, and runtime class instance tables.

use std::collections::BTreeMap;

use flick_ir::{Constructor, Dict, Expr, ExprKind, TypeRef, default_method};

use crate::layout::{TypeLayout, TypeRepr};

use super::SpecializeError;
use super::classify::{ItemEntry, ProgramIndex};
use super::engine::Specializer;
use super::ir::{SpecDict, SpecExpr, SpecExprKind, count_expr};
use super::lower::{LowerCtx, LowerMode, coerce};
use super::type_util::{is_concrete_layout_type, respan_expr, subst_dict, subst_type};
use super::types::{
    CanonicalDict, CtorKey, DefKey, DefMode, DictSpec, DirectMethodReq, FallbackReason,
    SpecializedCtor, SpecializedDef, SpecializedInstance, SymbolId, ValueRep,
};
use crate::dict_norm::{NormLimits, normalize_dict};

/// One pending work item processed deterministically in FIFO order.
pub(crate) enum WorkItem {
    SpecializedValue {
        symbol: SymbolId,
        def: DefKey,
        type_args: Vec<TypeRef>,
        dict_specs: Vec<DictSpec>,
    },
    DirectMethod {
        symbol: SymbolId,
        req: DirectMethodReq,
    },
    FallbackValue {
        symbol: SymbolId,
        def: DefKey,
        reason: FallbackReason,
    },
    RuntimeInstance {
        symbol: SymbolId,
        def: DefKey,
    },
}

impl Specializer<'_> {
    pub(crate) fn process(
        &mut self,
        item: WorkItem,
    ) -> Result<Option<SpecializedDef>, SpecializeError> {
        if self.belongs_elsewhere(&item) {
            // the module that defines such code counts it
            if matches!(&item, WorkItem::FallbackValue { def, .. } if !self.index.is_outside(def)) {
                self.dropped_fallbacks += 1;
            }
            return Ok(None);
        }
        match item {
            WorkItem::SpecializedValue {
                symbol,
                def,
                type_args,
                dict_specs,
            } => self.process_specialized_value(symbol, def, type_args, &dict_specs),
            WorkItem::DirectMethod { symbol, req } => self.process_direct_method(symbol, req),
            WorkItem::FallbackValue {
                symbol,
                def,
                reason,
            } => self.process_fallback_value(symbol, def, reason),
            WorkItem::RuntimeInstance { symbol, def } => {
                self.process_runtime_instance(symbol, &def)?;
                Ok(None)
            }
        }
    }

    fn process_specialized_value(
        &mut self,
        symbol: SymbolId,
        def: DefKey,
        type_args: Vec<TypeRef>,
        dict_specs: &[DictSpec],
    ) -> Result<Option<SpecializedDef>, SpecializeError> {
        let Some(ItemEntry::Value {
            type_params,
            dicts,
            ty,
            inline,
            optimize,
            body,
            span,
        }) = self.index.item(&def)
        else {
            return Ok(None);
        };

        let type_subst: BTreeMap<String, TypeRef> = type_params
            .iter()
            .cloned()
            .zip(type_args.iter().cloned())
            .collect();
        let mut dict_env = BTreeMap::new();
        let mut runtime_dicts = Vec::new();
        for (i, dname) in dicts.iter().enumerate() {
            match dict_specs.get(i) {
                Some(DictSpec::Known(canon)) => {
                    dict_env.insert(dname.clone(), canon.to_dict());
                }
                _ => {
                    runtime_dicts.push(dname.clone());
                }
            }
        }

        let inst_ty = ty.map(|t| subst_type(t, &type_subst, &mut self.interner));
        if let Some(ref t) = inst_ty
            && self.is_concrete(t)
        {
            self.touch_layout(t);
        }

        // Without byte layouts, lowering a closed generic leaf discovers no
        // new work. All requests still pass the normal admission and size checks.
        let template = self
            .templates
            .filter(|_| !self.config.compute_layouts && dict_specs.is_empty() && dicts.is_empty())
            .and_then(|store| Some((store, store.key(&def, type_params, &type_args, ty, body)?)));
        let cached = template
            .as_ref()
            .and_then(|(store, key)| store.get(&def, key, body));
        let lowered_body = if let Some(lowered) = cached {
            lowered
        } else {
            let mut ctx = LowerCtx::new(self, LowerMode::Specialized, type_subst, dict_env);
            let lowered = ctx.lower_expr(body)?;
            if let Some((store, key)) = template {
                store.save(&def, key, &lowered);
            }
            lowered
        };
        let rep = lowered_body.rep.clone();
        self.check_output_budget(&def, &lowered_body)?;

        let ownership = self.index.ownership_summaries.get(&def).map(|&s| s.clone());
        Ok(Some(SpecializedDef {
            symbol,
            source: def,
            mode: DefMode::Specialized,
            direct_method: None,
            type_args,
            runtime_dicts,
            ty: inst_ty,
            inline,
            optimize,
            rep,
            ownership,
            body: lowered_body,
            span,
        }))
    }

    fn process_fallback_value(
        &mut self,
        symbol: SymbolId,
        def: DefKey,
        reason: FallbackReason,
    ) -> Result<Option<SpecializedDef>, SpecializeError> {
        let Some(ItemEntry::Value {
            dicts,
            ty,
            inline,
            optimize,
            body,
            span,
            ..
        }) = self.index.item(&def)
        else {
            return Ok(None);
        };

        let mut ctx = LowerCtx::new(self, LowerMode::Fallback, BTreeMap::new(), BTreeMap::new());
        let lowered = ctx.lower_expr(body)?;
        let boxed_body = coerce(lowered, &ValueRep::Boxed, span);
        self.check_output_budget(&def, &boxed_body)?;
        if !self.config.retain_fallback_bodies {
            self.dropped_fallbacks += 1;
            return Ok(None);
        }

        let ownership = self.index.ownership_summaries.get(&def).map(|&s| s.clone());
        Ok(Some(SpecializedDef {
            symbol,
            source: def,
            mode: DefMode::Fallback(reason),
            direct_method: None,
            type_args: Vec::new(),
            runtime_dicts: dicts.to_vec(),
            ty: ty.cloned(),
            inline,
            optimize,
            rep: ValueRep::Boxed,
            ownership,
            body: boxed_body,
            span,
        }))
    }

    fn process_direct_method(
        &mut self,
        symbol: SymbolId,
        req: DirectMethodReq,
    ) -> Result<Option<SpecializedDef>, SpecializeError> {
        let Some(ItemEntry::Instance {
            info,
            methods,
            span,
        }) = self.index.item(&req.instance)
        else {
            return Ok(None);
        };

        let mut dict_env: BTreeMap<String, Dict> = info
            .context
            .iter()
            .cloned()
            .zip(req.context_dicts.iter().map(CanonicalDict::to_dict))
            .collect();

        let Some((method_expr, runtime_dicts)) =
            resolve_direct_method_body(&self.index, info, methods, span, &req, &mut dict_env)
        else {
            return Ok(None);
        };

        let type_subst: BTreeMap<String, TypeRef> = req.type_subst.into_iter().collect();
        let mut ctx = LowerCtx::new(self, LowerMode::Specialized, type_subst, dict_env);
        let lowered = ctx.lower_expr(&method_expr)?;
        let inst_ty = lowered.ty.clone();
        let rep = lowered.rep.clone();
        self.check_output_budget(&req.instance, &lowered)?;

        Ok(Some(SpecializedDef {
            symbol,
            source: req.instance.clone(),
            mode: DefMode::Specialized,
            direct_method: Some((req.instance, req.method, req.context_dicts)),
            type_args: req.type_args,
            runtime_dicts,
            ty: inst_ty,
            inline: None,
            optimize: None,
            rep,
            ownership: None,
            body: lowered,
            span,
        }))
    }

    fn process_runtime_instance(
        &mut self,
        symbol: SymbolId,
        def: &DefKey,
    ) -> Result<(), SpecializeError> {
        let Some(ItemEntry::Instance {
            info,
            methods,
            span,
        }) = self.index.item(def)
        else {
            return Ok(());
        };

        let mut spec_supers: Vec<(String, SpecDict)> = Vec::with_capacity(info.supers.len());
        for (class_name, super_dict) in &info.supers {
            let norm = normalize_dict(super_dict, &self.index, NormLimits::default()).dict;
            let mut ctx =
                LowerCtx::new(self, LowerMode::Fallback, BTreeMap::new(), BTreeMap::new());
            let sd = ctx.lower_runtime_dict(&norm)?;
            spec_supers.push((class_name.clone(), sd));
        }

        let mut spec_methods = BTreeMap::new();
        for (mname, mbody) in methods {
            let mut ctx =
                LowerCtx::new(self, LowerMode::Fallback, BTreeMap::new(), BTreeMap::new());
            let lowered = ctx.lower_expr(mbody)?;
            let boxed = coerce(lowered, &ValueRep::Boxed, mbody.span);
            self.check_output_budget(def, &boxed)?;
            if self.config.retain_fallback_bodies {
                spec_methods.insert(mname.clone(), boxed);
            }
        }

        for (mname, _, extra_dicts) in &info.defaults {
            let default_key = (info.class.0.clone(), default_method(&info.class.1, mname));
            let default_sym =
                self.enqueue_fallback(&default_key, FallbackReason::HigherRankCallback);
            let mut ctx =
                LowerCtx::new(self, LowerMode::Fallback, BTreeMap::new(), BTreeMap::new());
            let mut passed = vec![SpecDict::Instance {
                target: symbol.clone(),
                module: info.module.clone(),
                name: info.name.clone(),
                args: info
                    .context
                    .iter()
                    .map(|c| SpecDict::Given(c.clone()))
                    .collect(),
            }];
            passed.extend(ctx.lower_runtime_dicts(extra_dicts)?);
            let call = SpecExpr::boxed(
                SpecExprKind::CallFallback {
                    target: default_sym,
                    dicts: passed,
                },
                span,
                None,
            );
            count_expr(&call, &mut self.total_counts);
            if self.config.retain_fallback_bodies {
                spec_methods.insert(mname.clone(), call);
            }
        }

        if self.config.retain_fallback_bodies {
            self.instances.insert(
                symbol.clone(),
                SpecializedInstance {
                    symbol,
                    module: info.module.clone(),
                    name: info.name.clone(),
                    class: info.class.clone(),
                    context: info.context.clone(),
                    supers: spec_supers,
                    methods: spec_methods,
                },
            );
        }
        Ok(())
    }

    pub(crate) fn touch_layout(&mut self, ty: &TypeRef) {
        if self.config.compute_layouts {
            let _ = self.ensure_layout(ty);
        }
    }

    /// Computes and caches the deterministic [`TypeLayout`] for concrete `ty`.
    pub(crate) fn ensure_layout(&mut self, ty: &TypeRef) -> Option<&TypeLayout> {
        let engine = self.layout_engine.as_mut()?;
        if !self.layouts.contains_key(ty) {
            let layout = engine.layout(ty).ok()?;
            self.layouts.insert(ty.clone(), layout);
        }
        self.layouts.get(ty)
    }

    /// Resolves a closed record field `(index, offset, size)` using
    /// [`LayoutEngine`](crate::layout::LayoutEngine).
    pub(crate) fn record_field_offset(
        &mut self,
        rec_ty: &TypeRef,
        label: &str,
    ) -> Option<(usize, u64, u64)> {
        let slot = rec_ty.record_field_slot(label)?;
        if !self.is_concrete(rec_ty) {
            return None;
        }
        if !self.config.compute_layouts {
            return Some((slot, 0, 0));
        }
        let layout = self.ensure_layout(rec_ty)?;
        let TypeRepr::Record(rec) = &layout.repr else {
            return None;
        };
        let field = &rec.fields[slot].field;
        Some((slot, field.offset, field.size))
    }

    /// Returns which field indices of `ctor` must be stored as boxed cells.
    pub(crate) fn ctor_boxed_fields(&self, ctor: &Constructor, boxed: bool) -> Vec<usize> {
        self.index.ctor_boxed_fields(ctor, boxed)
    }

    /// Registers a reachable constructor and computes its concrete ADT layout
    /// when monomorphized.
    pub(crate) fn register_ctor(
        &mut self,
        ctor: &Constructor,
        result_ty: Option<&TypeRef>,
        boxed: bool,
    ) {
        if !self.config.compute_layouts {
            return;
        }
        let key = CtorKey {
            module: ctor.module.clone(),
            ty: ctor.ty.clone(),
            name: ctor.name.clone(),
            type_args: if boxed {
                Vec::new()
            } else {
                ctor.type_args.clone()
            },
            boxed,
        };
        if self.constructors.contains_key(&key) {
            return;
        }
        let concrete_result = result_ty
            .filter(|t| is_concrete_layout_type(t, &self.index))
            .cloned()
            .or_else(|| {
                if !boxed
                    && ctor
                        .type_args
                        .iter()
                        .all(|a| is_concrete_layout_type(a, &self.index))
                {
                    let decl_arity = self
                        .index
                        .type_decl(&(ctor.module.clone(), ctor.ty.clone()))
                        .map_or(ctor.type_args.len(), |d| d.params.len());
                    if decl_arity == ctor.type_args.len() {
                        Some(self.interner.named(
                            ctor.module.clone(),
                            ctor.ty.clone(),
                            ctor.type_args.clone(),
                        ))
                    } else {
                        None
                    }
                } else {
                    None
                }
            });
        let layout = concrete_result
            .as_ref()
            .and_then(|res| self.ensure_layout(res).cloned());
        let boxed_fields = self.ctor_boxed_fields(ctor, boxed);
        self.constructors.insert(
            key.clone(),
            SpecializedCtor {
                key,
                ctor: ctor.clone(),
                result_ty: concrete_result,
                layout,
                boxed_fields,
            },
        );
    }
}

/// Checks whether `req` has matching dictionary arity for direct specialization
/// on `index` (rejecting unapplied higher-rank method values).
pub(crate) fn can_specialize_direct_method(
    index: &ProgramIndex<'_>,
    req: &DirectMethodReq,
) -> bool {
    let Some(ItemEntry::Instance { info, methods, .. }) = index.item(&req.instance) else {
        return false;
    };
    if let Some((_, body)) = methods.iter().find(|(m, _)| m == &req.method) {
        return match &body.kind {
            ExprKind::Abstract(names, _) => req.method_dict_specs.len() == names.len(),
            _ => req.method_dict_specs.is_empty(),
        };
    }
    if let Some((_, _, extra_dicts)) = info.defaults.iter().find(|(m, _, _)| m == &req.method) {
        let def_key = (
            info.class.0.clone(),
            default_method(&info.class.1, &req.method),
        );
        if let Some(ItemEntry::Value {
            dicts: def_dicts, ..
        }) = index.item(&def_key)
        {
            return 1 + extra_dicts.len() + req.method_dict_specs.len() == def_dicts.len();
        }
    }
    false
}

fn resolve_direct_method_body(
    index: &ProgramIndex<'_>,
    info: &flick_ir::InstanceInfo,
    methods: &[(String, Expr)],
    span: flick_ir::Span,
    req: &DirectMethodReq,
    dict_env: &mut BTreeMap<String, Dict>,
) -> Option<(Expr, Vec<String>)> {
    if let Some((_, body)) = methods.iter().find(|(m, _)| m == &req.method) {
        return match &body.kind {
            ExprKind::Abstract(names, inner) => {
                if req.method_dict_specs.len() != names.len() {
                    return None;
                }
                let mut rt = Vec::new();
                for (i, n) in names.iter().enumerate() {
                    match req.method_dict_specs.get(i) {
                        Some(DictSpec::Known(c)) => {
                            dict_env.insert(n.clone(), c.to_dict());
                        }
                        _ => rt.push(n.clone()),
                    }
                }
                Some(((**inner).clone(), rt))
            }
            _ => req
                .method_dict_specs
                .is_empty()
                .then(|| (body.clone(), Vec::new())),
        };
    }
    let (_, _, extra_dicts) = info.defaults.iter().find(|(m, _, _)| m == &req.method)?;
    let def_key = (
        info.class.0.clone(),
        default_method(&info.class.1, &req.method),
    );
    let Some(ItemEntry::Value {
        dicts: def_dicts,
        body: def_body,
        ..
    }) = index.item(&def_key)
    else {
        return None;
    };
    let self_dict = Dict::Instance {
        module: info.module.clone(),
        name: info.name.clone(),
        args: req
            .context_dicts
            .iter()
            .map(CanonicalDict::to_dict)
            .collect(),
    };
    let mut passed = vec![self_dict];
    passed.extend(extra_dicts.iter().map(|d| {
        let substituted = subst_dict(d, dict_env);
        normalize_dict(&substituted, index, NormLimits::default()).dict
    }));
    if passed.len() + req.method_dict_specs.len() != def_dicts.len() {
        return None;
    }
    let mut rt = Vec::new();
    for (i, dname) in def_dicts.iter().enumerate() {
        if let Some(d) = passed.get(i) {
            dict_env.insert(dname.clone(), d.clone());
        } else {
            match req.method_dict_specs.get(i - passed.len()) {
                Some(DictSpec::Known(c)) => {
                    dict_env.insert(dname.clone(), c.to_dict());
                }
                _ => rt.push(dname.clone()),
            }
        }
    }
    let mut copied = def_body.clone();
    if info.class.0 != req.instance.0 {
        respan_expr(&mut copied, span);
    }
    Some((copied, rt))
}
