//! Worklist-driven deterministic specialization engine, layout integration,
//! and instantiation/output-size budget enforcement.

use std::collections::{BTreeMap, BTreeSet};
use std::ptr;

use flick_ir::vm_profile::ValidatedVmProfile;
use flick_ir::{Dict, ExprKind, Foreign, IrType, LangItem, Module, Program, TypeInterner, TypeRef};

use crate::fast_hash::FastMap;
use crate::layout::{LayoutEngine, PrimitiveTable, TypeLayout};

use super::index::{ItemEntry, ProgramIndex};
use super::ir::{ExprCounts, SpecExpr, count_expr};
use super::priority::{ProfilePriority, WorkQueue};
use super::templates::Templates;
use super::type_util::is_concrete_layout_type;
use super::types::{
    CanonicalDict, CtorKey, DefKey, DefMode, DefStreamSink, DictSpec, DirectMethodReq,
    FallbackReason, InstanceKey, SpecializedCtor, SpecializedDef, SpecializedForeign,
    SpecializedInstance, StreamSymbolIndex, SymbolId, mangle_foreign, mangle_key,
    mangle_runtime_instance,
};
use super::work::{WorkItem, can_specialize_direct_method};
use super::{
    BudgetKind, DiagnosticKind, SpecializeConfig, SpecializeDiagnostic, SpecializeError,
    SpecializeStats, SpecializedProgram,
};

/// Stateful specialization engine for one [`Program`].
pub(crate) struct Specializer<'p> {
    pub index: ProgramIndex<'p>,
    pub layout_engine: Option<LayoutEngine<'p>>,
    pub interner: TypeInterner,
    pub config: SpecializeConfig,
    pub templates: Option<&'p Templates>,

    seen_keys: FastMap<InstanceKey, SymbolId>,
    seen_runtime_instances: FastMap<DefKey, SymbolId>,
    seen_foreigns: FastMap<(DefKey, bool), SymbolId>,
    concrete_cache: FastMap<usize, (TypeRef, bool)>,
    pub pending: WorkQueue,
    profile_priority: Option<ProfilePriority<'p>>,

    pub definitions: BTreeMap<SymbolId, SpecializedDef>,
    pub constructors: BTreeMap<CtorKey, SpecializedCtor>,
    pub instances: BTreeMap<SymbolId, SpecializedInstance>,
    pub foreigns: BTreeMap<SymbolId, SpecializedForeign>,
    pub layouts: BTreeMap<TypeRef, TypeLayout>,
    pub stream_index: StreamSymbolIndex,
    diagnostics: Vec<SpecializeDiagnostic>,
    reported_fallbacks: BTreeSet<DefKey>,

    pub direct_dict_calls: usize,
    pub total_counts: ExprCounts,
    pub dropped_fallbacks: usize,
    streamed_specialized: usize,
    total_specialized: usize,
    instances_per_def: BTreeMap<DefKey, usize>,
    estimated_bytes: usize,
}

/// Entry point invoked by [`super::specialize`].
pub(crate) fn run(
    program: &Program,
    roots: &[DefKey],
    primitives: &PrimitiveTable,
    config: &SpecializeConfig,
    templates: Option<&Templates>,
    vm_profile: Option<&ValidatedVmProfile>,
) -> Result<SpecializedProgram, SpecializeError> {
    let index = ProgramIndex::build(program, roots);
    let layout_engine = if config.compute_layouts {
        Some(LayoutEngine::new(program, primitives.clone())?)
    } else {
        None
    };
    run_with(
        index,
        layout_engine,
        roots,
        config,
        None,
        templates,
        vm_profile,
    )
}

/// Entry point invoked by [`super::specialize_modules`].
pub(crate) fn run_modules<'p>(
    modules: &[&'p Module],
    lang: &'p [LangItem],
    roots: &[DefKey],
    primitives: &PrimitiveTable,
    config: &SpecializeConfig,
) -> Result<SpecializedProgram, SpecializeError> {
    let index = ProgramIndex::build_refs(modules, roots);
    let layout_engine = if config.compute_layouts {
        Some(LayoutEngine::from_refs(modules, lang, primitives.clone())?)
    } else {
        None
    };
    run_with(index, layout_engine, roots, config, None, None, None)
}

/// Streaming entry point invoked by [`super::specialize_modules_streaming`].
pub(crate) fn run_modules_streaming<'p>(
    modules: &[&'p Module],
    lang: &'p [LangItem],
    roots: &[DefKey],
    primitives: &PrimitiveTable,
    config: &SpecializeConfig,
    sink: &mut DefStreamSink<'_>,
    templates: Option<&'p Templates>,
) -> Result<SpecializeStats, SpecializeError> {
    let index = ProgramIndex::build_refs(modules, roots);
    let layout_engine = if config.compute_layouts {
        Some(LayoutEngine::from_refs(modules, lang, primitives.clone())?)
    } else {
        None
    };
    let out = run_with(
        index,
        layout_engine,
        roots,
        config,
        Some(sink),
        templates,
        None,
    )?;
    Ok(out.stats)
}

pub(crate) fn run_with<'p>(
    index: ProgramIndex<'p>,
    layout_engine: Option<LayoutEngine<'p>>,
    roots: &[DefKey],
    config: &SpecializeConfig,
    mut sink: Option<&mut DefStreamSink<'_>>,
    templates: Option<&'p Templates>,
    vm_profile: Option<&'p ValidatedVmProfile>,
) -> Result<SpecializedProgram, SpecializeError> {
    let profile_priority = vm_profile.and_then(|profile| ProfilePriority::new(profile, &index));

    let mut spec = Specializer::new(index, config);
    spec.layout_engine = layout_engine;
    spec.templates = templates;
    spec.profile_priority = profile_priority;

    let mut sorted_roots: Vec<DefKey> = roots.to_vec();
    sorted_roots.sort();
    sorted_roots.dedup();

    let mut root_map = BTreeMap::new();
    for root in &sorted_roots {
        let Some(entry) = spec.index.item(root) else {
            return Err(SpecializeError::UnknownRoot(root.clone()));
        };
        let sym = match entry {
            ItemEntry::Value {
                type_params, dicts, ..
            } => {
                if let Some(reason) = spec.index.fallback_reason(root) {
                    spec.enqueue_fallback(root, reason)
                } else if !type_params.is_empty() {
                    spec.enqueue_fallback(root, FallbackReason::OpenRowPolymorphic)
                } else {
                    let dict_specs = vec![DictSpec::Runtime; dicts.len()];
                    spec.enqueue_specialized_value(root, Vec::new(), dict_specs)?
                }
            }
            ItemEntry::Foreign { foreign } => {
                let poly = spec.index.fallback_reason(root).is_some();
                spec.enqueue_foreign(root, foreign, poly)
            }
            ItemEntry::Instance { .. } => spec.enqueue_runtime_instance(&root.0, &root.1),
            ItemEntry::Constructor { ctor } => {
                let boxed = spec.index.is_gadt_dict_or_existential(ctor);
                spec.register_ctor(ctor, None, boxed);
                SymbolId(format!("{}.{}", root.0, root.1))
            }
            ItemEntry::Destructure | ItemEntry::Service => {
                SymbolId(format!("{}.{}", root.0, root.1))
            }
        };
        root_map.insert(root.clone(), sym);
    }

    while let Some(item) = spec.pending.pop() {
        if let Some(def) = spec.process(item)? {
            if let Some(cb) = sink.as_deref_mut() {
                match def.mode {
                    DefMode::Specialized => spec.streamed_specialized += 1,
                    DefMode::Fallback(_) => spec.dropped_fallbacks += 1,
                }
                cb(def, &spec.stream_index);
            } else {
                spec.definitions.insert(def.symbol.clone(), def);
            }
        }
    }

    let stats = spec.compute_stats();
    Ok(SpecializedProgram {
        roots: root_map,
        definitions: spec.definitions,
        constructors: spec.constructors,
        instances: spec.instances,
        foreigns: spec.foreigns,
        layouts: spec.layouts,
        stats,
        diagnostics: spec.diagnostics,
    })
}

impl<'p> Specializer<'p> {
    pub(super) fn new(index: ProgramIndex<'p>, config: &SpecializeConfig) -> Self {
        Self {
            index,
            layout_engine: None,
            interner: TypeInterner::new(),
            config: config.clone(),
            templates: None,
            seen_keys: FastMap::default(),
            seen_runtime_instances: FastMap::default(),
            seen_foreigns: FastMap::default(),
            concrete_cache: FastMap::default(),
            pending: WorkQueue::default(),
            profile_priority: None,
            definitions: BTreeMap::new(),
            constructors: BTreeMap::new(),
            instances: BTreeMap::new(),
            foreigns: BTreeMap::new(),
            layouts: BTreeMap::new(),
            stream_index: StreamSymbolIndex::default(),
            diagnostics: Vec::new(),
            reported_fallbacks: BTreeSet::new(),
            direct_dict_calls: 0,
            total_counts: ExprCounts::default(),
            dropped_fallbacks: 0,
            streamed_specialized: 0,
            total_specialized: 0,
            instances_per_def: BTreeMap::new(),
            estimated_bytes: 0,
        }
    }
}

impl Specializer<'_> {
    pub(crate) fn is_concrete(&mut self, ty: &TypeRef) -> bool {
        let key = ptr::from_ref::<IrType>(&**ty) as usize;
        if let Some(&(_, ok)) = self.concrete_cache.get(&key) {
            return ok;
        }
        let ok = is_concrete_layout_type(ty);
        self.concrete_cache.insert(key, (ty.clone(), ok));
        ok
    }

    pub(crate) fn enqueue_specialized_value(
        &mut self,
        def: &DefKey,
        type_args: Vec<TypeRef>,
        dict_specs: Vec<DictSpec>,
    ) -> Result<SymbolId, SpecializeError> {
        let key = InstanceKey::Value {
            def: def.clone(),
            type_args: type_args.clone(),
            dict_specs: dict_specs.clone(),
        };
        if let Some(existing) = self.seen_keys.get(&key) {
            return Ok(existing.clone());
        }
        let is_mono_root = type_args.is_empty() && dict_specs.is_empty();
        if !(self.config.fallback_on_budget && is_mono_root) {
            self.check_instance_budget(def)?;
        }
        let symbol = mangle_key(&key);
        self.seen_keys.insert(key, symbol.clone());
        self.stream_index.insert_specialized(&symbol, &def.0);
        if !(self.config.fallback_on_budget && is_mono_root) {
            self.total_specialized += 1;
        }
        *self.instances_per_def.entry(def.clone()).or_insert(0) += 1;
        let priority = if let Some(pp) = self.profile_priority.as_mut() {
            pp.mark_admitted(def);
            pp.score(def)
        } else {
            0
        };
        self.pending.push(
            priority,
            WorkItem::SpecializedValue {
                symbol: symbol.clone(),
                def: def.clone(),
                type_args,
                dict_specs,
            },
        );
        Ok(symbol)
    }

    pub(crate) fn try_enqueue_specialized_value(
        &mut self,
        def: &DefKey,
        type_args: Vec<TypeRef>,
        dict_specs: Vec<DictSpec>,
    ) -> Result<Option<SymbolId>, SpecializeError> {
        let key = InstanceKey::Value {
            def: def.clone(),
            type_args: type_args.clone(),
            dict_specs: dict_specs.clone(),
        };
        if let Some(existing) = self.seen_keys.get(&key) {
            return Ok(Some(existing.clone()));
        }
        if self.config.fallback_on_budget
            && (!type_args.is_empty() || !dict_specs.is_empty())
            && self.total_specialized >= self.config.max_instances
        {
            return Ok(None);
        }
        if let Some(pp) = self.profile_priority.as_ref()
            && pp.should_defer_to_fallback(def, self.total_specialized, self.config.max_instances)
        {
            return Ok(None);
        }
        self.enqueue_specialized_value(def, type_args, dict_specs)
            .map(Some)
    }

    pub(crate) fn enqueue_fallback(&mut self, def: &DefKey, reason: FallbackReason) -> SymbolId {
        let key = InstanceKey::Fallback { def: def.clone() };
        if let Some(existing) = self.seen_keys.get(&key) {
            return existing.clone();
        }
        let symbol = mangle_key(&key);
        self.seen_keys.insert(key, symbol.clone());
        self.stream_index.defs.insert(symbol.clone(), def.clone());
        if self.reported_fallbacks.insert(def.clone()) {
            self.diagnostics.push(SpecializeDiagnostic {
                def: def.clone(),
                kind: DiagnosticKind::FallbackSelected(reason),
                message: format!(
                    "`{}.{}` compiled once over uniform boxed cells ({reason})",
                    def.0, def.1
                ),
            });
        }
        self.pending.push(
            0,
            WorkItem::FallbackValue {
                symbol: symbol.clone(),
                def: def.clone(),
                reason,
            },
        );
        symbol
    }

    pub(crate) fn enqueue_direct_method(
        &mut self,
        req: DirectMethodReq,
    ) -> Result<Option<SymbolId>, SpecializeError> {
        let Some(ItemEntry::Instance { methods, .. }) = self.index.item(&req.instance) else {
            return Ok(None);
        };
        if !can_specialize_direct_method(&self.index, &req) {
            return Ok(None);
        }
        let key = InstanceKey::InstanceMethod {
            instance: req.instance.clone(),
            method: req.method.clone(),
            context_dicts: req.context_dicts.clone(),
            type_args: req.type_args.clone(),
            type_subst: req.type_subst.clone(),
            method_dict_specs: req.method_dict_specs.clone(),
        };
        if let Some(existing) = self.seen_keys.get(&key) {
            return Ok(Some(existing.clone()));
        }
        if self.config.fallback_on_budget && self.total_specialized >= self.config.max_instances {
            return Ok(None);
        }
        if let Some(pp) = self.profile_priority.as_ref()
            && pp.should_defer_to_fallback(
                &req.instance,
                self.total_specialized,
                self.config.max_instances,
            )
        {
            return Ok(None);
        }
        self.check_instance_budget(&req.instance)?;
        let symbol = mangle_key(&key);
        self.seen_keys.insert(key, symbol.clone());
        self.stream_index
            .insert_specialized(&symbol, &req.instance.0);
        if methods
            .iter()
            .find(|(m, _)| m == &req.method)
            .is_some_and(|(_, body)| match &body.kind {
                ExprKind::Abstract(names, _) => (0..names.len())
                    .all(|i| matches!(req.method_dict_specs.get(i), Some(DictSpec::Known(_)))),
                _ => true,
            })
        {
            let dict = Dict::Instance {
                module: req.instance.0.clone(),
                name: req.instance.1.clone(),
                args: req
                    .context_dicts
                    .iter()
                    .map(CanonicalDict::to_dict)
                    .collect(),
            };
            self.stream_index.direct_methods.insert(
                symbol.clone(),
                (dict, req.method.clone(), req.call_ty.clone()),
            );
        }
        self.total_specialized += 1;
        *self
            .instances_per_def
            .entry(req.instance.clone())
            .or_insert(0) += 1;
        let priority = if let Some(pp) = self.profile_priority.as_mut() {
            pp.mark_admitted(&req.instance);
            pp.score(&req.instance)
        } else {
            0
        };
        self.pending.push(
            priority,
            WorkItem::DirectMethod {
                symbol: symbol.clone(),
                req,
            },
        );
        Ok(Some(symbol))
    }

    pub(crate) fn enqueue_runtime_instance(&mut self, module: &str, name: &str) -> SymbolId {
        let def = (module.to_owned(), name.to_owned());
        if let Some(existing) = self.seen_runtime_instances.get(&def) {
            return existing.clone();
        }
        let symbol = mangle_runtime_instance(module, name);
        self.seen_runtime_instances
            .insert(def.clone(), symbol.clone());
        self.stream_index
            .instances
            .insert(symbol.clone(), def.clone());
        self.pending.push(
            0,
            WorkItem::RuntimeInstance {
                symbol: symbol.clone(),
                def,
            },
        );
        symbol
    }

    pub(crate) fn enqueue_foreign(
        &mut self,
        def: &DefKey,
        foreign: &Foreign,
        polymorphic: bool,
    ) -> SymbolId {
        let key = (def.clone(), polymorphic);
        if let Some(existing) = self.seen_foreigns.get(&key) {
            return existing.clone();
        }
        let symbol = mangle_foreign(&def.0, &def.1, polymorphic);
        self.seen_foreigns.insert(key, symbol.clone());
        if polymorphic && self.reported_fallbacks.insert(def.clone()) {
            self.diagnostics.push(SpecializeDiagnostic {
                def: def.clone(),
                kind: DiagnosticKind::FallbackSelected(FallbackReason::PolymorphicForeign),
                message: format!(
                    "`{}.{}` is a polymorphic foreign binding and uses uniform boxed cells",
                    def.0, def.1
                ),
            });
        }
        self.foreigns.insert(
            symbol.clone(),
            SpecializedForeign {
                symbol: symbol.clone(),
                module: def.0.clone(),
                name: def.1.clone(),
                foreign: foreign.clone(),
                polymorphic,
                reason: polymorphic.then_some(FallbackReason::PolymorphicForeign),
            },
        );
        symbol
    }

    fn check_instance_budget(&self, def: &DefKey) -> Result<(), SpecializeError> {
        let next = self.total_specialized + 1;
        if next > self.config.max_instances {
            return Err(SpecializeError::BudgetExceeded {
                def: def.clone(),
                kind: BudgetKind::MaxInstances,
                limit: self.config.max_instances,
                count: next,
            });
        }
        Ok(())
    }

    pub(crate) fn check_output_budget(
        &mut self,
        def: &DefKey,
        expr: &SpecExpr,
    ) -> Result<(), SpecializeError> {
        let mut counts = ExprCounts::default();
        count_expr(expr, &mut counts);
        self.total_counts.add_assign(&counts);
        self.estimated_bytes = self
            .estimated_bytes
            .saturating_add(counts.estimated_bytes());
        if let Some(limit) = self.config.max_output_bytes
            && self.estimated_bytes > limit
        {
            return Err(SpecializeError::BudgetExceeded {
                def: def.clone(),
                kind: BudgetKind::MaxOutputBytes,
                limit,
                count: self.estimated_bytes,
            });
        }
        Ok(())
    }

    fn compute_stats(&self) -> SpecializeStats {
        let mut specialized_instances = self.streamed_specialized;
        let mut fallback_definitions = self.dropped_fallbacks;

        for def in self.definitions.values() {
            match def.mode {
                DefMode::Specialized => specialized_instances += 1,
                DefMode::Fallback(_) => fallback_definitions += 1,
            }
        }
        let counts = &self.total_counts;
        let polymorphic_foreigns = self.foreigns.values().filter(|f| f.polymorphic).count();

        SpecializeStats {
            specialized_instances,
            fallback_definitions,
            polymorphic_foreigns,
            box_count: counts.box_count,
            unbox_count: counts.unbox_count,
            boxed_cells: counts.box_count + counts.unbox_count,
            direct_dict_calls: self.direct_dict_calls,
            runtime_dict_calls: counts.runtime_dict_calls,
            offset_field_reads: counts.offset_field_reads,
            label_field_reads: counts.label_field_reads,
            estimated_output_bytes: counts.estimated_bytes(),
            instances_per_def: self.instances_per_def.clone(),
        }
    }
}
