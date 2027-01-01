//! Whole-program indexing and static type-driven fallback classification.
//!
//! Runs before any specialization instantiation begins. Uses Tarjan's SCC over
//! the top-level call graph to detect polymorphic recursion statically (without
//! waiting for a budget limit), alongside static detection of higher-rank
//! callbacks, packed modules / existentials, GADT constructors holding
//! dictionaries or existentials, and polymorphic `foreign` bindings.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{
    Constructor, ConstructorDecl, Dict, Expr, ExprKind, Foreign, InlineHint, InstanceInfo, IrType,
    Item, ItemKind, Module, Program, Span, TypeDecl, TypeRef,
};

use super::outside::Definitions;
use super::type_util::{
    contains_exists_or_module, contains_open_record, has_free_type_vars, has_higher_rank_param,
    is_growing_type_arg, mentions_any_free_var, subst_dict,
};
use super::types::{CanonicalDict, DefKey, FallbackReason};
use crate::dict_norm::{
    InstanceLookup, InstanceSummary, NormLimits, is_instance_construction_pure, summary_of,
};
use crate::fast_hash::{FastMap, FastSet};
use crate::reach;

/// Indexed reference to one top-level item in a [`Program`].
#[derive(Debug, Clone, Copy)]
pub(crate) enum ItemEntry<'p> {
    Value {
        type_params: &'p [String],
        dicts: &'p [String],
        ty: Option<&'p TypeRef>,
        inline: Option<InlineHint>,
        optimize: Option<flick_ir::OptimizeMode>,
        body: &'p Expr,
        span: Span,
    },
    Foreign {
        foreign: &'p Foreign,
    },
    Instance {
        info: &'p InstanceInfo,
        methods: &'p [(String, Expr)],
        span: Span,
    },
    Constructor {
        ctor: &'p Constructor,
    },
    Destructure,
    Service,
}

/// Deterministic whole-program lookup index over all definitions, instances,
/// constructors, and type declarations.
pub(crate) struct ProgramIndex<'p> {
    pub items: BTreeMap<DefKey, ItemEntry<'p>>,
    /// What the other modules define, when `items` has those of one module.
    pub outside: Option<&'p dyn Definitions>,
    pub type_decls: BTreeMap<DefKey, &'p TypeDecl>,
    pub ctor_decls: BTreeMap<(String, String, String), (&'p TypeDecl, &'p ConstructorDecl)>,
    pub ownership_summaries: BTreeMap<DefKey, &'p flick_ir::OwnershipSummary>,
    pub instance_summaries: FastMap<DefKey, InstanceSummary>,
    pub module_type_key: Option<DefKey>,
}

impl<'p> ProgramIndex<'p> {
    pub(crate) fn build(program: &'p Program, roots: &[DefKey]) -> ProgramIndex<'p> {
        let refs: Vec<&'p Module> = program.modules.iter().collect();
        Self::build_refs(&refs, roots)
    }

    pub(crate) fn build_refs(modules: &[&'p Module], roots: &[DefKey]) -> ProgramIndex<'p> {
        let reachable = reachable_item_slots(modules, roots);
        Self::build_filtered(modules, &reachable)
    }

    fn build_filtered(
        modules: &[&'p Module],
        reachable: &FastSet<(usize, usize)>,
    ) -> ProgramIndex<'p> {
        let mut items = BTreeMap::new();
        let mut type_decls = BTreeMap::new();
        let mut ctor_decls = BTreeMap::new();
        let mut ownership_summaries = BTreeMap::new();
        let mut instance_summaries = FastMap::default();
        let mut module_type_key = None;

        for (m_idx, &module) in modules.iter().enumerate() {
            for exported in &module.exports.values {
                if let Some(summary) = &exported.ownership {
                    ownership_summaries
                        .insert((module.name.clone(), exported.name.clone()), summary);
                }
            }
            for decl in &module.types {
                let key = (module.name.clone(), decl.name.clone());
                if module.name == "Prelude" && decl.name == "Module" {
                    module_type_key = Some(key.clone());
                }
                for c in &decl.constructors {
                    ctor_decls.insert(
                        (module.name.clone(), decl.name.clone(), c.name.clone()),
                        (decl, c),
                    );
                }
                type_decls.insert(key, decl);
            }
            for (i_idx, item) in module.items.iter().enumerate() {
                let keep = reachable.contains(&(m_idx, i_idx))
                    || matches!(
                        item.kind,
                        ItemKind::Constructor(_) | ItemKind::Service { .. }
                    );
                if !keep {
                    continue;
                }
                if let ItemKind::Instance { info, methods } = &item.kind {
                    instance_summaries.insert(
                        (module.name.clone(), info.name.clone()),
                        InstanceSummary {
                            context: info.context.clone(),
                            supers: info.supers.clone(),
                            construction_pure: is_instance_construction_pure(info, methods),
                        },
                    );
                }
                index_item(&module.name, item, &mut items);
            }
        }

        if module_type_key.is_none() {
            module_type_key = Some(("Prelude".to_owned(), "Module".to_owned()));
        }

        ProgramIndex {
            items,
            outside: None,
            type_decls,
            ctor_decls,
            ownership_summaries,
            instance_summaries,
            module_type_key,
        }
    }

    /// Returns which field indices of `ctor` must be stored as boxed cells.
    pub(crate) fn ctor_boxed_fields(&self, ctor: &Constructor, boxed: bool) -> Vec<usize> {
        if let Some((_, decl)) = self.ctor_decl(ctor)
            && !decl.existentials.is_empty()
        {
            let ex: BTreeSet<&str> = decl.existentials.iter().map(String::as_str).collect();
            return decl
                .fields
                .iter()
                .enumerate()
                .filter_map(|(i, f)| (boxed || mentions_any_free_var(f, &ex)).then_some(i))
                .collect();
        }
        if boxed {
            (0..ctor.arity).collect()
        } else {
            Vec::new()
        }
    }

    /// Whether `ty` is `Prelude.Module <sig>` (a packed module).
    pub(crate) fn is_packed_module_type(&self, ty: &IrType) -> bool {
        self.module_type_key
            .as_ref()
            .is_some_and(|(m, n)| ty.is_named(m, n))
    }

    /// Looks up the declaration of constructor `c`.
    pub(crate) fn ctor_decl(&self, c: &Constructor) -> Option<(&'p TypeDecl, &'p ConstructorDecl)> {
        self.ctor_decls
            .get(&(c.module.clone(), c.ty.clone(), c.name.clone()))
            .copied()
            .or_else(|| {
                let decl = self.outside?.type_decl(&c.module, &c.ty)?;
                let ctor = decl.constructors.iter().find(|d| d.name == c.name)?;
                Some((decl, ctor))
            })
    }

    /// Whether constructor `c` holds GADT dictionaries or existential type
    /// parameters.
    pub(crate) fn is_gadt_dict_or_existential(&self, c: &Constructor) -> bool {
        if c.dicts > 0 {
            return true;
        }
        self.ctor_decl(c)
            .is_some_and(|(_, decl)| !decl.constraints.is_empty() || !decl.existentials.is_empty())
    }

    /// Resolves a statically known [`CanonicalDict`] (including normalized
    /// quantified superclass chains) to its target `(module, instance_name)`
    /// and static context args.
    pub(crate) fn resolve_static_instance(
        &self,
        canon: &CanonicalDict,
    ) -> Option<(DefKey, Vec<CanonicalDict>)> {
        if let CanonicalDict::Instance { module, name, args } = canon {
            let key = (module.clone(), name.clone());
            return matches!(self.item(&key), Some(ItemEntry::Instance { .. }))
                .then_some((key, args.clone()));
        }
        let normalized = CanonicalDict::from_static_with(&canon.to_dict(), self)?;
        self.resolve_static_instance_inner(&normalized, 0)
    }

    fn resolve_static_instance_inner(
        &self,
        canon: &CanonicalDict,
        depth: usize,
    ) -> Option<(DefKey, Vec<CanonicalDict>)> {
        if depth >= NormLimits::default().max_depth {
            return None;
        }
        match canon {
            CanonicalDict::Instance { module, name, args } => {
                let key = (module.clone(), name.clone());
                matches!(self.item(&key), Some(ItemEntry::Instance { .. }))
                    .then_some((key, args.clone()))
            }
            CanonicalDict::Super { dict, class } => {
                let (inst_key, ctx_args) = self.resolve_static_instance_inner(dict, depth + 1)?;
                let Some(ItemEntry::Instance { info, methods, .. }) = self.item(&inst_key) else {
                    return None;
                };
                if !is_instance_construction_pure(info, methods) {
                    return None;
                }
                let (_, super_dict) = info.supers.iter().find(|(c, _)| c == class)?;
                let ctx_env: BTreeMap<String, Dict> = info
                    .context
                    .iter()
                    .cloned()
                    .zip(ctx_args.iter().map(CanonicalDict::to_dict))
                    .collect();
                let resolved_super = subst_dict(super_dict, &ctx_env);
                let canon_super = CanonicalDict::from_static_with(&resolved_super, self)?;
                self.resolve_static_instance_inner(&canon_super, depth + 1)
            }
            _ => None,
        }
    }
}

impl InstanceLookup for ProgramIndex<'_> {
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
        self.instance_summaries
            .get(&(module.to_owned(), name.to_owned()))
            .cloned()
            .or_else(|| summary_of(self.outside?.item(module, name)?))
    }
}

fn reachable_item_slots(modules: &[&Module], roots: &[DefKey]) -> FastSet<(usize, usize)> {
    let mut loc_map: FastMap<DefKey, (usize, usize)> = FastMap::default();
    for (m_idx, module) in modules.iter().enumerate() {
        for (i_idx, item) in module.items.iter().enumerate() {
            for name in reach::defined(item) {
                loc_map.insert((module.name.clone(), name), (m_idx, i_idx));
            }
        }
    }
    let mut seen = FastSet::default();
    let mut pending: Vec<DefKey> = roots.to_vec();
    while let Some(key) = pending.pop() {
        if let Some(&slot) = loc_map.get(&key)
            && seen.insert(slot)
        {
            reach::uses(&modules[slot.0].items[slot.1], &mut pending);
        }
    }
    seen
}

fn index_item<'p>(module_name: &str, item: &'p Item, items: &mut BTreeMap<DefKey, ItemEntry<'p>>) {
    let mut binders = Vec::new();
    match &item.kind {
        ItemKind::Value { name, .. } | ItemKind::Service { name, .. } => binders.push(&**name),
        ItemKind::Foreign(foreign) => binders.push(&foreign.name),
        ItemKind::Instance { info, .. } => binders.push(&info.name),
        ItemKind::Constructor(ctor) => binders.push(&ctor.name),
        ItemKind::Destructure { pattern, .. } => pattern.binders(&mut binders),
    }
    for name in binders {
        items.insert((module_name.to_owned(), name.to_owned()), entry(item));
    }
}

pub(crate) fn entry(item: &Item) -> ItemEntry<'_> {
    match &item.kind {
        ItemKind::Value {
            type_params,
            dicts,
            ty,
            inline,
            optimize,
            body,
            ..
        } => ItemEntry::Value {
            type_params,
            dicts,
            ty: ty.as_ref(),
            inline: *inline,
            optimize: *optimize,
            body,
            span: item.span,
        },
        ItemKind::Foreign(foreign) => ItemEntry::Foreign { foreign },
        ItemKind::Instance { info, methods } => ItemEntry::Instance {
            info,
            methods,
            span: item.span,
        },
        ItemKind::Constructor(ctor) => ItemEntry::Constructor { ctor },
        ItemKind::Destructure { .. } => ItemEntry::Destructure,
        ItemKind::Service { .. } => ItemEntry::Service,
    }
}

/// Static whole-program classification computed before specialization starts.
#[derive(Debug, Clone)]
pub(crate) struct Classification {
    /// Definitions statically forced to compile once over uniform boxed cells,
    /// with the primary reason.
    pub fallbacks: BTreeMap<DefKey, FallbackReason>,
}

impl Classification {
    pub(crate) fn fallback_reason(&self, key: &DefKey) -> Option<FallbackReason> {
        self.fallbacks.get(key).copied()
    }
}

/// Runs the static whole-program classification pass over `index`.
pub(crate) fn classify_program(index: &ProgramIndex<'_>) -> Classification {
    let mut fallbacks: BTreeMap<DefKey, FallbackReason> = BTreeMap::new();

    for (key, entry) in &index.items {
        if let Some(reason) = reason_of_type(*entry, index) {
            fallbacks.insert(key.clone(), reason);
        }
    }

    detect_polymorphic_recursion(index, &mut fallbacks);
    Classification { fallbacks }
}

/// Why the type of `entry` alone keeps it from being specialized.
pub(crate) fn reason_of_type(
    entry: ItemEntry<'_>,
    index: &ProgramIndex<'_>,
) -> Option<FallbackReason> {
    match entry {
        ItemEntry::Foreign { foreign } => {
            is_polymorphic_foreign(foreign, index).then_some(FallbackReason::PolymorphicForeign)
        }
        ItemEntry::Value { ty: Some(t), .. } if has_higher_rank_param(t) => {
            Some(FallbackReason::HigherRankCallback)
        }
        ItemEntry::Value { ty: Some(t), .. } => {
            contains_exists_or_module(t, index).then_some(FallbackReason::PackedOrExistential)
        }
        _ => None,
    }
}

fn is_polymorphic_foreign(foreign: &Foreign, index: &ProgramIndex<'_>) -> bool {
    if !foreign.type_params.is_empty() {
        return true;
    }
    foreign.ty.as_ref().is_some_and(|t| {
        has_free_type_vars(t)
            || has_higher_rank_param(t)
            || contains_exists_or_module(t, index)
            || contains_open_record(t)
    })
}

struct CallEdge {
    dst: usize,
    type_args: Vec<TypeRef>,
}

fn detect_polymorphic_recursion(
    index: &ProgramIndex<'_>,
    fallbacks: &mut BTreeMap<DefKey, FallbackReason>,
) {
    let values: Vec<(DefKey, &[String], &Expr)> = index
        .items
        .iter()
        .filter_map(|(key, entry)| match *entry {
            ItemEntry::Value {
                type_params, body, ..
            } => Some((key.clone(), type_params, body)),
            _ => None,
        })
        .collect();

    let id_of: BTreeMap<DefKey, usize> = values
        .iter()
        .enumerate()
        .map(|(i, (k, _, _))| (k.clone(), i))
        .collect();

    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); values.len()];
    let mut call_edges: Vec<Vec<CallEdge>> = (0..values.len()).map(|_| Vec::new()).collect();

    for (src, (_, _, body)) in values.iter().enumerate() {
        let mut raw_calls = Vec::new();
        collect_global_calls(body, &mut raw_calls);
        let mut targets = BTreeSet::new();
        for (callee, type_args) in raw_calls {
            if let Some(&dst) = id_of.get(&callee) {
                targets.insert(dst);
                call_edges[src].push(CallEdge { dst, type_args });
            }
        }
        adj[src] = targets.into_iter().collect();
    }

    let sccs = tarjan_scc(values.len(), &adj);
    let mut scc_members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (v, &scc) in sccs.iter().enumerate() {
        scc_members.entry(scc).or_default().push(v);
    }

    for members in scc_members.values() {
        let is_cyclic =
            members.len() > 1 || (members.len() == 1 && adj[members[0]].contains(&members[0]));
        if !is_cyclic || !members.iter().any(|&v| !values[v].1.is_empty()) {
            continue;
        }
        let scc_id = sccs[members[0]];
        let mut poly_rec = false;
        'outer: for &src in members {
            let src_params: BTreeSet<&str> = values[src].1.iter().map(String::as_str).collect();
            for edge in &call_edges[src] {
                if sccs[edge.dst] != scc_id {
                    continue;
                }
                let dst_params = values[edge.dst].1;
                if dst_params.is_empty() {
                    continue;
                }
                if edge.type_args.len() != dst_params.len()
                    || edge
                        .type_args
                        .iter()
                        .any(|arg| is_growing_type_arg(arg, &src_params))
                {
                    poly_rec = true;
                    break 'outer;
                }
            }
        }
        if poly_rec {
            for &v in members {
                if !values[v].1.is_empty() {
                    fallbacks
                        .entry(values[v].0.clone())
                        .or_insert(FallbackReason::PolymorphicRecursion);
                }
            }
        }
    }
}

fn collect_global_calls(root: &Expr, out: &mut Vec<(DefKey, Vec<TypeRef>)>) {
    let mut stack = vec![root];
    let mut children = Vec::new();
    while let Some(expr) = stack.pop() {
        if let ExprKind::Global {
            module,
            name,
            type_args,
        } = &expr.kind
        {
            out.push(((module.clone(), name.clone()), type_args.clone()));
        }
        expr.each_child(&mut |child| children.push(child));
        while let Some(child) = children.pop() {
            stack.push(child);
        }
    }
}

/// Deterministic Tarjan strongly connected components algorithm over `0..n`.
fn tarjan_scc(n: usize, adj: &[Vec<usize>]) -> Vec<usize> {
    struct State<'a> {
        adj: &'a [Vec<usize>],
        next_index: usize,
        index: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        scc_id: Vec<usize>,
        next_scc: usize,
    }

    fn strongconnect(v: usize, st: &mut State<'_>) {
        let idx = st.next_index;
        st.next_index += 1;
        st.index[v] = Some(idx);
        st.lowlink[v] = idx;
        st.stack.push(v);
        st.on_stack[v] = true;

        for &w in &st.adj[v] {
            if st.index[w].is_none() {
                strongconnect(w, st);
                st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
            } else if st.on_stack[w]
                && let Some(w_idx) = st.index[w]
            {
                st.lowlink[v] = st.lowlink[v].min(w_idx);
            }
        }

        if Some(st.lowlink[v]) == st.index[v] {
            let id = st.next_scc;
            st.next_scc += 1;
            while let Some(w) = st.stack.pop() {
                st.on_stack[w] = false;
                st.scc_id[w] = id;
                if w == v {
                    break;
                }
            }
        }
    }

    let mut st = State {
        adj,
        next_index: 0,
        index: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        scc_id: vec![0; n],
        next_scc: 0,
    };
    for v in 0..n {
        if st.index[v].is_none() {
            strongconnect(v, &mut st);
        }
    }
    st.scc_id
}

#[allow(dead_code)]
fn _keep(_: Option<&Item>) {}
