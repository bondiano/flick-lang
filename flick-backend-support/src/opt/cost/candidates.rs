//! Unified candidate discovery and recursion/visibility/purity guards for
//! release call-site inlining.
//!
//! Combines same-module functions, built-in generics, and cross-module
//! projection summaries into a single per-round lookup table backed by `Rc` so
//! call-site inspection never clones callee ASTs unless an expansion or trial
//! is actually taken.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::ir::{Expr, ExprKind, Item, ItemKind, Param, Pat, Stage};
use flick_ir::Dict;

use super::shape_signal::{ends_in_tuple, takes_apart};
use super::{InlineBudget, OptimizeContext};
use crate::opt::known::ends_in_data;
use crate::opt::project::path as projection_path_of;
use crate::opt::specialize::Generic;
use crate::opt::walk::size;
use crate::opt::{Generics, inline};

/// Where a candidate callee originates.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CalleeOrigin {
    SameModule,
    Builtin,
    ExternalProjection,
}

/// Compact bitset of static policy eligibility flags precomputed once per callee.
#[derive(Clone, Copy, Default)]
pub(super) struct CalleeFlags(u8);

impl CalleeFlags {
    const PROJECTION: u8 = 1 << 0;
    const SMALL: u8 = 1 << 1;
    const SINGLE_USE_PRIVATE: u8 = 1 << 2;
    const SHAPED: u8 = 1 << 3;
    const FORWARDING_WRAPPER: u8 = 1 << 4;
    const COST: u8 = 1 << 5;
    const ENDS_IN_DATA: u8 = 1 << 6;
    const ENDS_IN_TUPLE: u8 = 1 << 7;
    const POLICY_MASK: u8 = Self::PROJECTION
        | Self::SMALL
        | Self::SINGLE_USE_PRIVATE
        | Self::SHAPED
        | Self::FORWARDING_WRAPPER
        | Self::COST;

    fn set(&mut self, bit: u8, on: bool) {
        if on {
            self.0 |= bit;
        }
    }

    pub(super) fn is_projection(self) -> bool {
        self.0 & Self::PROJECTION != 0
    }

    pub(super) fn is_small(self) -> bool {
        self.0 & Self::SMALL != 0
    }

    pub(super) fn is_single_use_private(self) -> bool {
        self.0 & Self::SINGLE_USE_PRIVATE != 0
    }

    pub(super) fn is_shaped_eligible(self) -> bool {
        self.0 & Self::SHAPED != 0
    }

    pub(super) fn is_forwarding_wrapper_eligible(self) -> bool {
        self.0 & Self::FORWARDING_WRAPPER != 0
    }

    pub(super) fn is_cost_eligible(self) -> bool {
        self.0 & Self::COST != 0
    }

    pub(super) fn ends_in_data(self) -> bool {
        self.0 & Self::ENDS_IN_DATA != 0
    }

    pub(super) fn ends_in_tuple(self) -> bool {
        self.0 & Self::ENDS_IN_TUPLE != 0
    }

    fn any_eligible(self) -> bool {
        self.0 & Self::POLICY_MASK != 0
    }
}

/// Unified pure candidate callee shared across fast-path, shape-driven, and
/// target-cost call-site decisions.
pub(super) struct Callee {
    pub type_params: Vec<String>,
    pub dicts: Vec<String>,
    pub params: Vec<Param>,
    pub body: Expr,
    pub body_nodes: usize,
    pub origin: CalleeOrigin,
    pub flags: CalleeFlags,
    pub takes_apart_params: Vec<bool>,
    pub projection_path: Option<Vec<String>>,
}

type ForeignCache = HashMap<String, HashMap<String, Option<Rc<Callee>>>>;

/// Per-round unified lookup of same-module, built-in, and external-projection
/// candidates.
pub(in crate::opt) struct CallLookup<'a> {
    pub module: &'a str,
    pub own_is_builtin: bool,
    generics: Generics<'a>,
    builtin: &'a dyn Fn(&str) -> bool,
    max_callee_nodes: usize,
    own: HashMap<String, Rc<Callee>>,
    foreign: RefCell<ForeignCache>,
}

impl<'a> CallLookup<'a> {
    pub(crate) fn new(
        module_name: &'a str,
        items: &[Item],
        ctx: &'a OptimizeContext<'a>,
        budget: InlineBudget,
        cost_enabled: bool,
    ) -> Self {
        let max_callee_nodes = if cost_enabled {
            budget.max_callee_nodes as usize
        } else {
            0
        };
        let own_is_builtin = (ctx.builtin)(module_name);
        let own = collect_own_candidates(
            module_name,
            items,
            ctx.exported,
            own_is_builtin,
            max_callee_nodes,
        );
        Self {
            module: module_name,
            own_is_builtin,
            generics: ctx.generics,
            builtin: ctx.builtin,
            max_callee_nodes,
            own,
            foreign: RefCell::default(),
        }
    }

    /// Constructs a lookup containing only external built-ins and cross-module
    /// projection summaries (used when simplifying materialized evaluator IR).
    pub(super) fn foreign_only(
        module_name: &'a str,
        generics: Generics<'a>,
        builtin: &'a dyn Fn(&str) -> bool,
    ) -> Self {
        Self {
            module: module_name,
            own_is_builtin: builtin(module_name),
            generics,
            builtin,
            max_callee_nodes: 0,
            own: HashMap::new(),
            foreign: RefCell::default(),
        }
    }

    pub(super) fn get(&self, module: &str, name: &str) -> Option<Rc<Callee>> {
        if module == self.module {
            return self.own.get(name).cloned();
        }
        if let Some(cached) = self
            .foreign
            .borrow()
            .get(module)
            .and_then(|by_name| by_name.get(name))
        {
            return cached.clone();
        }
        let is_builtin = (self.builtin)(module);
        let found = (self.generics)(module, name)
            .and_then(|g| foreign_callee(module, name, is_builtin, g, self.max_callee_nodes))
            .map(Rc::new);
        self.foreign
            .borrow_mut()
            .entry(module.to_owned())
            .or_default()
            .insert(name.to_owned(), found.clone());
        found
    }

    #[cfg(test)]
    pub(in crate::opt) fn contains(&self, module: &str, name: &str) -> bool {
        self.get(module, name).is_some()
    }

    /// Returns the field-read path of `(module, name)` when it is a known
    /// projection (same-module body, built-in body, or exported cross-module
    /// `Projection` summary).
    pub(crate) fn projection_path(&self, module: &str, name: &str) -> Option<Vec<String>> {
        self.get(module, name)
            .and_then(|c| c.projection_path.clone())
    }
}

fn collect_takes_apart(params: &[Param], body: &Expr, enabled: bool) -> Vec<bool> {
    if !enabled {
        return Vec::new();
    }
    params
        .iter()
        .map(|p| matches!(&p.pat, Pat::Bind(x) if takes_apart(body, x)))
        .collect()
}

fn foreign_callee(
    module: &str,
    name: &str,
    is_builtin: bool,
    generic: Generic,
    max_callee_nodes: usize,
) -> Option<Callee> {
    if !is_builtin {
        let summary = generic.projection?;
        let path = summary.path.clone();
        let (type_params, params, body) = inline::summarized(&summary);
        let body_nodes = size(&body);
        let mut flags = CalleeFlags::default();
        flags.set(CalleeFlags::PROJECTION, true);
        return Some(Callee {
            type_params,
            dicts: Vec::new(),
            params,
            body,
            body_nodes,
            origin: CalleeOrigin::ExternalProjection,
            flags,
            takes_apart_params: vec![false],
            projection_path: Some(path),
        });
    }
    let Generic {
        type_params,
        dicts,
        body,
        ..
    } = generic;
    let ExprKind::Lambda { params, body } = body.into_kind() else {
        return None;
    };
    if !params
        .iter()
        .all(|p| p.stage == Stage::Pure && inline::simple(&p.pat))
    {
        return None;
    }
    let no_dicts = dicts.is_empty();
    let projection_path = no_dicts
        .then(|| projection_path_of(&params, &body))
        .flatten();
    let body_nodes = size(&body);
    let max_limit = max_callee_nodes.max(inline::SHAPED);
    if projection_path.is_none() && (body_nodes > max_limit || (!no_dicts && max_callee_nodes == 0))
    {
        return None;
    }
    if inline::calls(&body, module, name) {
        return None;
    }
    let purity = inline::analyze_purity(&body);
    if purity.has_context_barrier() {
        return None;
    }
    let is_shaped =
        no_dicts && !params.is_empty() && body_nodes <= inline::SHAPED && purity.plain_choosing();
    let is_cost = max_callee_nodes > 0
        && !params.is_empty()
        && body_nodes <= max_callee_nodes
        && purity.plain_for_cost()
        && dicts_cross_module_safe(&body, module);
    let mut flags = CalleeFlags::default();
    flags.set(CalleeFlags::PROJECTION, projection_path.is_some());
    flags.set(
        CalleeFlags::SMALL,
        no_dicts && body_nodes <= inline::SMALL && purity.plain_no_match(),
    );
    flags.set(CalleeFlags::SHAPED, is_shaped);
    flags.set(
        CalleeFlags::FORWARDING_WRAPPER,
        no_dicts && !params.is_empty() && body_nodes <= inline::WRAPPER && purity.plain_no_match(),
    );
    flags.set(CalleeFlags::COST, is_cost);
    flags.set(CalleeFlags::ENDS_IN_DATA, is_shaped && ends_in_data(&body));
    flags.set(
        CalleeFlags::ENDS_IN_TUPLE,
        is_shaped && ends_in_tuple(&body),
    );
    if !flags.any_eligible() {
        return None;
    }
    let takes_apart_params = collect_takes_apart(&params, &body, is_shaped);
    Some(Callee {
        type_params,
        dicts,
        params,
        body: *body,
        body_nodes,
        origin: CalleeOrigin::Builtin,
        flags,
        takes_apart_params,
        projection_path,
    })
}

struct OwnItemContext<'a> {
    module_name: &'a str,
    exported: &'a dyn Fn(&str) -> bool,
    own_is_builtin: bool,
    max_callee_nodes: usize,
    refs: HashMap<&'a str, usize>,
    sensitive: Vec<&'a str>,
    edges: Option<HashMap<&'a str, Vec<&'a str>>>,
}

fn collect_own_candidates(
    module_name: &str,
    items: &[Item],
    exported: &dyn Fn(&str) -> bool,
    own_is_builtin: bool,
    max_callee_nodes: usize,
) -> HashMap<String, Rc<Callee>> {
    let mut refs = HashMap::new();
    for item in items {
        item_refs(item, module_name, &mut refs);
    }
    let sensitive: Vec<&str> = items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Foreign(f) if inline::is_sensitive_foreign(f) => Some(f.name.as_str()),
            _ => None,
        })
        .collect();
    let ctx = OwnItemContext {
        module_name,
        exported,
        own_is_builtin,
        max_callee_nodes,
        refs,
        sensitive,
        edges: (max_callee_nodes > 0).then(|| module_call_edges(module_name, items)),
    };
    let mut out = HashMap::new();
    for item in items {
        if let Some((name, callee)) = classify_own_item(item, &ctx) {
            out.insert(name, Rc::new(callee));
        }
    }
    out
}

fn classify_own_item(item: &Item, ctx: &OwnItemContext<'_>) -> Option<(String, Callee)> {
    let ItemKind::Value {
        name,
        type_params,
        dicts,
        body,
        ..
    } = &item.kind
    else {
        return None;
    };
    let ExprKind::Lambda { params, body } = &body.kind else {
        return None;
    };
    if !params
        .iter()
        .all(|p| p.stage == Stage::Pure && inline::simple(&p.pat))
    {
        return None;
    }
    let no_dicts = dicts.is_empty();
    let is_exported = (ctx.exported)(name);
    let is_once_candidate = no_dicts && !is_exported && ctx.refs.get(name.as_str()) == Some(&1);
    let projection_path = no_dicts.then(|| projection_path_of(params, body)).flatten();
    let body_nodes = size(body);
    let max_limit = if is_once_candidate {
        inline::ONCE.max(ctx.max_callee_nodes)
    } else {
        ctx.max_callee_nodes.max(inline::SHAPED)
    };
    if projection_path.is_none()
        && (body_nodes > max_limit || (!no_dicts && ctx.max_callee_nodes == 0))
    {
        return None;
    }
    if inline::calls(body, ctx.module_name, name)
        || ctx
            .sensitive
            .iter()
            .any(|s| inline::calls(body, ctx.module_name, s))
    {
        return None;
    }
    let purity = inline::analyze_purity(body);
    if purity.has_context_barrier() {
        return None;
    }
    let may_be_shaped = no_dicts
        && !params.is_empty()
        && (ctx.own_is_builtin || !is_exported)
        && body_nodes <= inline::SHAPED
        && purity.plain_choosing();
    let takes_apart_params = collect_takes_apart(params, body, may_be_shaped);
    let body_ends_in_data = may_be_shaped && ends_in_data(body);
    let is_shaped = may_be_shaped && (body_ends_in_data || takes_apart_params.iter().any(|&t| t));
    let is_cost = ctx.max_callee_nodes > 0
        && !params.is_empty()
        && body_nodes <= ctx.max_callee_nodes
        && purity.plain_for_cost()
        && ctx.edges.as_ref().is_some_and(|e| !reaches_self(name, e));
    let mut flags = CalleeFlags::default();
    flags.set(
        CalleeFlags::PROJECTION,
        projection_path.is_some() && purity.plain_no_match(),
    );
    flags.set(
        CalleeFlags::SMALL,
        no_dicts && body_nodes <= inline::SMALL && purity.plain_no_match(),
    );
    flags.set(
        CalleeFlags::SINGLE_USE_PRIVATE,
        is_once_candidate && body_nodes <= inline::ONCE && purity.plain_once(),
    );
    flags.set(CalleeFlags::SHAPED, is_shaped);
    flags.set(CalleeFlags::COST, is_cost);
    flags.set(CalleeFlags::ENDS_IN_DATA, body_ends_in_data);
    flags.any_eligible().then(|| {
        (
            name.clone(),
            Callee {
                type_params: type_params.clone(),
                dicts: dicts.clone(),
                params: params.clone(),
                body: (**body).clone(),
                body_nodes,
                origin: CalleeOrigin::SameModule,
                flags,
                takes_apart_params,
                projection_path,
            },
        )
    })
}

fn item_refs<'a>(item: &'a Item, module: &str, out: &mut HashMap<&'a str, usize>) {
    match &item.kind {
        ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
            count_refs(body, module, out);
        }
        ItemKind::Instance { methods, .. } => {
            for (_, m) in methods {
                count_refs(m, module, out);
            }
        }
        _ => {}
    }
}

fn count_refs<'a>(e: &'a Expr, module: &str, out: &mut HashMap<&'a str, usize>) {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        if let ExprKind::Global {
            module: m, name, ..
        } = &cur.kind
            && m == module
        {
            *out.entry(name.as_str()).or_default() += 1;
        }
        cur.each_child(&mut |c| stack.push(c));
    }
}

fn module_call_edges<'a>(module_name: &str, items: &'a [Item]) -> HashMap<&'a str, Vec<&'a str>> {
    let mut edges: HashMap<&'a str, Vec<&'a str>> = HashMap::new();
    for item in items {
        if let ItemKind::Value { name, body, .. } = &item.kind {
            let mut callees = Vec::new();
            collect_own_callees(body, module_name, &mut callees);
            edges.insert(name.as_str(), callees);
        }
    }
    edges
}

fn collect_own_callees<'a>(e: &'a Expr, module: &str, out: &mut Vec<&'a str>) {
    let mut stack = vec![e];
    let mut children = Vec::new();
    while let Some(cur) = stack.pop() {
        if let ExprKind::Global {
            module: m, name, ..
        } = &cur.kind
            && m == module
            && !out.contains(&name.as_str())
        {
            out.push(name.as_str());
        }
        cur.each_child(&mut |c| children.push(c));
        stack.extend(children.drain(..).rev());
    }
}

fn reaches_self(start: &str, edges: &HashMap<&str, Vec<&str>>) -> bool {
    let mut visited = HashSet::new();
    let mut stack: Vec<&str> = edges.get(start).cloned().unwrap_or_default();
    while let Some(cur) = stack.pop() {
        if cur == start {
            return true;
        }
        if visited.insert(cur)
            && let Some(next) = edges.get(cur)
        {
            stack.extend(next.iter().copied());
        }
    }
    false
}

fn dicts_cross_module_safe(e: &Expr, owner_module: &str) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        let mut ok = true;
        let mut check_dict = |d: &Dict| {
            d.each_global(&mut |is_instance, m, _| {
                if !is_instance && m == owner_module {
                    ok = false;
                }
            });
        };
        match &cur.kind {
            ExprKind::Method { dict, .. } => check_dict(dict),
            ExprKind::Dicts(_, dicts) => dicts.iter().for_each(&mut check_dict),
            _ => {}
        }
        if !ok {
            return false;
        }
        cur.each_child(&mut |c| stack.push(c));
    }
    true
}
