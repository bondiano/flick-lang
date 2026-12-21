//! Unified candidate discovery and recursion/visibility/purity guards for
//! release call-site inlining.
//!
//! Combines same-module functions, built-in generics, externally `@inline`-
//! hinted functions, and cross-module projection summaries into a single
//! per-round lookup table backed by `Rc` so call-site inspection never clones
//! callee ASTs unless an expansion or trial is actually taken.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::ir::{Expr, ExprKind, Item, ItemKind, Param, Pat, Stage};
use flick_ir::InlineHint;

use super::helpers::{dicts_cross_module_safe, item_refs, module_call_edges, reaches_self};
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
    ExternalHinted,
    ExternalProjection,
}

/// Why a hinted or `@inline never` callee was statically declined.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum DeclineReason {
    HintNever,
    Recursive,
    Ineligible,
    Oversized,
}

/// Entry cached in [`CallLookup`] for a `(module, name)` pair.
#[derive(Clone)]
pub(super) enum LookupEntry {
    Candidate(Rc<Callee>),
    Declined(DeclineReason),
}

/// Compact bitset of static policy eligibility flags precomputed once per callee.
#[derive(Clone, Copy, Default)]
pub(super) struct CalleeFlags(u16);

impl CalleeFlags {
    const PROJECTION: u16 = 1 << 0;
    const SMALL: u16 = 1 << 1;
    const SINGLE_USE_PRIVATE: u16 = 1 << 2;
    const SHAPED: u16 = 1 << 3;
    const FORWARDING_WRAPPER: u16 = 1 << 4;
    const COST: u16 = 1 << 5;
    const ALWAYS: u16 = 1 << 6;
    const ENDS_IN_DATA: u16 = 1 << 7;
    const ENDS_IN_TUPLE: u16 = 1 << 8;
    const POLICY_MASK: u16 = Self::PROJECTION
        | Self::SMALL
        | Self::SINGLE_USE_PRIVATE
        | Self::SHAPED
        | Self::FORWARDING_WRAPPER
        | Self::COST
        | Self::ALWAYS;

    fn set(&mut self, bit: u16, on: bool) {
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

    pub(super) fn is_always(self) -> bool {
        self.0 & Self::ALWAYS != 0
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

/// Unified pure candidate callee shared across fast-path, shape-driven,
/// `@inline always`, and target-cost call-site decisions.
pub(super) struct Callee {
    pub type_params: Vec<String>,
    pub dicts: Vec<String>,
    pub params: Vec<Param>,
    pub body: Expr,
    pub body_nodes: usize,
    pub origin: CalleeOrigin,
    pub inline: Option<InlineHint>,
    pub flags: CalleeFlags,
    pub takes_apart_params: Vec<bool>,
    pub projection_path: Option<Vec<String>>,
}

type ForeignCache = HashMap<String, HashMap<String, Option<LookupEntry>>>;

/// Per-round unified lookup of same-module, built-in, externally hinted, and
/// external-projection candidates.
pub(in crate::opt) struct CallLookup<'a> {
    pub module: &'a str,
    pub own_is_builtin: bool,
    generics: Generics<'a>,
    builtin: &'a dyn Fn(&str) -> bool,
    cost_callee_nodes: usize,
    always_callee_nodes: usize,
    own: HashMap<String, LookupEntry>,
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
        let always_callee_nodes = budget.max_callee_nodes as usize;
        let cost_callee_nodes = if cost_enabled { always_callee_nodes } else { 0 };
        let own_is_builtin = (ctx.builtin)(module_name);
        let own = collect_own_candidates(
            module_name,
            items,
            ctx.exported,
            own_is_builtin,
            cost_callee_nodes,
            always_callee_nodes,
        );
        Self {
            module: module_name,
            own_is_builtin,
            generics: ctx.generics,
            builtin: ctx.builtin,
            cost_callee_nodes,
            always_callee_nodes,
            own,
            foreign: RefCell::default(),
        }
    }

    /// Constructs a lookup containing only external built-ins, externally
    /// hinted bodies, and cross-module projection summaries (used when
    /// simplifying materialized evaluator IR).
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
            cost_callee_nodes: 0,
            always_callee_nodes: 0,
            own: HashMap::new(),
            foreign: RefCell::default(),
        }
    }

    pub(super) fn lookup(&self, module: &str, name: &str) -> Option<LookupEntry> {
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
        let found = (self.generics)(module, name).and_then(|g| {
            foreign_callee(
                module,
                name,
                is_builtin,
                g,
                self.cost_callee_nodes,
                self.always_callee_nodes,
            )
        });
        self.foreign
            .borrow_mut()
            .entry(module.to_owned())
            .or_default()
            .insert(name.to_owned(), found.clone());
        found
    }

    pub(super) fn get(&self, module: &str, name: &str) -> Option<Rc<Callee>> {
        match self.lookup(module, name) {
            Some(LookupEntry::Candidate(c)) => Some(c),
            _ => None,
        }
    }

    #[cfg(test)]
    pub(in crate::opt) fn contains(&self, module: &str, name: &str) -> bool {
        self.get(module, name).is_some()
    }

    /// Returns the field-read path of `(module, name)` when it is a known
    /// projection (same-module body, built-in/hinted body, or exported
    /// cross-module `Projection` summary) and not suppressed by `@inline never`.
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

fn external_projection_entry(summary: &flick_ir::Projection) -> LookupEntry {
    let path = summary.path.clone();
    let (type_params, params, body) = inline::summarized(summary);
    let body_nodes = size(&body);
    let mut flags = CalleeFlags::default();
    flags.set(CalleeFlags::PROJECTION, true);
    LookupEntry::Candidate(Rc::new(Callee {
        type_params,
        dicts: Vec::new(),
        params,
        body,
        body_nodes,
        origin: CalleeOrigin::ExternalProjection,
        inline: None,
        flags,
        takes_apart_params: vec![false],
        projection_path: Some(path),
    }))
}

#[expect(
    clippy::struct_excessive_bools,
    reason = "internal flag builder inputs"
)]
struct FlagInputs {
    no_dicts: bool,
    has_params: bool,
    has_projection: bool,
    is_once_candidate: bool,
    body_nodes: usize,
    purity: inline::PuritySummary,
    allow_wrapper: bool,
    is_always: bool,
    is_shaped: bool,
    ends_in_data: bool,
    ends_in_tuple: bool,
    cost_callee_nodes: usize,
    always_callee_nodes: usize,
    cost_and_always_safe: bool,
}

fn compute_flags(inp: &FlagInputs) -> CalleeFlags {
    let mut flags = CalleeFlags::default();
    flags.set(
        CalleeFlags::PROJECTION,
        inp.has_projection && inp.purity.plain_no_match(),
    );
    flags.set(
        CalleeFlags::SMALL,
        inp.no_dicts && inp.body_nodes <= inline::SMALL && inp.purity.plain_no_match(),
    );
    flags.set(
        CalleeFlags::SINGLE_USE_PRIVATE,
        inp.is_once_candidate && inp.body_nodes <= inline::ONCE && inp.purity.plain_once(),
    );
    flags.set(CalleeFlags::SHAPED, inp.is_shaped);
    flags.set(
        CalleeFlags::FORWARDING_WRAPPER,
        inp.allow_wrapper
            && inp.no_dicts
            && inp.has_params
            && inp.body_nodes <= inline::WRAPPER
            && inp.purity.plain_no_match(),
    );
    flags.set(
        CalleeFlags::COST,
        inp.cost_callee_nodes > 0
            && inp.has_params
            && inp.body_nodes <= inp.cost_callee_nodes
            && inp.purity.plain_for_cost()
            && inp.cost_and_always_safe,
    );
    flags.set(
        CalleeFlags::ALWAYS,
        inp.is_always
            && inp.always_callee_nodes > 0
            && inp.has_params
            && inp.body_nodes <= inp.always_callee_nodes
            && inp.purity.plain_for_cost()
            && inp.cost_and_always_safe,
    );
    flags.set(CalleeFlags::ENDS_IN_DATA, inp.ends_in_data);
    flags.set(CalleeFlags::ENDS_IN_TUPLE, inp.ends_in_tuple);
    flags
}

fn foreign_callee(
    module: &str,
    name: &str,
    is_builtin: bool,
    generic: Generic,
    cost_callee_nodes: usize,
    always_callee_nodes: usize,
) -> Option<LookupEntry> {
    if generic.inline == Some(InlineHint::Never) {
        return Some(LookupEntry::Declined(DeclineReason::HintNever));
    }
    let hinted = generic.inline;
    if !is_builtin && hinted.is_none() {
        return generic.projection.as_ref().map(external_projection_entry);
    }
    let origin = if is_builtin {
        CalleeOrigin::Builtin
    } else {
        CalleeOrigin::ExternalHinted
    };
    let is_always = hinted == Some(InlineHint::Always);
    let decline = |reason| hinted.map(|_| LookupEntry::Declined(reason));
    let Generic {
        type_params,
        dicts,
        body,
        projection,
        ..
    } = generic;
    let ExprKind::Lambda { params, body } = body.into_kind() else {
        return decline(DeclineReason::Ineligible);
    };
    if !params
        .iter()
        .all(|p| p.stage == Stage::Pure && inline::simple(&p.pat))
    {
        return decline(DeclineReason::Ineligible);
    }
    if inline::calls(&body, module, name) {
        return decline(DeclineReason::Recursive);
    }
    let purity = inline::analyze_purity(&body);
    if purity.has_context_barrier() {
        return decline(DeclineReason::Ineligible);
    }
    let no_dicts = dicts.is_empty();
    let projection_path = no_dicts
        .then(|| {
            projection_path_of(&params, &body)
                .or_else(|| projection.as_ref().map(|p| p.path.clone()))
        })
        .flatten();
    let body_nodes = size(&body);
    let max_limit =
        cost_callee_nodes
            .max(inline::SHAPED)
            .max(if is_always { always_callee_nodes } else { 0 });
    if projection_path.is_none()
        && (body_nodes > max_limit || (!no_dicts && cost_callee_nodes == 0 && !is_always))
    {
        return decline(if body_nodes > max_limit {
            DeclineReason::Oversized
        } else {
            DeclineReason::Ineligible
        });
    }
    let is_shaped =
        no_dicts && !params.is_empty() && body_nodes <= inline::SHAPED && purity.plain_choosing();
    let flags = compute_flags(&FlagInputs {
        no_dicts,
        has_params: !params.is_empty(),
        has_projection: projection_path.is_some(),
        is_once_candidate: false,
        body_nodes,
        purity,
        allow_wrapper: true,
        is_always,
        is_shaped,
        ends_in_data: is_shaped && ends_in_data(&body),
        ends_in_tuple: is_shaped && ends_in_tuple(&body),
        cost_callee_nodes,
        always_callee_nodes,
        cost_and_always_safe: no_dicts || dicts_cross_module_safe(&body, module),
    });
    if !flags.any_eligible() {
        return decline(if is_always && body_nodes > always_callee_nodes {
            DeclineReason::Oversized
        } else {
            DeclineReason::Ineligible
        });
    }
    let takes_apart_params = collect_takes_apart(&params, &body, is_shaped);
    Some(LookupEntry::Candidate(Rc::new(Callee {
        type_params,
        dicts,
        params,
        body: *body,
        body_nodes,
        origin,
        inline: hinted,
        flags,
        takes_apart_params,
        projection_path,
    })))
}

struct OwnItemContext<'a> {
    module_name: &'a str,
    exported: &'a dyn Fn(&str) -> bool,
    own_is_builtin: bool,
    cost_callee_nodes: usize,
    always_callee_nodes: usize,
    refs: HashMap<&'a str, usize>,
    sensitive: Vec<&'a str>,
    edges: Option<HashMap<&'a str, Vec<&'a str>>>,
}

fn collect_own_candidates(
    module_name: &str,
    items: &[Item],
    exported: &dyn Fn(&str) -> bool,
    own_is_builtin: bool,
    cost_callee_nodes: usize,
    always_callee_nodes: usize,
) -> HashMap<String, LookupEntry> {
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
    let has_always = items.iter().any(|item| {
        matches!(
            &item.kind,
            ItemKind::Value {
                inline: Some(InlineHint::Always),
                ..
            }
        )
    });
    let ctx = OwnItemContext {
        module_name,
        exported,
        own_is_builtin,
        cost_callee_nodes,
        always_callee_nodes,
        refs,
        sensitive,
        edges: (cost_callee_nodes > 0 || has_always).then(|| module_call_edges(module_name, items)),
    };
    let mut out = HashMap::new();
    for item in items {
        if let Some((name, entry)) = classify_own_item(item, &ctx) {
            out.insert(name, entry);
        }
    }
    out
}

fn check_own_guards<'a>(
    name: &str,
    body: &'a Expr,
    is_always: bool,
    ctx: &OwnItemContext<'_>,
) -> Result<(&'a [Param], &'a Expr, inline::PuritySummary), DeclineReason> {
    let ExprKind::Lambda { params, body } = &body.kind else {
        return Err(DeclineReason::Ineligible);
    };
    if !params
        .iter()
        .all(|p| p.stage == Stage::Pure && inline::simple(&p.pat))
    {
        return Err(DeclineReason::Ineligible);
    }
    if inline::calls(body, ctx.module_name, name)
        || (is_always && ctx.edges.as_ref().is_some_and(|e| reaches_self(name, e)))
    {
        return Err(DeclineReason::Recursive);
    }
    let purity = inline::analyze_purity(body);
    if purity.has_context_barrier()
        || ctx
            .sensitive
            .iter()
            .any(|s| inline::calls(body, ctx.module_name, s))
    {
        return Err(DeclineReason::Ineligible);
    }
    Ok((params, body, purity))
}

fn classify_own_item(item: &Item, ctx: &OwnItemContext<'_>) -> Option<(String, LookupEntry)> {
    let ItemKind::Value {
        name,
        type_params,
        dicts,
        inline: hint,
        body,
        ..
    } = &item.kind
    else {
        return None;
    };
    let hint = *hint;
    if hint == Some(InlineHint::Never) {
        return Some((
            name.clone(),
            LookupEntry::Declined(DeclineReason::HintNever),
        ));
    }
    let decline = |reason| hint.map(|_| (name.clone(), LookupEntry::Declined(reason)));
    let is_always = hint == Some(InlineHint::Always);
    let (params, body, purity) = match check_own_guards(name, body, is_always, ctx) {
        Ok(ok) => ok,
        Err(reason) => return decline(reason),
    };
    let no_dicts = dicts.is_empty();
    let is_exported = (ctx.exported)(name);
    let is_once_candidate = no_dicts && !is_exported && ctx.refs.get(name.as_str()) == Some(&1);
    let projection_path = no_dicts.then(|| projection_path_of(params, body)).flatten();
    let body_nodes = size(body);
    let max_limit = if is_once_candidate {
        inline::ONCE.max(ctx.cost_callee_nodes)
    } else {
        ctx.cost_callee_nodes.max(inline::SHAPED)
    }
    .max(if is_always {
        ctx.always_callee_nodes
    } else {
        0
    });
    if projection_path.is_none()
        && (body_nodes > max_limit || (!no_dicts && ctx.cost_callee_nodes == 0 && !is_always))
    {
        return decline(if body_nodes > max_limit {
            DeclineReason::Oversized
        } else {
            DeclineReason::Ineligible
        });
    }
    let hinted = hint.is_some();
    let may_be_shaped = no_dicts
        && !params.is_empty()
        && (ctx.own_is_builtin || !is_exported || hinted)
        && body_nodes <= inline::SHAPED
        && purity.plain_choosing();
    let takes_apart_params = collect_takes_apart(params, body, may_be_shaped);
    let body_ends_in_data = may_be_shaped && ends_in_data(body);
    let is_shaped =
        may_be_shaped && (hinted || body_ends_in_data || takes_apart_params.iter().any(|&t| t));
    let flags = compute_flags(&FlagInputs {
        no_dicts,
        has_params: !params.is_empty(),
        has_projection: projection_path.is_some(),
        is_once_candidate,
        body_nodes,
        purity,
        allow_wrapper: hinted,
        is_always,
        is_shaped,
        ends_in_data: body_ends_in_data,
        ends_in_tuple: may_be_shaped && hinted && ends_in_tuple(body),
        cost_callee_nodes: ctx.cost_callee_nodes,
        always_callee_nodes: ctx.always_callee_nodes,
        cost_and_always_safe: ctx.edges.as_ref().is_some_and(|e| !reaches_self(name, e)),
    });
    if !flags.any_eligible() {
        return decline(if is_always && body_nodes > ctx.always_callee_nodes {
            DeclineReason::Oversized
        } else {
            DeclineReason::Ineligible
        });
    }
    Some((
        name.clone(),
        LookupEntry::Candidate(Rc::new(Callee {
            type_params: type_params.clone(),
            dicts: dicts.clone(),
            params: params.to_vec(),
            body: body.clone(),
            body_nodes,
            origin: CalleeOrigin::SameModule,
            inline: hint,
            flags,
            takes_apart_params,
            projection_path,
        })),
    ))
}
