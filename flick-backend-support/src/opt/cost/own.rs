//! The functions of the module itself that a call may be expanded to.

use std::cell::OnceCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::ir::{Expr, ExprKind, Item, ItemKind, Param, Stage};
use flick_ir::{InlineHint, OptimizeMode};

use super::candidates::{
    Callee, CalleeOrigin, DeclineReason, FlagInputs, LookupEntry, collect_takes_apart,
    compute_flags,
};
use super::helpers::{item_refs, module_call_edges, reaches_self};
use super::shape_signal::ends_in_tuple;
use crate::opt::inline;
use crate::opt::known::ends_in_data;
use crate::opt::project::path as projection_path_of;
use crate::opt::walk::size;

struct OwnItemContext<'a> {
    module_name: &'a str,
    exported: &'a dyn Fn(&str) -> bool,
    cost_callee_nodes: usize,
    always_callee_nodes: usize,
    refs: HashMap<&'a str, usize>,
    sensitive: Vec<&'a str>,
    items: &'a [Item],
    edges: OnceCell<HashMap<&'a str, Vec<&'a str>>>,
}

impl OwnItemContext<'_> {
    fn reaches_self(&self, name: &str) -> bool {
        let edges = || module_call_edges(self.module_name, self.items);
        reaches_self(name, self.edges.get_or_init(edges))
    }

    /// The most nodes of a candidate; `large` is one used once, or with cases.
    fn limit(&self, large: bool, is_always: bool) -> usize {
        let always = if is_always {
            self.always_callee_nodes
        } else {
            0
        };
        let shaped = if large { inline::ONCE } else { inline::SHAPED };
        self.cost_callee_nodes.max(shaped).max(always)
    }
}

pub(super) fn collect_own_candidates(
    module_name: &str,
    items: &[Item],
    exported: &dyn Fn(&str) -> bool,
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
    let ctx = OwnItemContext {
        module_name,
        exported,
        cost_callee_nodes,
        always_callee_nodes,
        refs,
        sensitive,
        items,
        edges: OnceCell::new(),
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
    if inline::calls(body, ctx.module_name, name) || (is_always && ctx.reaches_self(name)) {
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
        optimize,
        body,
        ..
    } = &item.kind
    else {
        return None;
    };
    let hint = *hint;
    if hint == Some(InlineHint::Never) || *optimize == Some(OptimizeMode::None) {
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
    let hinted = hint.is_some();
    let may_take_apart =
        no_dicts && !params.is_empty() && body_nodes <= inline::ONCE && purity.plain_choosing();
    let takes_apart_params = collect_takes_apart(params, body, may_take_apart);
    let has_cases = takes_apart_params.contains(&true) && !ctx.reaches_self(name);
    let max_limit = ctx.limit(is_once_candidate || has_cases, is_always);
    if projection_path.is_none()
        && (body_nodes > max_limit || (!no_dicts && ctx.cost_callee_nodes == 0 && !is_always))
    {
        return decline(if body_nodes > max_limit {
            DeclineReason::Oversized
        } else {
            DeclineReason::Ineligible
        });
    }
    let may_be_shaped = may_take_apart && (!is_exported || hinted) && body_nodes <= inline::SHAPED;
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
        has_cases,
        cost_callee_nodes: ctx.cost_callee_nodes,
        always_callee_nodes: ctx.always_callee_nodes,
        cost_and_always_safe: (ctx.cost_callee_nodes > 0 || is_always) && !ctx.reaches_self(name),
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
