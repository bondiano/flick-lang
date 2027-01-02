//! Unified candidate discovery and recursion/visibility/purity guards for
//! release call-site inlining.
//!
//! Combines same-module functions, built-in generics, externally `@inline`-
//! hinted functions, and cross-module projection summaries into a single
//! per-round lookup table backed by `Rc` so call-site inspection never clones
//! callee ASTs unless an expansion or trial is actually taken.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::ir::{Expr, ExprKind, Item, Param, Pat, Stage};
use flick_ir::{InlineHint, OptimizeMode};

use super::helpers::{collect_own_callees, dicts_cross_module_safe};
use super::own::collect_own_candidates;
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
    /// A function of another module without a hint: the parameters it takes
    /// apart, whose code [`CallLookup::with_cases`] reads.
    Cases(Rc<[bool]>),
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
    const CASES: u16 = 1 << 9;
    const POLICY_MASK: u16 = Self::PROJECTION
        | Self::SMALL
        | Self::SINGLE_USE_PRIVATE
        | Self::SHAPED
        | Self::FORWARDING_WRAPPER
        | Self::COST
        | Self::ALWAYS
        | Self::CASES;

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

    /// Whether a call with a known case is worth a trial.
    pub(super) fn has_cases(self) -> bool {
        self.0 & Self::CASES != 0
    }

    pub(super) fn any_eligible(self) -> bool {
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

/// Per-round unified lookup of same-module, externally `@inline`-hinted, and
/// external-projection candidates.
pub(in crate::opt) struct CallLookup<'a> {
    pub module: &'a str,
    generics: Generics<'a>,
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
        let own = collect_own_candidates(
            module_name,
            items,
            ctx.exported,
            cost_callee_nodes,
            always_callee_nodes,
        );
        Self {
            module: module_name,
            generics: ctx.generics,
            cost_callee_nodes,
            always_callee_nodes,
            own,
            foreign: RefCell::default(),
        }
    }

    /// Constructs a lookup containing only externally hinted bodies and
    /// cross-module projection summaries (used when simplifying materialized
    /// evaluator IR).
    pub(super) fn foreign_only(module_name: &'a str, generics: Generics<'a>) -> Self {
        Self {
            module: module_name,
            generics,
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
        // without a hint the code of another module is not read here, see `with_cases`
        let head = self.generics.head(module, name);
        let hinted = (head.as_ref()).is_some_and(|g| {
            g.inline.is_some_and(|hint| hint != InlineHint::Never)
                && g.optimize != Some(OptimizeMode::None)
        });
        let generic = if hinted {
            self.generics.body(module, name)
        } else {
            head
        };
        let found = generic.and_then(|g| {
            foreign_callee(
                module,
                name,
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

    /// The function `name` of another module that takes the parameters `cases`
    /// apart, read for a call that names the case of one.
    pub(super) fn with_cases(
        &self,
        module: &str,
        name: &str,
        cases: &[bool],
    ) -> Option<Rc<Callee>> {
        let generic = self.generics.body(module, name)?;
        let ExprKind::Lambda { params, body } = generic.body.into_kind() else {
            return None;
        };
        if self.comes_back(module, name, &body) {
            let mut foreign = self.foreign.borrow_mut();
            (foreign.entry(module.to_owned()).or_default()).insert(name.to_owned(), None);
            return None;
        }
        let callee = Rc::new(Callee {
            type_params: generic.type_params,
            dicts: generic.dicts,
            params,
            body_nodes: size(&body),
            body: *body,
            origin: CalleeOrigin::ExternalHinted,
            inline: None,
            flags: CalleeFlags(CalleeFlags::CASES),
            takes_apart_params: cases.to_vec(),
            projection_path: None,
        });
        let entry = Some(LookupEntry::Candidate(Rc::clone(&callee)));
        let mut foreign = self.foreign.borrow_mut();
        foreign
            .entry(module.to_owned())
            .or_default()
            .insert(name.to_owned(), entry);
        Some(callee)
    }

    /// Whether `body` of `name` calls it again through functions that are
    /// expanded too. Each of them would name a case for the next.
    fn comes_back(&self, module: &str, name: &str, body: &Expr) -> bool {
        let called = |body: &Expr| {
            let mut all = Vec::new();
            collect_own_callees(body, module, &mut all);
            all.into_iter().map(str::to_owned).collect::<Vec<_>>()
        };
        let mut seen = HashSet::new();
        let mut waiting = called(body);
        while let Some(next) = waiting.pop() {
            if next == name {
                return true;
            }
            let expanded = |g: &Generic| g.inline.is_some() || g.cases.contains(&true);
            if seen.insert(next.clone())
                && (self.generics.head(module, &next).as_ref()).is_some_and(expanded)
                && let Some(generic) = self.generics.body(module, &next)
            {
                waiting.extend(called(&generic.body));
            }
        }
        false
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

fn is_call(body: &Expr) -> bool {
    matches!(body.kind, ExprKind::App { .. })
        && matches!(body.pure_spine().0.kind, ExprKind::Global { .. })
}

pub(super) fn collect_takes_apart(params: &[Param], body: &Expr, enabled: bool) -> Vec<bool> {
    if !enabled {
        return Vec::new();
    }
    params
        .iter()
        .map(|p| matches!(&p.pat, Pat::Bind(x) if takes_apart(body, x)))
        .collect()
}

/// Which parameters the function `name` of `module` takes apart, when a call in
/// another module that names the case of one may take its code.
pub(in crate::opt) fn cases(module: &str, name: &str, params: &[Param], body: &Expr) -> Vec<bool> {
    let simple = |p: &Param| p.stage == Stage::Pure && inline::simple(&p.pat);
    let mut taken = collect_takes_apart(params, body, params.iter().all(simple));
    // a wrapper hands the known case on to the function that takes it apart
    if is_call(body) && size(body) <= inline::WRAPPER {
        taken.fill(true);
    }
    if taken.contains(&true)
        && (size(body) > inline::ONCE
            || !inline::analyze_purity(body).plain_choosing()
            || inline::calls(body, module, name))
    {
        taken.clear();
    }
    taken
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
pub(super) struct FlagInputs {
    pub no_dicts: bool,
    pub has_params: bool,
    pub has_projection: bool,
    pub is_once_candidate: bool,
    pub body_nodes: usize,
    pub purity: inline::PuritySummary,
    pub allow_wrapper: bool,
    pub is_always: bool,
    pub is_shaped: bool,
    pub ends_in_data: bool,
    pub ends_in_tuple: bool,
    pub has_cases: bool,
    pub cost_callee_nodes: usize,
    pub always_callee_nodes: usize,
    pub cost_and_always_safe: bool,
}

pub(super) fn compute_flags(inp: &FlagInputs) -> CalleeFlags {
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
    flags.set(CalleeFlags::CASES, inp.has_cases);
    flags
}

fn foreign_callee(
    module: &str,
    name: &str,
    generic: Generic,
    cost_callee_nodes: usize,
    always_callee_nodes: usize,
) -> Option<LookupEntry> {
    if generic.inline == Some(InlineHint::Never) || generic.optimize == Some(OptimizeMode::None) {
        return Some(LookupEntry::Declined(DeclineReason::HintNever));
    }
    let hinted = generic.inline;
    if hinted.is_none() {
        let cases =
            || (generic.cases.contains(&true)).then(|| LookupEntry::Cases(generic.cases.into()));
        return (generic.projection.as_ref().map(external_projection_entry)).or_else(cases);
    }
    let origin = CalleeOrigin::ExternalHinted;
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
    let takes_apart_params = if no_dicts {
        cases(module, name, &params, &body)
    } else {
        Vec::new()
    };
    let has_cases = takes_apart_params.contains(&true);
    let max_limit = cost_callee_nodes
        .max(inline::SHAPED)
        .max(if is_always { always_callee_nodes } else { 0 })
        .max(if has_cases { inline::ONCE } else { 0 });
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
        has_cases,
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
