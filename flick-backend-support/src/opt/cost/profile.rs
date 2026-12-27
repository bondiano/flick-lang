//! VM-profile-guided [`InlineCost`] adapter prioritizing hot call sites within
//! a fixed code-growth budget (`#2565`).

use std::cmp::Reverse;

use flick_ir::vm_profile::ValidatedVmProfile;

use crate::ir::{Expr, Item, ItemKind};
use crate::opt::transient::TransientCaps;

use super::decision::parse_raw_call;
use super::{CostScope, InlineBudget, InlineCost, InlineWorkBudget, NoInlineCost};

/// Default minimum observed VM calls before a call site receives a positive
/// profile-guided inlining priority bonus.
pub const DEFAULT_MIN_HOT_CALLS: u64 = 16;

/// Wraps an [`InlineCost`] model with a validated [`ValidatedVmProfile`] so hot
/// call sites receive priority within a fixed [`InlineBudget`].
///
/// Cold call sites with `0` observed calls in a matched profile are deprioritized
/// so code-growth budgets are spent on hot sites first. Unmatched or stale
/// entries fall back transparently to `inner`.
pub struct ProfileInlineCost<'a> {
    profile: &'a ValidatedVmProfile,
    inner: &'a dyn InlineCost,
    budget: InlineBudget,
    work_budget: InlineWorkBudget,
    min_hot_calls: u64,
}

impl<'a> ProfileInlineCost<'a> {
    /// Creates a profile-guided cost wrapper over `NoInlineCost` with `budget`.
    #[must_use]
    pub fn new(profile: &'a ValidatedVmProfile, budget: InlineBudget) -> Self {
        Self {
            profile,
            inner: &NoInlineCost,
            budget,
            work_budget: InlineWorkBudget::default(),
            min_hot_calls: DEFAULT_MIN_HOT_CALLS,
        }
    }

    /// Creates a profile-guided wrapper delegating baseline savings to `inner`.
    #[must_use]
    pub fn wrapping(profile: &'a ValidatedVmProfile, inner: &'a dyn InlineCost) -> Self {
        Self {
            profile,
            inner,
            budget: inner.budget(),
            work_budget: inner.work_budget(),
            min_hot_calls: DEFAULT_MIN_HOT_CALLS,
        }
    }

    /// Overrides the minimum observed call count threshold for hot prioritization.
    #[must_use]
    pub const fn with_min_hot_calls(mut self, calls: u64) -> Self {
        self.min_hot_calls = calls;
        self
    }

    /// Overrides the speculative work budget independently of code-growth budget.
    #[must_use]
    pub const fn with_work_budget(mut self, work_budget: InlineWorkBudget) -> Self {
        self.work_budget = work_budget;
        self
    }
}

impl InlineCost for ProfileInlineCost<'_> {
    fn is_enabled(&self) -> bool {
        (self.profile.usable && !self.profile.matched.is_empty()) || self.inner.is_enabled()
    }

    fn budget(&self) -> InlineBudget {
        self.budget
    }

    fn work_budget(&self) -> InlineWorkBudget {
        self.work_budget
    }

    fn item_hotness_weight(&self, module: &str, name: &str) -> u64 {
        if self.profile.usable {
            self.profile.hotness_score(module, name)
        } else {
            self.inner.item_hotness_weight(module, name)
        }
    }

    fn call_hotness_weight(
        &self,
        callee_module: &str,
        callee_name: &str,
        scope: &CostScope<'_>,
    ) -> u64 {
        if self.profile.usable && self.profile.function(callee_module, callee_name).is_some() {
            self.profile.call_count(callee_module, callee_name)
        } else {
            self.inner
                .call_hotness_weight(callee_module, callee_name, scope)
        }
    }

    fn may_save_boundary(&self, call: &Expr, scope: &CostScope<'_>) -> bool {
        if self.profile.usable
            && let Some(raw) = parse_raw_call(call)
            && let Some(func) = self.profile.function(raw.module, raw.name)
        {
            if func.call_count >= self.min_hot_calls {
                return true;
            }
            if func.call_count == 0 {
                return false;
            }
        }
        self.inner.may_save_boundary(call, scope)
    }

    fn boundary_savings(&self, call: &Expr, inlined: &Expr, scope: &CostScope<'_>) -> u32 {
        let base = self.inner.boundary_savings(call, inlined, scope);
        if self.profile.usable
            && let Some(raw) = parse_raw_call(call)
            && let Some(func) = self.profile.function(raw.module, raw.name)
        {
            if func.call_count >= self.min_hot_calls {
                let bonus = (64 - func.call_count.leading_zeros()).clamp(1, 64);
                return base.saturating_add(bonus);
            }
            if func.call_count == 0 {
                return 0;
            }
        }
        base
    }

    fn specialize_prim_classes(&self) -> bool {
        self.inner.specialize_prim_classes()
    }

    fn transient_caps(&self) -> TransientCaps {
        self.inner.transient_caps()
    }
}

/// Computes a deterministic item visitation order sorted stably by descending
/// [`InlineCost::item_hotness_weight`]. When weights are uniform (no profile),
/// returns exact source order `0..items.len()`.
pub(in crate::opt) fn item_visitation_order(
    module_name: &str,
    items: &[Item],
    inline_cost: &dyn InlineCost,
) -> Vec<usize> {
    let mut order: Vec<usize> = (0..items.len()).collect();
    let weights: Vec<u64> = items
        .iter()
        .map(|item| match &item.kind {
            ItemKind::Value { name, .. } => inline_cost.item_hotness_weight(module_name, name),
            _ => 0,
        })
        .collect();
    if weights
        .iter()
        .all(|&w| w == weights.first().copied().unwrap_or(0))
    {
        return order;
    }
    order.sort_by_key(|&idx| (Reverse(weights[idx]), idx));
    order
}

#[cfg(all(test, feature = "typed-ir"))]
mod tests {
    use std::collections::BTreeMap;

    use flick_ir::vm_profile::{
        FunctionProfile, FunctionProfileEntry, ProfileIdentity, TargetAssumptions, VmProfile,
        VmProfileHeader, compute_modules_body_hashes,
    };
    use flick_ir::{
        Arith, BinOp, Exports, Expr, ExprKind, FileId, Initialization, IrType, Item, ItemKind, Lit,
        Module, Num, Param, Pat, Program, Span, Stage, TypeRef, VERSION,
    };

    use crate::Known;
    use crate::opt::eval::EvalConfig;
    use crate::opt::{InlineBudget, InlineCost, NoInlineCost, OptimizeContext, optimize_with_cost};

    use super::ProfileInlineCost;

    fn sp() -> Span {
        Span::new(FileId::new(0), 0, 0)
    }

    fn int_ty() -> TypeRef {
        TypeRef::new(IrType::Named {
            module: "Core".into(),
            name: "Int".into(),
            args: Vec::new(),
        })
    }

    fn e(kind: ExprKind) -> Expr {
        Expr::with_ty(kind, sp(), Some(int_ty()))
    }

    fn medium_callee(name: &str) -> Item {
        // 13+ IR nodes so it exceeds the small fast-path (<= 8 nodes) and goes
        // through the cost-driven trial path governed by `max_module_growth`.
        let x = || e(ExprKind::Local("x".into()));
        let add = |a, b| {
            e(ExprKind::Binary(
                BinOp::Arith(Arith::Add, Num::Int),
                Box::new(a),
                Box::new(b),
            ))
        };
        let sum = add(
            add(
                add(x(), e(ExprKind::Lit(Lit::Int(1)))),
                add(x(), e(ExprKind::Lit(Lit::Int(2)))),
            ),
            e(ExprKind::Lit(Lit::Int(3))),
        );
        Item {
            kind: ItemKind::Value {
                name: name.into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                optimize: None,
                body: e(ExprKind::Lambda {
                    params: vec![Param {
                        pat: Pat::Bind("x".into()),
                        stage: Stage::Pure,
                        ty: Some(int_ty()),
                        binder_types: Vec::new(),
                    }],
                    body: Box::new(sum),
                }),
            },
            span: sp(),
        }
    }

    fn caller_of(name: &str, callee: &str) -> Item {
        let call = e(ExprKind::App {
            func: Box::new(e(ExprKind::Global {
                module: "M".into(),
                name: callee.into(),
                type_args: Vec::new(),
            })),
            arg: Box::new(e(ExprKind::Local("n".into()))),
            stage: Stage::Pure,
            arg_first: false,
        });
        Item {
            kind: ItemKind::Value {
                name: name.into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                optimize: None,
                body: e(ExprKind::Lambda {
                    params: vec![Param {
                        pat: Pat::Bind("n".into()),
                        stage: Stage::Pure,
                        ty: Some(int_ty()),
                        binder_types: Vec::new(),
                    }],
                    body: Box::new(call),
                }),
            },
            span: sp(),
        }
    }

    fn build_module() -> Module {
        Module {
            name: "M".into(),
            items: vec![
                medium_callee("cold_work"),
                medium_callee("hot_work"),
                // Cold caller intentionally comes FIRST in source order.
                caller_of("cold_caller", "cold_work"),
                caller_of("hot_caller", "hot_work"),
            ],
            types: Vec::new(),
            preambles: Vec::new(),
            labels: BTreeMap::new(),
            initialization: Initialization::default(),
            records: BTreeMap::new(),
            package: None,
            exports: Exports::default(),
            builtin: false,
        }
    }

    fn has_call_to(item: &Item, target: &str) -> bool {
        let mut found = false;
        item.each_body(&mut |body| {
            body.walk_preorder(&mut |node| {
                if let ExprKind::Global { name, .. } = &node.kind
                    && name == target
                {
                    found = true;
                }
            });
        });
        found
    }

    #[test]
    fn profile_inline_cost_prioritizes_hot_caller_within_fixed_growth_budget() {
        let mut module = build_module();
        let program = Program {
            ir_version: VERSION.into(),
            compiler: "0.5.0".into(),
            files: vec!["M.fl".into()],
            modules: vec![module.clone()],
            lang: Vec::new(),
        };
        let hashes = compute_modules_body_hashes([&module]);
        let mut raw_profile = VmProfile::new(VmProfileHeader::new(
            "0.5.0",
            TargetAssumptions::default(),
            "inline-test",
            "M",
            "hot_caller",
        ));
        for (name, calls) in [
            ("cold_work", 0u64),
            ("cold_caller", 0u64),
            ("hot_work", 10_000u64),
            ("hot_caller", 10_000u64),
        ] {
            raw_profile.entries.push(FunctionProfileEntry {
                identity: ProfileIdentity {
                    module: "M".into(),
                    name: name.into(),
                    ordinal: 0,
                    body_hash: hashes[&("M".into(), name.into())].clone(),
                },
                counts: FunctionProfile {
                    call_count: calls,
                    ..FunctionProfile::default()
                },
            });
        }
        let validated = raw_profile.validate_against_program(&program);
        assert_eq!(validated.matched_count(), 4);

        // Tight growth budget large enough for exactly ONE medium callee (~15 nodes).
        let budget = InlineBudget {
            max_callee_nodes: 32,
            max_call_growth: 20,
            max_module_growth: 18,
        };
        let cost = ProfileInlineCost::new(&validated, budget);
        let lang = Known::of(&[]);
        let eval_cfg = EvalConfig::default();
        let exported = |_: &str| true;
        let generics = |_: &str, _: &str| None;
        let arity = |_: &str, _: &str| None;
        let builtin = |_: &str| false;
        let mut ctx =
            OptimizeContext::minimal(&exported, &generics, &arity, &lang, &builtin, &eval_cfg);
        ctx.inline_cost = &cost;

        let report = optimize_with_cost(&mut module, &ctx);
        assert!(report.inline.calls_inlined >= 1);
        assert!(report.inline.inline_node_growth <= budget.max_module_growth);

        let cold_caller = module
            .items
            .iter()
            .find(|i| matches!(&i.kind, ItemKind::Value { name, .. } if name == "cold_caller"))
            .expect("cold_caller");
        let hot_caller = module
            .items
            .iter()
            .find(|i| matches!(&i.kind, ItemKind::Value { name, .. } if name == "hot_caller"))
            .expect("hot_caller");
        assert!(
            !has_call_to(hot_caller, "hot_work"),
            "hot_work must be inlined into hot_caller"
        );
        assert!(
            has_call_to(cold_caller, "cold_work"),
            "cold_work must remain uninlined so fixed budget stays with hot_caller"
        );

        // Without a profile (`NoInlineCost`), neither medium callee is speculatively inlined.
        let mut baseline = build_module();
        let base_ctx =
            OptimizeContext::minimal(&exported, &generics, &arity, &lang, &builtin, &eval_cfg);
        let base_report = optimize_with_cost(&mut baseline, &base_ctx);
        assert_eq!(base_report.inline.calls_inlined, 0);
        assert!(!NoInlineCost.is_enabled());
    }
}
