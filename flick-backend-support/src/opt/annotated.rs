//! Local release passes for typed targets that specialize the program themselves.

use flick_ir::{ItemKind, Module, OptimizeMode};

use super::cost::{CostRound, InlineWorkState, ItemMode};
use super::{ModuleInlineStats, OptimizeContext, STEPS, simplify_with};
use crate::ownership::reconcile_module_ownership;

/// Optimize only explicit speed and size requests. The target still owns
/// reachability and specialization, so leave the set of definitions intact.
/// The context supplies arities for both local and imported definitions.
pub fn optimize_annotated(module: &mut Module, ctx: &OptimizeContext<'_>) {
    let round = CostRound::new(&module.name, &module.items, ctx, true);
    let mut work = InlineWorkState::default();
    let mut stats = ModuleInlineStats::default();
    let mut fresh = 0;
    for item in &mut module.items {
        let ItemKind::Value {
            name,
            optimize,
            body,
            ..
        } = &mut item.kind
        else {
            continue;
        };
        if !matches!(optimize, Some(OptimizeMode::Speed | OptimizeMode::Size)) {
            continue;
        }
        simplify_with(body, ctx.arity, ctx.lang, true);
        for _ in 0..STEPS {
            if !round.run_body(
                body,
                ItemMode::Value(*optimize),
                Some(name),
                ctx,
                ctx.instances,
                ctx.arity,
                true,
                &mut fresh,
                &mut stats,
                &mut work,
                None,
            ) {
                break;
            }
            simplify_with(body, ctx.arity, ctx.lang, true);
        }
    }
    if !module.exports.ownership_evidence.is_empty()
        || module.exports.values.iter().any(|v| v.ownership.is_some())
    {
        reconcile_module_ownership(module);
    }
}
