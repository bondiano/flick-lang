//! Settling widened arrows, linking stage origins during unification/subsumption,
//! and stripping `Written` source-edit provenance.

use std::mem;

use crate::types::Checker;
use crate::types::ty::{
    ArrowStage, Effects, Row, Stage, Type, Written, canonicalize_fun_effects_strict,
};
use crate::types::typing::DataLift;

#[derive(Clone, Copy)]
enum StageOrigin {
    Pure,
    Runtime,
    Widened(u32),
}

fn stage_origin(effects: Option<&Effects>, stage: ArrowStage) -> StageOrigin {
    match (effects, stage) {
        (Some(e), _) => e
            .widened_from_pure
            .map_or(StageOrigin::Runtime, StageOrigin::Widened),
        (None, ArrowStage::Pure) => StageOrigin::Pure,
        (None, ArrowStage::Runtime) => StageOrigin::Runtime,
        (None, ArrowStage::Widened(id)) => StageOrigin::Widened(id),
    }
}

impl Checker<'_> {
    /// Propagates widened-from-pure stage constraints between two compared arrows.
    pub(in crate::types) fn link_arrow_stages(
        &mut self,
        left: Option<&Effects>,
        s1: ArrowStage,
        right: Option<&Effects>,
        s2: ArrowStage,
    ) {
        match (stage_origin(left, s1), stage_origin(right, s2)) {
            (StageOrigin::Widened(id), StageOrigin::Runtime)
            | (StageOrigin::Runtime, StageOrigin::Widened(id)) => {
                self.cx.forced_runtime.push(id);
            }
            (StageOrigin::Widened(a), StageOrigin::Widened(b)) if a != b => {
                self.cx.widened_links.push((a, b));
            }
            _ => {}
        }
    }

    /// Resolves every [`ArrowStage::Widened`] in `t` into its settled
    /// [`ArrowStage::Pure`] or [`ArrowStage::Runtime`] form (and canonicalizes
    /// any remaining closed-empty non-sync `effects` into `None`).
    pub(in crate::types) fn settle_arrow_stages(&self, t: &Type) -> Type {
        match t {
            Type::Fun {
                param_name,
                param,
                effects,
                stage,
                result,
            } => {
                let param = Box::new(self.settle_arrow_stages(param));
                let result = Box::new(self.settle_arrow_stages(result));
                let effects = effects.as_ref().map(|e| {
                    Box::new(Effects {
                        services: self.settle_arrow_stages(&e.services),
                        errors: self.settle_arrow_stages(&e.errors),
                        sync: e.sync,
                        direct: e.direct,
                        provides: e.provides.as_ref().map(|p| self.settle_arrow_stages(p)),
                        widened_from_pure: e.widened_from_pure,
                        written: e.written.clone(),
                    })
                });
                let (effects, stage) = canonicalize_fun_effects_strict(effects, *stage);
                let stage = match (effects.as_deref(), stage) {
                    (None, ArrowStage::Widened(id)) => {
                        if self.is_forced_runtime(id) {
                            ArrowStage::Runtime
                        } else {
                            ArrowStage::Pure
                        }
                    }
                    (_, other) => other,
                };
                Type::Fun {
                    param_name: param_name.clone(),
                    param,
                    effects,
                    stage,
                    result,
                }
            }
            other => other.map_children(&mut |c| self.settle_arrow_stages(c)),
        }
    }

    /// Settles deferred `@pure_impl` dispatches, lifts, calls, stages, and
    /// pure-stage `at_once` markers once `close_rows` has closed unused rows.
    pub(in crate::types) fn settle_widened(&mut self) {
        self.typing
            .forced_runtime
            .extend(self.cx.forced_runtime.drain(..));
        self.typing.widened_links.append(&mut self.cx.widened_links);
        self.settle_pure_impls();
        for (at, eff) in mem::take(&mut self.typing.pending_widened_calls) {
            if self.typing.pure_dispatched_apps.contains(&at) {
                continue;
            }
            match self.resolved_stage(Some(&eff)) {
                Stage::Pure => {}
                Stage::Sync => {
                    self.typing.sync.insert(at);
                }
                Stage::Runtime => {
                    self.typing.runtime.insert(at);
                }
            }
        }
        for (at, idx, eff) in mem::take(&mut self.typing.pending_widened_stages) {
            let stage = self.resolved_stage(Some(&eff));
            if let Some(modes) = self.typing.stages.get_mut(&at)
                && let Some(slot) = modes.get_mut(idx)
            {
                *slot = stage;
            }
        }
        for (at, sites) in mem::take(&mut self.typing.pending_widened_at_once) {
            let needs_at_once = sites.iter().any(|(call_range, eff)| {
                if call_range.is_some_and(|r| self.typing.pure_dispatched_apps.contains(&r)) {
                    return false;
                }
                match eff {
                    Some(e) => self.resolved_stage(Some(e)) == Stage::Runtime,
                    None => true,
                }
            });
            if needs_at_once {
                self.typing.storage_at_once.insert(at);
            }
        }
        for (at, actual, expected, hole_body) in mem::take(&mut self.typing.pending_lifts) {
            match self.plan_lift(&actual, &expected) {
                Some(DataLift::Direct(lift)) => {
                    if hole_body {
                        self.typing.hole_body_lifts.insert(at, lift);
                    } else {
                        self.typing.lifts.insert(at, lift);
                    }
                }
                Some(data_lift) => {
                    if hole_body {
                        self.typing.hole_body_data_lifts.insert(at, data_lift);
                    } else {
                        self.typing.data_lifts.insert(at, data_lift);
                        self.record_data_lift_target(at, &expected);
                    }
                }
                None => {}
            }
        }
    }
}

/// `t` without `Written` source-edit provenance on its rows and arrows.
pub(in crate::types) fn clear_written(t: &Type) -> Type {
    match t {
        Type::Fun {
            param_name,
            param,
            effects,
            stage,
            result,
        } => {
            let effects = effects.as_ref().map(|e| {
                Box::new(Effects {
                    services: clear_written(&e.services),
                    errors: clear_written(&e.errors),
                    sync: e.sync,
                    direct: e.direct,
                    provides: e.provides.as_ref().map(clear_written),
                    widened_from_pure: e.widened_from_pure,
                    written: Written::default(),
                })
            });
            let (effects, stage) = canonicalize_fun_effects_strict(effects, *stage);
            Type::Fun {
                param_name: param_name.clone(),
                param: Box::new(clear_written(param)),
                effects,
                stage,
                result: Box::new(clear_written(result)),
            }
        }
        Type::Row(row) => Type::Row(Row {
            entries: row
                .entries
                .iter()
                .map(|(l, t)| (l.clone(), clear_written(t)))
                .collect(),
            tail: row.tail.as_ref().map(|t| Box::new(clear_written(t))),
            optional: row.optional.clone(),
            written: Written::default(),
        }),
        _ => t.map_children(&mut clear_written),
    }
}
