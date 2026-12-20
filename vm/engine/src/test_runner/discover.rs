//! Test tree discovery and selection-time cold->flat leaf node marshaling.

use flick_vm_core::flat::{
    FlatHeap, FlatVal, MarshalInState, MarshalOutState, export_value, import_value,
};
use flick_vm_core::{Error, Heap, Value};
use flick_vm_stdlib::test_helpers::{
    self, DiscoveredTest, LeafKind, PlannedCase, SelectionPlan, TestRunOptions,
};

fn import_node_slot(
    cold: &mut Heap,
    flat: &mut FlatHeap,
    node: &Value,
    slot: usize,
    in_st: &mut MarshalInState,
    to_drop: &mut Vec<Value>,
) -> Result<FlatVal, Error> {
    let val = cold.project(node, slot)?;
    let fv = import_value(cold, flat, &val, in_st);
    to_drop.push(val);
    fv
}

pub(super) enum FlatLeafNode {
    Pure(FlatVal),
    Effect(FlatVal),
    Clock(FlatVal),
    Property { gen_fn: FlatVal, check_fn: FlatVal },
}

pub(super) struct FlatDiscoveredCase {
    pub(super) name: String,
    pub(super) place: Option<String>,
    pub(super) timeout_ms: Option<f64>,
    pub(super) leaf: FlatLeafNode,
}

pub(super) enum FlatPlannedCase {
    Skip(String),
    Run(FlatDiscoveredCase),
}

pub(super) enum PlannedOrForbidden {
    ForbiddenOnly(Vec<String>),
    Run(Vec<FlatPlannedCase>),
}

pub(super) fn discover_on_cold(
    flat: &mut FlatHeap,
    suite_module: &str,
    tests_val: FlatVal,
    skip_groups: &[&str],
    default_timeout_ms: Option<f64>,
) -> Result<Vec<DiscoveredTest>, Error> {
    let mut cold = Heap::new();
    let mut out_st = MarshalOutState::default();
    let cold_tests = export_value(flat, &mut cold, tests_val, &mut out_st)?;
    let res = test_helpers::discover_test_list(
        &cold,
        suite_module,
        &cold_tests,
        skip_groups,
        default_timeout_ms,
    );
    let _ = cold.drop_value(cold_tests);
    let nodes = match res {
        Ok(nodes) => nodes,
        Err(err) => {
            let _ = cold.finish();
            return Err(err);
        }
    };
    let meta: Vec<DiscoveredTest> = nodes.iter().map(|n| n.meta.clone()).collect();
    let drop_vals = nodes.into_iter().map(|n| n.node).collect();
    let _ = cold.drop_values(drop_vals);
    cold.finish()?;
    Ok(meta)
}

#[expect(
    clippy::too_many_lines,
    reason = "imports planned test leaf nodes safely"
)]
pub(super) fn plan_and_import_tests(
    flat: &mut FlatHeap,
    suite_module: &str,
    tests_val: FlatVal,
    options: TestRunOptions<'_>,
) -> Result<PlannedOrForbidden, Error> {
    let mut cold = Heap::new();
    let mut out_st = MarshalOutState::default();
    let cold_tests = export_value(flat, &mut cold, tests_val, &mut out_st)?;
    let nodes = match test_helpers::discover_test_list(
        &cold,
        suite_module,
        &cold_tests,
        options.skip_groups,
        options.default_timeout_ms,
    ) {
        Ok(nodes) => nodes,
        Err(err) => {
            let _ = cold.drop_value(cold_tests);
            let _ = cold.finish();
            return Err(err);
        }
    };
    match test_helpers::plan_test_selection(nodes, options) {
        SelectionPlan::ForbiddenOnly(marked) => {
            let _ = cold.drop_value(cold_tests);
            cold.finish()?;
            Ok(PlannedOrForbidden::ForbiddenOnly(marked))
        }
        SelectionPlan::Run(planned) => {
            let mut out = Vec::with_capacity(planned.len());
            let mut in_st = MarshalInState::default();
            let mut to_drop = Vec::new();
            let mut import_err = None;
            for item in planned {
                match item {
                    PlannedCase::Skip(name) => out.push(FlatPlannedCase::Skip(name)),
                    PlannedCase::Run(node) => {
                        if import_err.is_some() {
                            continue;
                        }
                        let name = node.meta.name;
                        let place = node.meta.place;
                        let timeout_ms = node.meta.timeout_ms;
                        let res = match node.kind {
                            LeafKind::Pure => import_node_slot(
                                &mut cold,
                                flat,
                                &node.node,
                                1,
                                &mut in_st,
                                &mut to_drop,
                            )
                            .map(FlatLeafNode::Pure),
                            LeafKind::Effect => import_node_slot(
                                &mut cold,
                                flat,
                                &node.node,
                                1,
                                &mut in_st,
                                &mut to_drop,
                            )
                            .map(FlatLeafNode::Effect),
                            LeafKind::Clock => import_node_slot(
                                &mut cold,
                                flat,
                                &node.node,
                                1,
                                &mut in_st,
                                &mut to_drop,
                            )
                            .map(FlatLeafNode::Clock),
                            LeafKind::Property => import_node_slot(
                                &mut cold,
                                flat,
                                &node.node,
                                1,
                                &mut in_st,
                                &mut to_drop,
                            )
                            .and_then(|gf| {
                                match import_node_slot(
                                    &mut cold,
                                    flat,
                                    &node.node,
                                    2,
                                    &mut in_st,
                                    &mut to_drop,
                                ) {
                                    Ok(cf) => Ok(FlatLeafNode::Property {
                                        gen_fn: gf,
                                        check_fn: cf,
                                    }),
                                    Err(err) => {
                                        let _ = flat.drop_val(gf);
                                        Err(err)
                                    }
                                }
                            }),
                        };
                        match res {
                            Ok(leaf) => out.push(FlatPlannedCase::Run(FlatDiscoveredCase {
                                name,
                                place,
                                timeout_ms,
                                leaf,
                            })),
                            Err(err) => import_err = Some(err),
                        }
                    }
                }
            }
            let _ = cold.drop_values(to_drop);
            let _ = cold.drop_value(cold_tests);
            let _ = cold.finish();
            if let Some(err) = import_err {
                drop_planned_cases(flat, out);
                return Err(err);
            }
            Ok(PlannedOrForbidden::Run(out))
        }
    }
}

pub(super) fn drop_planned_cases(flat: &mut FlatHeap, items: Vec<FlatPlannedCase>) {
    let mut vals = Vec::new();
    for item in items {
        if let FlatPlannedCase::Run(case) = item {
            match case.leaf {
                FlatLeafNode::Pure(v) | FlatLeafNode::Effect(v) | FlatLeafNode::Clock(v) => {
                    vals.push(v);
                }
                FlatLeafNode::Property { gen_fn, check_fn } => {
                    vals.push(gen_fn);
                    vals.push(check_fn);
                }
            }
        }
    }
    let _ = flat.drop_values(vals);
}
