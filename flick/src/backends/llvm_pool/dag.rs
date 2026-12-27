//! DAG dependency graph, critical-path priority, fusable `opt -> llc` matching,
//! and input/output wiring for dynamic step scheduling (`#2557`).

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

use flick_backend::{BuildResult, InputRef, Limits, ToolchainStep, validate_output_paths};

use super::exec::{Failure, failed};
use super::{JobOutput, JobSpec, StepCost, WorkLocation};
use crate::artifact::{Artifact, EXECUTABLE_CACHE_BYTES};
use crate::backends::execute::Reads;
use crate::backends::tools::llvm::{FusedPipeArgs, fusable_opt_llc};

pub(crate) struct DagPlan {
    pub(crate) order_rank: BTreeMap<usize, usize>,
    pub(crate) remaining_deps: BTreeMap<usize, usize>,
    pub(crate) dependents: BTreeMap<usize, Vec<usize>>,
    pub(crate) downstream_depth: BTreeMap<usize, usize>,
    pub(crate) fusable_pair: BTreeMap<usize, (usize, FusedPipeArgs)>,
}

impl DagPlan {
    pub(crate) fn build(
        result: &BuildResult,
        order: &[usize],
        reads: &Reads,
        allow_fusion: bool,
    ) -> Self {
        let mut order_rank = BTreeMap::new();
        let mut id_to_index: BTreeMap<&str, usize> = BTreeMap::new();
        for (rank, &idx) in order.iter().enumerate() {
            order_rank.insert(idx, rank);
            id_to_index.insert(result.steps[idx].id.as_str(), idx);
        }

        let mut remaining_deps = BTreeMap::new();
        let mut dependents: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for &idx in order {
            let mut deps = BTreeSet::new();
            for dep_id in &result.steps[idx].dependencies {
                if let Some(&dep_idx) = id_to_index.get(dep_id.as_str()) {
                    deps.insert(dep_idx);
                }
            }
            remaining_deps.insert(idx, deps.len());
            for dep_idx in deps {
                dependents.entry(dep_idx).or_default().push(idx);
            }
        }

        let mut downstream_depth: BTreeMap<usize, usize> = BTreeMap::new();
        for &idx in order.iter().rev() {
            let depth = dependents
                .get(&idx)
                .into_iter()
                .flatten()
                .map(|child| downstream_depth.get(child).copied().unwrap_or(0) + 1)
                .max()
                .unwrap_or(0);
            downstream_depth.insert(idx, depth);
        }

        let mut fusable_pair = BTreeMap::new();
        if allow_fusion {
            for &opt_idx in order {
                if reads.get(&opt_idx).is_some_and(|r| !r.is_empty()) {
                    continue;
                }
                let opt_step = &result.steps[opt_idx];
                if let Some(children) = dependents.get(&opt_idx) {
                    for &child_idx in children {
                        if reads.get(&child_idx).is_some_and(|r| !r.is_empty()) {
                            continue;
                        }
                        if let Some(pipe_args) = fusable_opt_llc(opt_step, &result.steps[child_idx])
                        {
                            fusable_pair.insert(opt_idx, (child_idx, pipe_args));
                            break;
                        }
                    }
                }
            }
        }

        Self {
            order_rank,
            remaining_deps,
            dependents,
            downstream_depth,
            fusable_pair,
        }
    }

    pub(crate) fn priority(&self, idx: usize) -> (usize, Reverse<usize>) {
        (
            self.downstream_depth.get(&idx).copied().unwrap_or(0),
            Reverse(self.order_rank[&idx]),
        )
    }
}

pub(crate) struct PendingMiss {
    pub(crate) priority: (usize, Reverse<usize>),
    pub(crate) order_rank: usize,
    pub(crate) step_for_err_index: usize,
    pub(crate) cost: StepCost,
    pub(crate) location: WorkLocation,
    pub(crate) spec: JobSpec,
}

pub(crate) fn apply_job_output(
    result: &BuildResult,
    output: JobOutput,
    step_artifacts: &mut BTreeMap<usize, Vec<Artifact>>,
    artifact_owner: &mut BTreeMap<String, (usize, usize)>,
    plan: &mut DagPlan,
    claimed: &BTreeSet<usize>,
    ready: &mut BinaryHeap<((usize, Reverse<usize>), usize)>,
) {
    match output {
        JobOutput::Single {
            step_index,
            artifacts,
        } => {
            commit_step(
                step_index,
                &result.steps[step_index],
                artifacts,
                step_artifacts,
                artifact_owner,
                plan,
                claimed,
                ready,
            );
        }
        JobOutput::Fused {
            opt_index,
            llc_index,
            opt_artifacts,
            llc_artifacts,
        } => {
            commit_step(
                opt_index,
                &result.steps[opt_index],
                opt_artifacts,
                step_artifacts,
                artifact_owner,
                plan,
                claimed,
                ready,
            );
            commit_step(
                llc_index,
                &result.steps[llc_index],
                llc_artifacts,
                step_artifacts,
                artifact_owner,
                plan,
                claimed,
                ready,
            );
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "commits step outputs into scheduler state and unlocks ready dependents"
)]
pub(crate) fn commit_step(
    idx: usize,
    step: &ToolchainStep,
    artifacts: Vec<Artifact>,
    step_artifacts: &mut BTreeMap<usize, Vec<Artifact>>,
    artifact_owner: &mut BTreeMap<String, (usize, usize)>,
    plan: &mut DagPlan,
    claimed: &BTreeSet<usize>,
    ready: &mut BinaryHeap<((usize, Reverse<usize>), usize)>,
) {
    for (pos, artifact) in artifacts.iter().enumerate() {
        let out_decl = step
            .outputs
            .iter()
            .find(|o| o.path == artifact.path)
            .expect("artifact matches declared step output");
        artifact_owner.insert(out_decl.id.clone(), (idx, pos));
    }
    step_artifacts.insert(idx, artifacts);
    if let Some(children) = plan.dependents.get(&idx) {
        for &child in children {
            if let Some(rem) = plan.remaining_deps.get_mut(&child) {
                *rem = rem.saturating_sub(1);
                if *rem == 0 && !claimed.contains(&child) && !step_artifacts.contains_key(&child) {
                    ready.push((plan.priority(child), child));
                }
            }
        }
    }
}

pub(crate) fn resolve_input_slices<'a>(
    step: &'a ToolchainStep,
    result: &'a BuildResult,
    artifact_owner: &BTreeMap<String, (usize, usize)>,
    step_artifacts: &'a BTreeMap<usize, Vec<Artifact>>,
    sources: &'a BTreeMap<String, Vec<u8>>,
) -> Result<Vec<(String, &'a [u8])>, String> {
    let mut inputs = Vec::with_capacity(step.inputs.len());
    for input in &step.inputs {
        let resolved = match input {
            InputRef::Artifact(id) => artifact_owner
                .get(id.as_str())
                .map(|&(owner, pos)| {
                    let art = &step_artifacts[&owner][pos];
                    (art.path.clone(), art.contents.as_slice())
                })
                .or_else(|| {
                    result
                        .artifacts
                        .iter()
                        .find(|a| &a.id == id)
                        .map(|a| (a.path.clone(), a.bytes.as_slice()))
                })
                .ok_or_else(|| format!("no artifact `{id}`"))?,
            InputRef::Source(id) => {
                let path = format!(".flick-inputs/{id}");
                validate_output_paths([path.as_str()], Limits::default())
                    .map_err(|why| format!("side input `{id}` has no portable file name: {why}"))?;
                let bytes = sources
                    .get(id)
                    .ok_or_else(|| format!("no side input `{id}`"))?;
                (path, bytes.as_slice())
            }
        };
        inputs.push(resolved);
    }
    Ok(inputs)
}

/// Assembles outputs in exact canonical `order` sequence, enforcing the cumulative byte budget.
pub(crate) fn assemble_outputs(
    result: &BuildResult,
    order: &[usize],
    step_artifacts: &mut BTreeMap<usize, Vec<Artifact>>,
) -> Result<Vec<Artifact>, Failure> {
    let mut outputs = Vec::new();
    let mut remaining = EXECUTABLE_CACHE_BYTES;
    for &idx in order {
        let step = &result.steps[idx];
        let artifacts = step_artifacts
            .remove(&idx)
            .expect("every scheduled step either hit cache or executed");
        for artifact in artifacts {
            let size = artifact.contents.len();
            remaining = remaining.checked_sub(size).ok_or_else(|| {
                failed(
                    step,
                    &format!(
                        "the declared output `{}` exceeds the remaining total output budget of {remaining} bytes",
                        artifact.path
                    ),
                )
            })?;
            outputs.push(artifact);
        }
    }
    Ok(outputs)
}
