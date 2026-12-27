//! Pool configuration, step resource estimation, and unified CPU & memory
//! admission budget (`#2557`).

use std::num::NonZeroUsize;
use std::{env, thread};

#[cfg(target_os = "linux")]
use std::fs;

use flick_backend::{ArtifactKind, ToolchainStep};

use crate::backends::tools::llvm::{
    is_compile_only_clang, is_llvm_tool, is_lto_link, parse_linker_threads,
};

/// Default upper bound on concurrent host tool workers when `FLICK_MAX_JOBS` is unset.
const DEFAULT_MAX_PARALLEL_JOBS: usize = 8;

/// Hard upper bound on `FLICK_MAX_JOBS` to guard against pathological oversubscription.
const MAX_PARALLEL_JOBS_CAP: usize = 32;

/// Minimum pending miss steps required to engage the warm pool and fused transport.
const DEFAULT_POOL_THRESHOLD: usize = 2;

/// Default worker recycle cadence to prevent workspace fragmentation across long sessions.
const DEFAULT_RECYCLE_AFTER_JOBS: usize = 256;

/// Fallback memory budget (MiB) when host available memory cannot be read.
const DEFAULT_MEM_BUDGET_MB: usize = 4096;

/// Configuration governing worker concurrency, memory budget, fusion threshold, and fresh fallback.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PoolConfig {
    pub max_workers: usize,
    pub mem_budget_mb: usize,
    pub pool_threshold: usize,
    pub fresh_tools: bool,
    pub recycle_after_jobs: usize,
}

impl PoolConfig {
    pub(crate) fn from_env() -> Self {
        let max_workers = env::var("FLICK_MAX_JOBS")
            .ok()
            .and_then(|raw| raw.parse::<usize>().ok())
            .map_or_else(
                || {
                    thread::available_parallelism()
                        .map_or(2, NonZeroUsize::get)
                        .clamp(1, DEFAULT_MAX_PARALLEL_JOBS)
                },
                |parsed| parsed.clamp(1, MAX_PARALLEL_JOBS_CAP),
            );
        let mem_budget_mb = env::var("FLICK_LLVM_MEM_MB")
            .ok()
            .and_then(|raw| raw.parse::<usize>().ok())
            .map_or_else(default_mem_budget_mb, |parsed| parsed.max(64));
        let pool_threshold = env::var("FLICK_LLVM_POOL_THRESHOLD")
            .ok()
            .and_then(|raw| raw.parse::<usize>().ok())
            .unwrap_or(DEFAULT_POOL_THRESHOLD)
            .max(1);
        let fresh_tools = env::var("FLICK_FRESH_TOOLS").is_ok_and(|raw| {
            let trimmed = raw.trim();
            trimmed == "1" || trimmed.eq_ignore_ascii_case("true")
        });
        Self {
            max_workers,
            mem_budget_mb,
            pool_threshold,
            fresh_tools,
            recycle_after_jobs: DEFAULT_RECYCLE_AFTER_JOBS,
        }
    }
}

fn default_mem_budget_mb() -> usize {
    #[cfg(target_os = "linux")]
    if let Ok(text) = fs::read_to_string("/proc/meminfo") {
        let parse_kib = |key: &str| {
            text.lines().find_map(|line| {
                let rest = line.strip_prefix(key)?;
                rest.split_whitespace().next()?.parse::<usize>().ok()
            })
        };
        if let Some(kib) = parse_kib("MemAvailable:").or_else(|| parse_kib("MemTotal:")) {
            let mib = kib / 1024;
            return ((mib * 7) / 10).clamp(512, 32_768);
        }
    }
    DEFAULT_MEM_BUDGET_MB
}

/// Estimated CPU slot and resident-memory cost of one scheduled unit of work.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StepCost {
    pub cpu_slots: usize,
    pub mem_mb: usize,
}

/// Estimates CPU slot and memory footprint for a single step so outer build + LLVM + ThinLTO/LLD
/// share one unified budget without oversubscribing.
pub(crate) fn estimate_step_cost(
    step: &ToolchainStep,
    input_bytes: usize,
    max_cpu: usize,
) -> StepCost {
    let is_link = step.id.contains("link")
        || step.toolchain.id == "wasm-ld"
        || step
            .outputs
            .iter()
            .any(|o| o.kind == ArtifactKind::Executable)
        || (step.toolchain.id == "clang" && !is_compile_only_clang(&step.arguments));
    let scale_mb = (input_bytes / (4 << 20)).saturating_mul(64).min(512);
    if is_link {
        let lto = is_lto_link(&step.arguments);
        let requested = parse_linker_threads(&step.arguments).unwrap_or(if lto { 2 } else { 1 });
        StepCost {
            cpu_slots: requested.clamp(1, max_cpu.max(1)),
            mem_mb: (if lto { 768 } else { 384 }) + scale_mb,
        }
    } else if is_llvm_tool(&step.toolchain.id) {
        StepCost {
            cpu_slots: 1,
            mem_mb: 256 + scale_mb,
        }
    } else {
        StepCost {
            cpu_slots: 1,
            mem_mb: 128 + scale_mb,
        }
    }
}

/// Estimates CPU slot and memory footprint for a fused piped `opt | llc` pair.
pub(crate) fn estimate_fused_cost(ir_bytes: usize) -> StepCost {
    let scale_mb = (ir_bytes / (4 << 20)).saturating_mul(64).min(512);
    StepCost {
        cpu_slots: 1,
        mem_mb: 320 + scale_mb,
    }
}

/// Unified CPU and memory admission budget; guarantees forward progress (never deadlocks).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ResourceBudget {
    max_cpu: usize,
    max_mem_mb: usize,
    active_cpu: usize,
    active_mem_mb: usize,
    active_jobs: usize,
}

impl ResourceBudget {
    pub(crate) fn new(max_cpu: usize, max_mem_mb: usize) -> Self {
        Self {
            max_cpu: max_cpu.max(1),
            max_mem_mb: max_mem_mb.max(64),
            active_cpu: 0,
            active_mem_mb: 0,
            active_jobs: 0,
        }
    }

    pub(crate) fn can_admit(&self, cost: StepCost) -> bool {
        if self.active_jobs == 0 {
            return true;
        }
        self.active_jobs < self.max_cpu
            && self.active_cpu.saturating_add(cost.cpu_slots) <= self.max_cpu
            && self.active_mem_mb.saturating_add(cost.mem_mb) <= self.max_mem_mb
    }

    pub(crate) fn acquire(&mut self, cost: StepCost) {
        self.active_cpu = self.active_cpu.saturating_add(cost.cpu_slots);
        self.active_mem_mb = self.active_mem_mb.saturating_add(cost.mem_mb);
        self.active_jobs += 1;
    }

    pub(crate) fn release(&mut self, cost: StepCost) {
        self.active_cpu = self.active_cpu.saturating_sub(cost.cpu_slots);
        self.active_mem_mb = self.active_mem_mb.saturating_sub(cost.mem_mb);
        self.active_jobs = self.active_jobs.saturating_sub(1);
    }

    #[cfg(test)]
    pub(crate) fn active_jobs(&self) -> usize {
        self.active_jobs
    }
}
