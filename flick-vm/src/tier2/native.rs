//! Tier-2 integer loop compilation and execution via the active [`RegionBackend`]
//! (feature `wasm-region-emit`).

use crate::tier1::opcode::Prepared as Tier1Prepared;

#[cfg(feature = "wasm-region-emit")]
pub(crate) use enabled::{CompiledLoopTable, NativeLoopOutcome};

#[cfg(not(feature = "wasm-region-emit"))]
#[derive(Debug, Default)]
pub(crate) struct CompiledLoopTable;

#[cfg(not(feature = "wasm-region-emit"))]
impl CompiledLoopTable {
    #[expect(
        clippy::unnecessary_wraps,
        reason = "matches wasm-region-emit signature when loop compilation is disabled"
    )]
    pub(crate) fn compile_all(_bytecode: &Tier1Prepared) -> Result<Self, String> {
        Ok(Self)
    }

    #[must_use]
    #[expect(
        clippy::unused_self,
        reason = "matches wasm-region-emit signature when loop compilation is disabled"
    )]
    pub(crate) const fn compiled_count(&self) -> usize {
        0
    }
}

#[cfg(feature = "wasm-region-emit")]
mod enabled {
    use std::fmt;
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Arc, OnceLock};

    use super::Tier1Prepared;
    use crate::tier2::MAX_INPUTS;
    use crate::tier2::backend::{
        LoopCallResult, LoopInstance, RegionBackend, active_region_backend,
    };
    use crate::tier2::plan::{IntLoopPlan, LoopInput};
    use crate::tier2::ref_globals::RefGlobals;
    use crate::tier2::wasm::{STATUS_FUEL_BAILOUT, STATUS_OK, encode_and_validate};

    /// Minimum estimated iteration span for eager first-hit browser Wasm loop compilation.
    const BROWSER_LOOP_MIN_SPAN: u32 = 64;
    /// Minimum dynamic hits before a small-bound loop compiles in a lazy browser backend.
    const BROWSER_LOOP_MIN_HITS: u32 = 4;

    /// Outcome of invoking a compiled Tier-2 integer loop once.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) enum NativeLoopOutcome {
        /// Completed normally after `iterations` loop iterations; `values` holds updated inputs.
        Completed { iterations: u64 },
        /// Exhausted the per-call iteration budget mid-loop after `iterations`;
        /// `values` holds the updated state at the budget boundary.
        FuelBailout {
            iterations: u64,
            values: [i32; MAX_INPUTS],
        },
        /// Trapped inside compiled code without committing any cell mutations.
        Trap,
        /// Deferred by lazy compile-cost threshold or unavailable backend; stay on tier 1.
        Deferred,
    }

    /// One planned/compiled Tier-2 integer loop ready to be invoked from tier-1 dispatch.
    pub(crate) struct CompiledLoop {
        pub(crate) exit: usize,
        pub(crate) inputs: Vec<LoopInput>,
        pub(crate) iter_cost: u64,
        plan: IntLoopPlan,
        backend: Option<Arc<dyn RegionBackend>>,
        lazy: bool,
        hits: AtomicU32,
        instance: OnceLock<Option<Box<dyn LoopInstance>>>,
    }

    impl fmt::Debug for CompiledLoop {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("CompiledLoop")
                .field("exit", &self.exit)
                .field("inputs", &self.inputs)
                .field("iter_cost", &self.iter_cost)
                .field("lazy", &self.lazy)
                .finish_non_exhaustive()
        }
    }

    /// Compiled Tier-2 loops indexed by tier-1 function index (`CompiledLoopTable[code]`).
    #[derive(Debug, Default)]
    pub(crate) struct CompiledLoopTable {
        entries: Vec<Option<CompiledLoop>>,
        compiled_count: usize,
    }

    impl CompiledLoopTable {
        /// Analyzes every function in `bytecode` and prepares eligible integer loops once.
        pub(crate) fn compile_all(bytecode: &Tier1Prepared) -> Result<Self, String> {
            let backend = active_region_backend();
            let Some(backend) = backend else {
                return Ok(Self::default());
            };
            let ref_globals = RefGlobals::detect(bytecode);
            let mut entries = Vec::with_capacity(bytecode.functions.len());
            let mut compiled_count = 0;
            for function in &bytecode.functions {
                if let Some(plan) = IntLoopPlan::analyze(function, &ref_globals) {
                    let compiled = CompiledLoop::compile(plan, &backend)?;
                    compiled_count += 1;
                    entries.push(Some(compiled));
                } else {
                    entries.push(None);
                }
            }
            Ok(Self {
                entries,
                compiled_count,
            })
        }

        /// Looks up the compiled loop for tier-1 function index `code`, if any.
        #[must_use]
        pub(crate) fn get(&self, code: usize) -> Option<&CompiledLoop> {
            self.entries.get(code).and_then(Option::as_ref)
        }

        /// Returns the number of loops eligible/compiled in this image.
        #[must_use]
        pub(crate) const fn compiled_count(&self) -> usize {
            self.compiled_count
        }
    }

    impl CompiledLoop {
        fn compile(plan: IntLoopPlan, backend: &Arc<dyn RegionBackend>) -> Result<Self, String> {
            let lazy = backend.prefers_lazy_instantiation();
            let instance = OnceLock::new();
            if !lazy {
                let wasm = encode_and_validate(&plan)?;
                let inst = backend.instantiate_loop(&wasm)?;
                let _ = instance.set(Some(inst));
            }
            Ok(Self {
                exit: plan.exit,
                inputs: plan.inputs.clone(),
                iter_cost: plan.iter_cost,
                plan,
                backend: lazy.then(|| Arc::clone(backend)),
                lazy,
                hits: AtomicU32::new(0),
                instance,
            })
        }

        fn resolve_instance(
            &self,
            values: &[i32; MAX_INPUTS],
            force_instantiate: bool,
        ) -> Option<&dyn LoopInstance> {
            if let Some(cached) = self.instance.get() {
                return cached.as_deref();
            }
            if self.lazy && !force_instantiate {
                let hits = self.hits.fetch_add(1, Ordering::Relaxed).saturating_add(1);
                if let Some(span) = self.plan.condition.estimated_bound_span(values)
                    && span < BROWSER_LOOP_MIN_SPAN
                    && hits < BROWSER_LOOP_MIN_HITS
                {
                    return None;
                }
            }
            self.instance
                .get_or_init(|| {
                    let backend = self.backend.as_ref()?;
                    let wasm = encode_and_validate(&self.plan).ok()?;
                    backend.instantiate_loop(&wasm).ok()
                })
                .as_deref()
        }

        /// Executes the compiled loop once with `values`, iteration `budget`, and optional `force_trap`.
        pub(crate) fn run(
            &self,
            values: &mut [i32; MAX_INPUTS],
            budget: i64,
            force_trap: bool,
            force_instantiate: bool,
        ) -> NativeLoopOutcome {
            let Some(inst) = self.resolve_instance(values, force_instantiate) else {
                return NativeLoopOutcome::Deferred;
            };
            match inst.run(*values, budget, force_trap) {
                LoopCallResult::Trap => NativeLoopOutcome::Trap,
                LoopCallResult::Completed {
                    status,
                    values: out_values,
                    remaining,
                } => {
                    let iterations = u64::try_from(budget.saturating_sub(remaining)).unwrap_or(0);
                    if status == STATUS_FUEL_BAILOUT {
                        return NativeLoopOutcome::FuelBailout {
                            iterations,
                            values: out_values,
                        };
                    }
                    if status != STATUS_OK {
                        return NativeLoopOutcome::Trap;
                    }
                    *values = out_values;
                    NativeLoopOutcome::Completed { iterations }
                }
            }
        }
    }
}
