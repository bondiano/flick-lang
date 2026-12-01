//! Cranelift native loop compilation and execution via `wasmtime` (feature `native-regions`).

use crate::tier1::opcode::Prepared as Tier1Prepared;

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub(crate) use enabled::{CompiledLoopTable, NativeLoopOutcome};

#[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
#[derive(Debug, Default)]
pub(crate) struct CompiledLoopTable;

#[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
impl CompiledLoopTable {
    #[expect(
        clippy::unnecessary_wraps,
        reason = "matches native-regions signature when Cranelift loops are disabled"
    )]
    pub(crate) fn compile_all(_bytecode: &Tier1Prepared) -> Result<Self, String> {
        Ok(Self)
    }

    #[must_use]
    #[expect(
        clippy::unused_self,
        reason = "matches native-regions signature when Cranelift loops are disabled"
    )]
    pub(crate) const fn compiled_count(&self) -> usize {
        0
    }
}

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod enabled {
    use std::fmt;
    use std::sync::{Mutex, OnceLock};

    use wasmtime::{Config, Engine, Instance, Module, OptLevel, Store, Strategy, TypedFunc};

    use super::Tier1Prepared;
    use crate::tier2::MAX_INPUTS;
    use crate::tier2::plan::{IntLoopPlan, LoopInput};
    use crate::tier2::ref_globals::RefGlobals;
    use crate::tier2::wasm::{STATUS_FUEL_BAILOUT, STATUS_OK, encode_and_validate};

    type LoopParams = (i32, i32, i32, i32, i32, i32, i32, i32, i64, i32);
    type LoopResults = (i32, i32, i32, i32, i32, i32, i32, i32, i32, i64);

    /// Outcome of invoking a compiled native loop once.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) enum NativeLoopOutcome {
        /// Completed normally after `iterations` loop iterations; `values` holds updated inputs.
        Completed { iterations: u64 },
        /// Exhausted iteration fuel budget mid-loop without committing any cell mutations.
        FuelBailout,
        /// Trapped inside native code without committing any cell mutations.
        Trap,
    }

    /// One compiled native integer loop ready to be invoked from tier-1 dispatch.
    pub(crate) struct CompiledLoop {
        pub(crate) exit: usize,
        pub(crate) inputs: Vec<LoopInput>,
        pub(crate) iter_cost: u64,
        native: NativeLoop,
    }

    impl fmt::Debug for CompiledLoop {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("CompiledLoop")
                .field("exit", &self.exit)
                .field("inputs", &self.inputs)
                .field("iter_cost", &self.iter_cost)
                .finish_non_exhaustive()
        }
    }

    /// Compiled native loops indexed by tier-1 function index (`CompiledLoopTable[code]`).
    #[derive(Debug, Default)]
    pub(crate) struct CompiledLoopTable {
        entries: Vec<Option<CompiledLoop>>,
        compiled_count: usize,
    }

    impl CompiledLoopTable {
        /// Analyzes every function in `bytecode` and compiles eligible integer loops once.
        pub(crate) fn compile_all(bytecode: &Tier1Prepared) -> Result<Self, String> {
            let ref_globals = RefGlobals::detect(bytecode);
            let mut entries = Vec::with_capacity(bytecode.functions.len());
            let mut compiled_count = 0;
            for function in &bytecode.functions {
                if let Some(plan) = IntLoopPlan::analyze(function, &ref_globals) {
                    let compiled = CompiledLoop::compile(&plan)?;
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

        /// Looks up the compiled native loop for tier-1 function index `code`, if any.
        #[must_use]
        pub(crate) fn get(&self, code: usize) -> Option<&CompiledLoop> {
            self.entries.get(code).and_then(Option::as_ref)
        }

        /// Returns the number of loops compiled to native code in this image.
        #[must_use]
        pub(crate) const fn compiled_count(&self) -> usize {
            self.compiled_count
        }
    }

    impl CompiledLoop {
        fn compile(plan: &IntLoopPlan) -> Result<Self, String> {
            let native = NativeLoop::compile(plan)?;
            Ok(Self {
                exit: plan.exit,
                inputs: plan.inputs.clone(),
                iter_cost: plan.iter_cost,
                native,
            })
        }

        /// Executes the compiled loop once with `values`, iteration `budget`, and optional `force_trap`.
        pub(crate) fn run(
            &self,
            values: &mut [i32; MAX_INPUTS],
            budget: i64,
            force_trap: bool,
        ) -> NativeLoopOutcome {
            self.native.run(values, budget, force_trap)
        }
    }

    fn shared_engine() -> Result<&'static Engine, String> {
        static ENGINE: OnceLock<Result<Engine, String>> = OnceLock::new();
        let result = ENGINE.get_or_init(|| {
            let mut config = Config::new();
            config
                .strategy(Strategy::Cranelift)
                .cranelift_opt_level(OptLevel::Speed)
                .wasm_multi_value(true);
            Engine::new(&config).map_err(|err| err.to_string())
        });
        result.as_ref().map_err(Clone::clone)
    }

    struct NativeLoop {
        store: Mutex<Store<()>>,
        entry: TypedFunc<LoopParams, LoopResults>,
    }

    impl NativeLoop {
        fn compile(plan: &IntLoopPlan) -> Result<Self, String> {
            let engine = shared_engine()?;
            let wasm = encode_and_validate(plan)?;
            let module = Module::new(engine, wasm).map_err(|err| err.to_string())?;
            let mut store = Store::new(engine, ());
            let instance =
                Instance::new(&mut store, &module, &[]).map_err(|err| err.to_string())?;
            let entry = instance
                .get_typed_func::<LoopParams, LoopResults>(&mut store, "run")
                .map_err(|err| err.to_string())?;
            Ok(Self {
                store: Mutex::new(store),
                entry,
            })
        }

        fn run(
            &self,
            values: &mut [i32; MAX_INPUTS],
            budget: i64,
            force_trap: bool,
        ) -> NativeLoopOutcome {
            let Ok(mut store) = self.store.lock() else {
                return NativeLoopOutcome::Trap;
            };
            let [a, b, c, d, e, f, g, h] = *values;
            let trap_flag = i32::from(force_trap);
            let Ok((status, a, b, c, d, e, f, g, h, remaining)) = self
                .entry
                .call(&mut *store, (a, b, c, d, e, f, g, h, budget, trap_flag))
            else {
                return NativeLoopOutcome::Trap;
            };
            if status == STATUS_FUEL_BAILOUT {
                return NativeLoopOutcome::FuelBailout;
            }
            if status != STATUS_OK {
                return NativeLoopOutcome::Trap;
            }
            *values = [a, b, c, d, e, f, g, h];
            let iterations = u64::try_from(budget.saturating_sub(remaining)).unwrap_or(0);
            NativeLoopOutcome::Completed { iterations }
        }
    }
}
