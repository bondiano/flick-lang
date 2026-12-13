//! Test-only differential checking helpers comparing solver cache-on vs
//! cache-off diagnostics, interfaces, evidence dictionaries, and telemetry.

use super::builtins::{self, builtin_env};
use super::env::Builtins;
use super::{
    BuiltinCheckMode, Dict, Options, StaticContext, checker_in, classes, finish_run_in_mode,
};
use crate::diagnostics::Diagnostic;
use crate::iface::Interface;
use crate::resolve::Module;
use crate::source::Span;

#[derive(Debug, Clone, Copy, Default)]
pub(in crate::types) struct SolverTelemetry {
    pub steps: u64,
    pub closure_calls: u64,
    pub quant_closures: u64,
    pub quant_applications: u64,
    pub cache_bypassed_quant: u64,
    pub cache: classes::CacheCounters,
}

pub(in crate::types) fn check_with_cache_mode(
    module: &Module,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins: &[Interface],
    options: Options,
    interface: &mut Interface,
    cache_mode: classes::CacheMode,
) -> (Vec<Diagnostic>, Vec<(Span, Dict)>, SolverTelemetry) {
    let owned;
    let builtins = if let Some(by_class) = builtins::are_builtins(builtins) {
        builtin_env(by_class)
    } else {
        owned = Builtins::new(builtins);
        &owned
    };
    let mut checker = checker_in(
        module,
        imported,
        builtins,
        options,
        StaticContext::default(),
    );
    checker.classes.set_cache_mode(cache_mode);
    #[cfg(not(target_arch = "wasm32"))]
    {
        checker.classes.stats.enabled = true;
    }
    let (diagnostics, _, evidence) = finish_run_in_mode(
        &mut checker,
        module,
        imported,
        interface,
        StaticContext::default(),
        BuiltinCheckMode::Full,
    );
    let telemetry = SolverTelemetry {
        #[cfg(not(target_arch = "wasm32"))]
        steps: checker.classes.stats.steps,
        #[cfg(target_arch = "wasm32")]
        steps: 0,
        #[cfg(not(target_arch = "wasm32"))]
        closure_calls: checker.classes.stats.closure_calls.get(),
        #[cfg(target_arch = "wasm32")]
        closure_calls: 0,
        #[cfg(not(target_arch = "wasm32"))]
        quant_closures: checker.classes.stats.quant_closures.get(),
        #[cfg(target_arch = "wasm32")]
        quant_closures: 0,
        #[cfg(not(target_arch = "wasm32"))]
        quant_applications: checker.classes.stats.quant_applications,
        #[cfg(target_arch = "wasm32")]
        quant_applications: 0,
        #[cfg(not(target_arch = "wasm32"))]
        cache_bypassed_quant: checker.classes.stats.cache_bypassed_quant,
        #[cfg(target_arch = "wasm32")]
        cache_bypassed_quant: 0,
        cache: checker.classes.cache_counters(),
    };
    (diagnostics, evidence, telemetry)
}
