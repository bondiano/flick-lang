//! Codegen feature flags, error types, and optimization toggles for `flick/native`.

use std::{error, fmt, result};

use flick_backend_support::specialize::defunc::DispatchStrategy;
use flick_ir::Span;

use super::cgu::CguMode;

/// A target limitation or invalid input anchored to a Flick source span when known.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodegenError {
    pub code: &'static str,
    pub span: Option<Span>,
    pub message: String,
}

impl CodegenError {
    #[must_use]
    pub fn at(span: Span, message: impl Into<String>) -> Self {
        Self {
            code: "P012",
            span: Some(span),
            message: message.into(),
        }
    }

    #[must_use]
    pub fn no_alloc(span: Span, message: impl Into<String>) -> Self {
        Self {
            code: "T145",
            span: Some(span),
            message: message.into(),
        }
    }

    #[must_use]
    pub fn host_stack(span: Span, message: impl Into<String>) -> Self {
        Self {
            code: "T150",
            span: Some(span),
            message: message.into(),
        }
    }

    #[must_use]
    pub fn program(message: impl Into<String>) -> Self {
        Self {
            code: "P012",
            span: None,
            message: message.into(),
        }
    }
}

impl fmt::Display for CodegenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl error::Error for CodegenError {}

pub type Result<T> = result::Result<T, CodegenError>;

/// Whether `#2562` dense collection loop hoisting and SIMD codegen is enabled.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum DenseSimdMode {
    #[default]
    Enabled,
    Disabled,
}

impl DenseSimdMode {
    #[must_use]
    pub const fn is_enabled(self) -> bool {
        matches!(self, Self::Enabled)
    }
}

/// Codegen toggles controlling debug metadata, `#2535` bounded `Int` loop proofs,
/// `#2562` dense collection SIMD loops, `#2560` bounded closure-family
/// defunctionalization, `#2561` pipeline fusion, `#2563` transient collection
/// sessions, `#2564` bounded arenas, `#2565` specialization budget, and `#2556`
/// CGU partitioning.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "explicit orthogonal compiler feature toggles for A/B testing"
)]
pub struct EmitOptions {
    pub emit_debug: bool,
    pub range_opt: bool,
    pub dense_simd: DenseSimdMode,
    pub defunc_closures: bool,
    pub defunc_strategy: DispatchStrategy,
    pub optimize_ir: bool,
    pub fuse_pipelines: bool,
    pub transient_sessions: bool,
    pub auto_arenas: bool,
    pub cgu_mode: CguMode,
    pub test_mode: bool,
    /// Whether `EmittedModule::llvm_ir` should materialize a combined single string across CGUs.
    pub combine_cgu_ir: bool,
    /// Optional override for `SpecializeConfig::max_instances` (budgeted experiments & tests).
    pub max_specialize_instances: Option<usize>,
}

impl EmitOptions {
    #[must_use]
    pub const fn new(emit_debug: bool, range_opt: bool) -> Self {
        Self {
            emit_debug,
            range_opt,
            dense_simd: DenseSimdMode::Enabled,
            defunc_closures: true,
            defunc_strategy: DispatchStrategy::Auto,
            optimize_ir: false,
            fuse_pipelines: false,
            transient_sessions: true,
            auto_arenas: true,
            cgu_mode: CguMode::WholeProgram,
            test_mode: false,
            combine_cgu_ir: true,
            max_specialize_instances: None,
        }
    }

    #[must_use]
    pub const fn with_dense_simd(mut self, mode: DenseSimdMode) -> Self {
        self.dense_simd = mode;
        self
    }

    #[must_use]
    pub const fn with_transients(mut self, enabled: bool) -> Self {
        self.transient_sessions = enabled;
        self
    }

    #[must_use]
    pub const fn with_auto_arenas(mut self, enabled: bool) -> Self {
        self.auto_arenas = enabled;
        self
    }

    #[must_use]
    pub const fn with_defunc(mut self, enabled: bool) -> Self {
        self.defunc_closures = enabled;
        self
    }

    #[must_use]
    pub const fn with_defunc_strategy(mut self, strategy: DispatchStrategy) -> Self {
        self.defunc_strategy = strategy;
        self
    }

    #[must_use]
    pub const fn with_optimize_ir(mut self, optimize_ir: bool) -> Self {
        self.optimize_ir = optimize_ir;
        self
    }

    #[must_use]
    pub const fn with_fuse_pipelines(mut self, fuse_pipelines: bool) -> Self {
        self.fuse_pipelines = fuse_pipelines;
        self
    }

    #[must_use]
    pub const fn with_cgu_mode(mut self, cgu_mode: CguMode) -> Self {
        self.cgu_mode = cgu_mode;
        self
    }

    #[must_use]
    pub const fn with_test_mode(mut self, test_mode: bool) -> Self {
        self.test_mode = test_mode;
        self
    }

    #[must_use]
    pub const fn with_combine_cgu_ir(mut self, combine_cgu_ir: bool) -> Self {
        self.combine_cgu_ir = combine_cgu_ir;
        self
    }

    #[must_use]
    pub const fn with_max_specialize_instances(mut self, limit: Option<usize>) -> Self {
        self.max_specialize_instances = limit;
        self
    }
}
