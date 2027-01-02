//! Typed Memory IR projection (`flick.memory-ir@0.1.0`, `#2526`).
//!
//! Attached only when a backend's `Descriptor.projections` explicitly declares
//! `flick.memory-ir@0.1.0`, leaving existing JS/Go/Wasm requests byte-identical.

use std::collections::BTreeSet;

use flick_backend::{Abi, Descriptor, InputKind, Projection};
use flick_backend_support::suspension::{TailResumeConfig, optimize_typed_memory};
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::ItemKind;
use flick_core::ir::memory::{
    DebugInfo, Name as MemoryName, SuspensionClass, TYPED_MEMORY_IR_SCHEMA,
    TYPED_MEMORY_IR_VERSION, TargetMemoryProfile,
};
use flick_core::opt::perceus::LowerError;
use flick_core::project::Compilation;
use flick_core::repl::memory_lower;

use super::Prepared;
use crate::commands::build::BuildPlan;

impl Prepared {
    /// Lowers the reachable roots into a validated `TypedMemoryProgram` and
    /// attaches it as a content-addressed `TargetFacts` projection whenever
    /// `descriptor.projections` requests `flick.memory-ir@0.1.0`.
    pub(super) fn attach_memory_ir_projection(
        &mut self,
        compilation: &Compilation,
        output: &BuildPlan,
        descriptor: &Descriptor,
    ) {
        let Some(schema) = descriptor
            .projections
            .iter()
            .find(|p| p.name == TYPED_MEMORY_IR_SCHEMA)
        else {
            return;
        };
        if schema.version != TYPED_MEMORY_IR_VERSION {
            self.diagnostics.push(Diagnostic::new(
                codes::P056,
                Severity::Error,
                format!(
                    "backend requested unsupported `{TYPED_MEMORY_IR_SCHEMA}` version `{}` (host provides `{TYPED_MEMORY_IR_VERSION}`)",
                    schema.version
                ),
            ));
            return;
        }
        let Some(anchor_module) = self.memory_ir_anchor_module() else {
            return;
        };
        let roots = self.memory_ir_roots(compilation);
        if roots.is_empty() {
            return;
        }
        let profile = target_memory_profile(
            &self.request.target.environment.backend,
            &self.request.target.environment.platform,
        );
        let mut lowered = match memory_lower::lower_compilation_typed(
            compilation,
            &roots,
            output.release,
            profile,
        ) {
            Ok(lowered) => lowered,
            Err(err) => {
                // WIT component imports (`wit:...`) and native host stack buffers
                // are lowered directly by LLVM codegen and have no VM Memory IR lowering.
                // A missing capability is reported with the ones of the request.
                let msg = err.to_string();
                if msg.contains("from: \"wit:")
                    || matches!(
                        err,
                        LowerError::HostStack { .. } | LowerError::Capability { .. }
                    )
                {
                    return;
                }
                self.diagnostics.push(Diagnostic::new(
                    codes::P056,
                    Severity::Error,
                    format!("cannot build `{TYPED_MEMORY_IR_SCHEMA}` projection: {msg}"),
                ));
                return;
            }
        };
        let _ = optimize_typed_memory(
            &mut lowered.typed,
            &TailResumeConfig {
                enabled: output.release,
                ..TailResumeConfig::default()
            },
        );
        // Strip VM-only debugger tables, redundant per-local type copies, and
        // default `Direct` suspension sites (when suspension facts are optional)
        // before crossing the backend component boundary while keeping global
        // types, signatures, identities, ownership, and non-trivial suspension facts.
        lowered.typed.program.debug = DebugInfo::default();
        lowered.typed.program.op_spans.clear();
        lowered.typed.local_facts.clear();
        if !lowered.typed.target_profile.require_suspension_facts {
            lowered.typed.suspension_sites.retain(|_, fact| {
                fact.class != SuspensionClass::Direct
                    || !fact.live_locals.is_empty()
                    || !fact.unwind_targets.is_empty()
            });
        }
        let bytes = match lowered.typed.to_cbor() {
            Ok(bytes) => bytes,
            Err(err) => {
                self.diagnostics.push(Diagnostic::new(
                    codes::P056,
                    Severity::Error,
                    format!("cannot encode `{TYPED_MEMORY_IR_SCHEMA}` projection: {err}"),
                ));
                return;
            }
        };
        let sha256 = flick_backend::sha256(&bytes);
        let id = format!("projection/{TYPED_MEMORY_IR_SCHEMA}/{TYPED_MEMORY_IR_VERSION}/{sha256}");
        if !self.bytes.contains_key(&id) {
            self.input_hashed(id.clone(), InputKind::TargetFacts, sha256, bytes);
        }
        self.request.projections.push(Projection {
            module: anchor_module,
            schema: Abi {
                name: TYPED_MEMORY_IR_SCHEMA.into(),
                version: TYPED_MEMORY_IR_VERSION.into(),
            },
            input: id,
        });
    }

    fn memory_ir_anchor_module(&self) -> Option<String> {
        let has_module = |name: &str| self.request.modules.iter().any(|m| m.name == name);
        self.request
            .entries
            .iter()
            .map(|e| e.symbol.module.as_str())
            .chain(
                self.request
                    .exports
                    .iter()
                    .map(|e| e.symbol.module.as_str()),
            )
            .chain(self.request.test_roots.iter().map(|s| s.module.as_str()))
            .find(|name| has_module(name))
            .map(str::to_owned)
            .or_else(|| {
                self.request
                    .modules
                    .iter()
                    .find(|m| m.role == flick_backend::ModuleRole::Own)
                    .or_else(|| self.request.modules.first())
                    .map(|m| m.name.clone())
            })
    }

    fn memory_ir_roots(&self, compilation: &Compilation) -> Vec<MemoryName> {
        let mut roots = BTreeSet::new();
        for entry in &self.request.entries {
            roots.insert(MemoryName::new(&entry.symbol.module, &entry.symbol.name));
        }
        for export in &self.request.exports {
            roots.insert(MemoryName::new(&export.symbol.module, &export.symbol.name));
        }
        for test_root in &self.request.test_roots {
            roots.insert(MemoryName::new(&test_root.module, &test_root.name));
        }
        if roots.is_empty() {
            for module in &compilation.modules {
                for exp in &module.ir.exports.values {
                    if module.ir.items.iter().any(
                        |i| matches!(&i.kind, ItemKind::Value { name, .. } if name == &exp.name),
                    ) {
                        roots.insert(MemoryName::new(&module.name, &exp.name));
                    }
                }
                for host_exp in &module.ir.exports.host {
                    roots.insert(MemoryName::new(&module.name, &host_exp.name));
                }
            }
        }
        roots.into_iter().collect()
    }
}

fn target_memory_profile(backend: &str, platform: &str) -> TargetMemoryProfile {
    if backend == "wasm" || platform.contains("wasm32") {
        TargetMemoryProfile::target_32()
    } else {
        TargetMemoryProfile::target_64()
    }
}
