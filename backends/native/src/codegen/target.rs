//! Explicit target profile selection for LLVM native and freestanding `wasm32`.
//!
//! No target triple, data layout, or ABI is guessed from the compiler host.

use flick_backend_support::layout::PrimitiveTable;

use super::CodegenError;

/// Exact LLVM 23.1.3 Linux `x86_64` data layout recorded in `docs/backends/native-profile.md`.
pub const LINUX_X86_64_TRIPLE: &str = "x86_64-unknown-linux-gnu";
pub const LINUX_X86_64_DATALAYOUT: &str =
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128";

/// Exact LLVM 23.1.3 Linux `aarch64` data layout recorded in `docs/backends/native-profile.md`.
pub const LINUX_AARCH64_TRIPLE: &str = "aarch64-unknown-linux-gnu";
pub const LINUX_AARCH64_DATALAYOUT: &str =
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32";

/// Exact LLVM 23.1.3 freestanding core `wasm32` data layout recorded in `docs/backends/native-profile.md`.
pub const WASM32_TRIPLE: &str = "wasm32-unknown-unknown";
pub const WASM32_DATALAYOUT: &str =
    "e-m:e-p:32:32-p10:8:8-p20:8:8-i64:64-i128:128-n32:64-S128-ni:1:10:20";

/// How direct and mutually recursive tail calls stay constant-stack on a target.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TailStrategy {
    /// Emit `tailcc` internal functions with `musttail call tailcc` (`x86_64` `SysV`).
    MustTail,
    /// Emit self-loops and shared SCC switch trampolines (portable freestanding wasm32).
    LoopTrampoline,
}

/// Supported LLVM target profiles.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetKind {
    LinuxX86_64,
    LinuxAarch64,
    Wasm32,
}

/// Explicit SIMD / vector target-feature selection (`#2562`).
///
/// Default baseline profiles (`x86_64` SSE2, `aarch64` NEON, portable MVP `wasm32`)
/// never assume optional target extensions unless explicitly enabled.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SimdFeature {
    /// Target baseline: SSE2 on `x86_64`, NEON on `aarch64`, scalar MVP on `wasm32`.
    #[default]
    Baseline,
    /// Explicit scalar-only codegen (disables SIMD vector chunks and loop vectorization hints).
    ScalarOnly,
    /// Opt-in `x86_64` AVX2 (`-mattr=+avx2`).
    Avx2,
    /// Opt-in WebAssembly SIMD128 (`-mattr=+simd128`).
    WasmSimd128,
}

impl SimdFeature {
    /// Canonical option/metadata label for `exports.json` and diagnostics.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Baseline => "baseline",
            Self::ScalarOnly => "scalar",
            Self::Avx2 => "+avx2",
            Self::WasmSimd128 => "+simd128",
        }
    }
}

/// Complete explicit target description shared across lowering and host build steps.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetProfile {
    pub kind: TargetKind,
    pub platform: &'static str,
    pub triple: &'static str,
    pub datalayout: &'static str,
    pub pointer_bits: u8,
    pub tail_strategy: TailStrategy,
    pub supports_posix_host: bool,
    pub simd: SimdFeature,
}

impl TargetProfile {
    /// Linux `x86_64` `SysV` AMD64 profile validated by `#489`.
    #[must_use]
    pub const fn linux_x86_64() -> Self {
        Self {
            kind: TargetKind::LinuxX86_64,
            platform: "linux-x86_64",
            triple: LINUX_X86_64_TRIPLE,
            datalayout: LINUX_X86_64_DATALAYOUT,
            pointer_bits: 64,
            tail_strategy: TailStrategy::MustTail,
            supports_posix_host: true,
            simd: SimdFeature::Baseline,
        }
    }

    /// Linux `aarch64` AAPCS64 profile (cross-codegen slice under `#494`; requires native
    /// `aarch64` execution before declaring full platform support).
    #[must_use]
    pub const fn linux_aarch64() -> Self {
        Self {
            kind: TargetKind::LinuxAarch64,
            platform: "linux-aarch64",
            triple: LINUX_AARCH64_TRIPLE,
            datalayout: LINUX_AARCH64_DATALAYOUT,
            pointer_bits: 64,
            tail_strategy: TailStrategy::MustTail,
            supports_posix_host: true,
            simd: SimdFeature::Baseline,
        }
    }

    /// Freestanding core `wasm32` profile validated by `#489` and `#2533`.
    #[must_use]
    pub const fn wasm32() -> Self {
        Self::wasm32_for_platform("wasm32")
    }

    /// Explicit `wasm32` profile for `wasm32`, `wasm32-node`, or `wasm32-browser` (`#2537`).
    #[must_use]
    pub const fn wasm32_for_platform(platform: &'static str) -> Self {
        Self {
            kind: TargetKind::Wasm32,
            platform,
            triple: WASM32_TRIPLE,
            datalayout: WASM32_DATALAYOUT,
            pointer_bits: 32,
            tail_strategy: TailStrategy::LoopTrampoline,
            supports_posix_host: false,
            simd: SimdFeature::Baseline,
        }
    }

    /// Returns a copy of this target profile with an explicit [`SimdFeature`] mode.
    #[must_use]
    pub const fn with_simd(mut self, simd: SimdFeature) -> Self {
        self.simd = simd;
        self
    }

    /// Applies an explicit `--target-features` string, refusing unsupported target/feature pairs.
    pub fn with_target_features(self, raw: &str) -> Result<Self, CodegenError> {
        let trimmed = raw.trim();
        let simd = match trimmed {
            "" | "baseline" => SimdFeature::Baseline,
            "scalar" | "none" | "-simd" | "-simd128" => SimdFeature::ScalarOnly,
            "+sse2" | "sse2" => {
                if self.kind != TargetKind::LinuxX86_64 {
                    return Err(CodegenError::program(format!(
                        "target feature `{trimmed}` is only supported on `x86_64-unknown-linux-gnu`, not `{}`",
                        self.triple
                    )));
                }
                SimdFeature::Baseline
            }
            "+avx2" | "avx2" => {
                if self.kind != TargetKind::LinuxX86_64 {
                    return Err(CodegenError::program(format!(
                        "target feature `{trimmed}` is only supported on `x86_64-unknown-linux-gnu`, not `{}`",
                        self.triple
                    )));
                }
                SimdFeature::Avx2
            }
            "+simd128" | "simd128" => {
                if self.kind != TargetKind::Wasm32 {
                    return Err(CodegenError::program(format!(
                        "target feature `{trimmed}` is only supported on `wasm32-unknown-unknown`, not `{}`",
                        self.triple
                    )));
                }
                SimdFeature::WasmSimd128
            }
            other => {
                return Err(CodegenError::program(format!(
                    "unsupported `--target-features` value `{other}`; supported values are `baseline`, `scalar`, `+sse2`, `+avx2` (x86_64), and `+simd128` (wasm32)"
                )));
            }
        };
        Ok(self.with_simd(simd))
    }

    /// Whether dense SIMD vector emission (LLVM loop vectorization hints and portable
    /// 128-bit byte-scan chunks) is authorized on this target profile.
    #[must_use]
    pub const fn simd_vector_enabled(self) -> bool {
        match self.simd {
            SimdFeature::ScalarOnly => false,
            SimdFeature::Baseline => {
                matches!(
                    self.kind,
                    TargetKind::LinuxX86_64 | TargetKind::LinuxAarch64
                )
            }
            SimdFeature::Avx2 => matches!(self.kind, TargetKind::LinuxX86_64),
            SimdFeature::WasmSimd128 => matches!(self.kind, TargetKind::Wasm32),
        }
    }

    /// Optional LLVM `-mattr=...` flag forwarded to `opt` and `llc`.
    #[must_use]
    pub const fn llvm_mattr(self) -> Option<&'static str> {
        match self.simd {
            SimdFeature::Avx2 => Some("+avx2"),
            SimdFeature::WasmSimd128 => Some("+simd128"),
            SimdFeature::Baseline | SimdFeature::ScalarOnly => None,
        }
    }

    /// Nominal SIMD vector register width in bytes (`1` when scalar-only).
    #[must_use]
    pub const fn vector_width_bytes(self) -> u32 {
        match self.simd {
            SimdFeature::Avx2 => 32,
            SimdFeature::WasmSimd128 => 16,
            SimdFeature::Baseline if self.simd_vector_enabled() => 16,
            SimdFeature::Baseline | SimdFeature::ScalarOnly => 1,
        }
    }

    /// Resolve a target profile from the declared environment platform and optional `--triple`.
    ///
    /// Rejects unknown platforms, unknown triples, and mismatched platform/triple combinations
    /// before any LLVM IR is emitted.
    pub fn resolve(platform: &str, explicit_triple: Option<&str>) -> Result<Self, CodegenError> {
        let base = match platform {
            "" | "linux-x86_64" | "native" => Self::linux_x86_64(),
            "linux-aarch64" => Self::linux_aarch64(),
            "wasm32" => Self::wasm32_for_platform("wasm32"),
            "wasm32-node" => Self::wasm32_for_platform("wasm32-node"),
            "wasm32-browser" => Self::wasm32_for_platform("wasm32-browser"),
            "wasm32-wasi" => Self::wasm32_for_platform("wasm32-wasi"),
            "wasm32-component" => Self::wasm32_for_platform("wasm32-component"),
            other => {
                return Err(CodegenError::program(format!(
                    "unsupported native platform `{other}`; supported platforms are `linux-x86_64`, `linux-aarch64`, `wasm32`, `wasm32-node`, `wasm32-browser`, `wasm32-wasi`, and `wasm32-component`"
                )));
            }
        };
        let Some(triple) = explicit_triple else {
            return Ok(base);
        };
        let requested = match triple {
            LINUX_X86_64_TRIPLE => Self::linux_x86_64(),
            LINUX_AARCH64_TRIPLE => Self::linux_aarch64(),
            WASM32_TRIPLE => {
                if base.kind == TargetKind::Wasm32 {
                    base
                } else {
                    Self::wasm32()
                }
            }
            other => {
                return Err(CodegenError::program(format!(
                    "unsupported LLVM target triple `{other}`; supported triples are `{LINUX_X86_64_TRIPLE}`, `{LINUX_AARCH64_TRIPLE}`, and `{WASM32_TRIPLE}`"
                )));
            }
        };
        if matches!(
            platform,
            "linux-aarch64"
                | "wasm32"
                | "wasm32-node"
                | "wasm32-browser"
                | "wasm32-wasi"
                | "wasm32-component"
        ) && requested.kind != base.kind
        {
            return Err(CodegenError::program(format!(
                "LLVM target triple `{triple}` does not match platform `{platform}`"
            )));
        }
        Ok(requested)
    }

    /// Target pointer-width primitive table for `LayoutEngine` and `specialize`.
    #[must_use]
    pub fn primitive_table(self) -> PrimitiveTable {
        if self.pointer_bits == 32 {
            PrimitiveTable::target_32()
        } else {
            PrimitiveTable::target_64()
        }
    }

    /// LLVM integer type matching target `size_t` / pointer width.
    #[must_use]
    pub const fn usize_ir(self) -> &'static str {
        if self.pointer_bits == 32 {
            "i32"
        } else {
            "i64"
        }
    }

    /// Byte size of `flick_header_t` on this target.
    #[must_use]
    pub const fn header_bytes(self) -> u32 {
        if self.pointer_bits == 32 { 20 } else { 24 }
    }
}
