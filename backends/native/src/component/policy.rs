//! Build profile and orthogonal LLVM optimization policy resolution (`#2555`).
//!
//! Separates Flick IR passes (driven by `TargetRequest.profile`), LLVM IR pass
//! pipelines (`llvm-opt`), target machine codegen (`llc-opt`), debug metadata
//! (`debug-info`), LTO (`lto`), and opt-in PGO training (`pgo-profile`) while
//! preserving existing `debug` and `release` defaults and refusing unsupported
//! target/capability combinations explicitly.

use flick_backend::{
    BuildRequest, Diagnostic, OptionDescriptor, Parameter, Profile, Severity, ValueKind, Verb,
};

use crate::codegen::target::TargetKind;

/// Named high-level build profile.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptProfile {
    Debug,
    Dev,
    Fast,
    Release,
    Max,
}

impl OptProfile {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Debug => "debug",
            Self::Dev => "dev",
            Self::Fast => "fast",
            Self::Release => "release",
            Self::Max => "max",
        }
    }

    fn parse(raw: &str) -> Option<Self> {
        match raw {
            "debug" => Some(Self::Debug),
            "dev" => Some(Self::Dev),
            "fast" => Some(Self::Fast),
            "release" => Some(Self::Release),
            "max" => Some(Self::Max),
            _ => None,
        }
    }
}

/// Optimization level for LLVM IR passes (`opt`) or target codegen (`llc`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptLevel {
    O0,
    O1,
    O2,
    O3,
}

impl OptLevel {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::O0 => "O0",
            Self::O1 => "O1",
            Self::O2 => "O2",
            Self::O3 => "O3",
        }
    }

    #[must_use]
    pub const fn clang_flag(self) -> &'static str {
        match self {
            Self::O0 => "-O0",
            Self::O1 => "-O1",
            Self::O2 => "-O2",
            Self::O3 => "-O3",
        }
    }

    #[must_use]
    pub const fn llc_flag(self) -> &'static str {
        self.clang_flag()
    }

    #[must_use]
    pub fn opt_passes(self, lto: LtoPolicy) -> String {
        match (self, lto) {
            (Self::O0, _) => "verify".into(),
            (level, LtoPolicy::Thin) => format!("verify,thinlto-pre-link<{}>", level.as_str()),
            (level, LtoPolicy::None | LtoPolicy::Full) => {
                format!("verify,default<{}>", level.as_str())
            }
        }
    }

    fn parse(raw: &str) -> Option<Self> {
        match raw {
            "O0" | "0" => Some(Self::O0),
            "O1" | "1" => Some(Self::O1),
            "O2" | "2" => Some(Self::O2),
            "O3" | "3" => Some(Self::O3),
            _ => None,
        }
    }
}

/// Debug information emission policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DebugInfoPolicy {
    Full,
    LineTables,
    None,
}

impl DebugInfoPolicy {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Full => "full",
            Self::LineTables => "line-tables",
            Self::None => "none",
        }
    }

    #[must_use]
    pub const fn emit_llvm_debug(self) -> bool {
        matches!(self, Self::Full | Self::LineTables)
    }

    fn parse(raw: &str) -> Option<Self> {
        match raw {
            "full" => Some(Self::Full),
            "line-tables" => Some(Self::LineTables),
            "none" => Some(Self::None),
            _ => None,
        }
    }
}

/// Link-time optimization policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LtoPolicy {
    None,
    Thin,
    Full,
}

impl LtoPolicy {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Thin => "thin",
            Self::Full => "full",
        }
    }

    fn parse(raw: &str) -> Option<Self> {
        match raw {
            "none" => Some(Self::None),
            "thin" => Some(Self::Thin),
            "full" => Some(Self::Full),
            _ => None,
        }
    }
}

/// Fully resolved orthogonal optimization and link policy for one native build.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildPolicy {
    pub profile: OptProfile,
    pub flick_opt: bool,
    pub llvm_opt: OptLevel,
    pub llc_opt: OptLevel,
    pub debug_info: DebugInfoPolicy,
    pub lto: LtoPolicy,
    pub pgo_profile: Option<String>,
    pub vm_profile: Option<String>,
}

fn opt_error(message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        code: "P012".into(),
        severity: Severity::Error,
        message: message.into(),
        span: None,
        notes: Vec::new(),
    }]
}

fn find_opt<'a>(request: &'a BuildRequest, key: &str) -> Option<&'a str> {
    let prefixed = format!("option.{key}");
    request
        .target
        .options
        .iter()
        .rev()
        .find(|o| o.key == key || o.key == prefixed)
        .map(|o| o.value.as_str())
}

impl BuildPolicy {
    /// Resolves orthogonal LLVM optimization, debug, LTO, and PGO policies from
    /// `request`, enforcing explicit unsupported-capability checks for `target`.
    #[expect(
        clippy::too_many_lines,
        reason = "resolves all orthogonal optimization, debug, LTO, PGO, and VM profile options together"
    )]
    pub fn resolve(request: &BuildRequest, target: TargetKind) -> Result<Self, Vec<Diagnostic>> {
        let profile = match find_opt(request, "build.profile") {
            Some(raw) => OptProfile::parse(raw).ok_or_else(|| {
                opt_error(format!(
                    "unknown build profile `{raw}`; expected debug, dev, fast, release, or max"
                ))
            })?,
            None => match request.target.profile {
                Profile::Debug => OptProfile::Debug,
                Profile::Release => OptProfile::Release,
            },
        };

        let (def_llvm, def_llc, def_debug, def_lto) = match profile {
            OptProfile::Debug | OptProfile::Dev => (
                OptLevel::O0,
                OptLevel::O0,
                DebugInfoPolicy::Full,
                LtoPolicy::None,
            ),
            OptProfile::Fast => (
                OptLevel::O1,
                OptLevel::O1,
                DebugInfoPolicy::Full,
                LtoPolicy::None,
            ),
            OptProfile::Release => (
                OptLevel::O2,
                OptLevel::O2,
                DebugInfoPolicy::LineTables,
                LtoPolicy::None,
            ),
            OptProfile::Max => {
                let default_lto = match target {
                    TargetKind::LinuxX86_64 => LtoPolicy::Thin,
                    TargetKind::LinuxAarch64 | TargetKind::Wasm32 => LtoPolicy::None,
                };
                (
                    OptLevel::O3,
                    OptLevel::O3,
                    DebugInfoPolicy::None,
                    default_lto,
                )
            }
        };

        let llvm_opt = match find_opt(request, "llvm-opt") {
            Some(raw) => OptLevel::parse(raw).ok_or_else(|| {
                opt_error(format!(
                    "invalid `--llvm-opt {raw}`; expected O0, O1, O2, or O3"
                ))
            })?,
            None => def_llvm,
        };
        let llc_opt = match find_opt(request, "llc-opt") {
            Some(raw) => OptLevel::parse(raw).ok_or_else(|| {
                opt_error(format!(
                    "invalid `--llc-opt {raw}`; expected O0, O1, O2, or O3"
                ))
            })?,
            None => def_llc,
        };
        let debug_info = match find_opt(request, "debug-info") {
            Some(raw) => DebugInfoPolicy::parse(raw).ok_or_else(|| {
                opt_error(format!(
                    "invalid `--debug-info {raw}`; expected full, line-tables, or none"
                ))
            })?,
            None => def_debug,
        };
        let lto = match find_opt(request, "lto") {
            Some(raw) => LtoPolicy::parse(raw).ok_or_else(|| {
                opt_error(format!(
                    "invalid `--lto {raw}`; expected none, thin, or full"
                ))
            })?,
            None => def_lto,
        };
        let pgo_profile = find_opt(request, "pgo-profile")
            .filter(|s| !s.is_empty())
            .map(str::to_owned);
        let vm_profile = find_opt(request, "vm-profile")
            .filter(|s| !s.is_empty())
            .map(str::to_owned);

        if target == TargetKind::Wasm32 && lto != LtoPolicy::None {
            return Err(opt_error(format!(
                "LTO policy `{}` is not supported on target `wasm32-unknown-unknown`; use `--lto none` or a native ELF target",
                lto.as_str()
            )));
        }
        if target == TargetKind::Wasm32 && pgo_profile.is_some() {
            return Err(opt_error(
                "PGO training profile (`--pgo-profile`) is not supported on target `wasm32-unknown-unknown`",
            ));
        }

        Ok(Self {
            profile,
            flick_opt: request.target.profile == Profile::Release,
            llvm_opt,
            llc_opt,
            debug_info,
            lto,
            pgo_profile,
            vm_profile,
        })
    }

    /// Serializes resolved policy metadata into `exports.json` for traceability.
    #[must_use]
    pub fn to_json(&self) -> serde_json::Value {
        serde_json::json!({
            "profile": self.profile.as_str(),
            "flick_opt": self.flick_opt,
            "llvm_opt": self.llvm_opt.as_str(),
            "llc_opt": self.llc_opt.as_str(),
            "debug_info": self.debug_info.as_str(),
            "lto": self.lto.as_str(),
            "pgo_profile": self.pgo_profile,
            "vm_profile": self.vm_profile,
        })
    }
}

/// Backend-declared orthogonal optimization options exposed on CLI and `[target.native]`.
#[must_use]
pub fn option_descriptors() -> Vec<OptionDescriptor> {
    let verbs = vec![Verb::Build, Verb::Run];
    vec![
        OptionDescriptor {
            parameter: Parameter {
                name: "llvm-opt".into(),
                kind: ValueKind::Text,
                help: "LLVM IR optimization pipeline level (`O0`, `O1`, `O2`, `O3`).".into(),
                required: false,
                multiple: false,
            },
            default: None,
            implicit_value: None,
            choices: ["O0", "O1", "O2", "O3"].map(str::to_owned).into(),
            verbs: verbs.clone(),
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "llc-opt".into(),
                kind: ValueKind::Text,
                help: "LLVM target machine optimization level (`O0`, `O1`, `O2`, `O3`).".into(),
                required: false,
                multiple: false,
            },
            default: None,
            implicit_value: None,
            choices: ["O0", "O1", "O2", "O3"].map(str::to_owned).into(),
            verbs: verbs.clone(),
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "debug-info".into(),
                kind: ValueKind::Text,
                help: "Debug information level (`full`, `line-tables`, `none`).".into(),
                required: false,
                multiple: false,
            },
            default: None,
            implicit_value: None,
            choices: ["full", "line-tables", "none"].map(str::to_owned).into(),
            verbs: verbs.clone(),
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "lto".into(),
                kind: ValueKind::Text,
                help: "Link-time optimization policy (`none`, `thin`, `full`; native ELF only).".into(),
                required: false,
                multiple: false,
            },
            default: None,
            implicit_value: None,
            choices: ["none", "thin", "full"].map(str::to_owned).into(),
            verbs: verbs.clone(),
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "pgo-profile".into(),
                kind: ValueKind::Path,
                help: "Optional explicit LLVM instrumentation PGO profile (`.profdata`) for `-fprofile-instr-use` (native ELF only; distinct from `--vm-profile`).".into(),
                required: false,
                multiple: false,
            },
            default: None,
            implicit_value: None,
            choices: Vec::new(),
            verbs: verbs.clone(),
        },
        OptionDescriptor {
            parameter: Parameter {
                name: "vm-profile".into(),
                kind: ValueKind::Path,
                help: "Optional explicit CBOR VM profile (`flick.vm-profile` v1) guiding specialization priority and LLVM `!prof` metadata (omitted by default for deterministic builds).".into(),
                required: false,
                multiple: false,
            },
            default: None,
            implicit_value: None,
            choices: Vec::new(),
            verbs,
        },
    ]
}

#[cfg(test)]
mod tests {
    use flick_backend::{
        BackendId, BackendPin, BuildRequest, Environment, Mode, OptionValue, Profile, TargetRequest,
    };

    use super::*;

    fn req(profile: Profile, options: Vec<(&str, &str)>) -> BuildRequest {
        BuildRequest {
            backend: BackendPin {
                identity: BackendId {
                    id: "flick/native".into(),
                    version: "0.5.0".into(),
                },
                sha256: "0".repeat(64),
            },
            target: TargetRequest {
                backend_api: "0.1.0".into(),
                ir_version: "0.37.0".into(),
                language_version: "0.5.0".into(),
                runtime_abis: Vec::new(),
                environment: Environment {
                    backend: "native".into(),
                    platform: "linux-x86_64".into(),
                },
                tags: vec!["native".into()],
                host_package: None,
                profile,
                mode: Mode::WholeProgram,
                required_capabilities: Vec::new(),
                options: options
                    .into_iter()
                    .map(|(k, v)| OptionValue {
                        key: k.into(),
                        value: v.into(),
                    })
                    .collect(),
            },
            program: Vec::new(),
            module_root: None,
            modules: Vec::new(),
            sources: Vec::new(),
            inputs: Vec::new(),
            projections: Vec::new(),
            package_targets: Vec::new(),
            root_handlers: Vec::new(),
            foreign: Vec::new(),
            inline_foreign: Vec::new(),
            entries: Vec::new(),
            exports: Vec::new(),
            headers: None,
            test_roots: Vec::new(),
            toolchains: Vec::new(),
            runtime_dependencies: Vec::new(),
            declared_dependencies: None,
        }
    }

    #[test]
    fn default_profiles_map_distinct_orthogonal_policies() {
        let dbg = BuildPolicy::resolve(&req(Profile::Debug, vec![]), TargetKind::LinuxX86_64)
            .expect("debug");
        assert_eq!(dbg.profile, OptProfile::Debug);
        assert_eq!(dbg.llvm_opt, OptLevel::O0);
        assert_eq!(dbg.debug_info, DebugInfoPolicy::Full);
        assert_eq!(dbg.lto, LtoPolicy::None);
        assert_eq!(dbg.pgo_profile, None);
        assert_eq!(dbg.vm_profile, None);

        let fast = BuildPolicy::resolve(
            &req(Profile::Release, vec![("build.profile", "fast")]),
            TargetKind::LinuxX86_64,
        )
        .expect("fast");
        assert_eq!(fast.profile, OptProfile::Fast);
        assert_eq!(fast.llvm_opt, OptLevel::O1);
        assert_eq!(fast.llc_opt, OptLevel::O1);
        assert_eq!(fast.debug_info, DebugInfoPolicy::Full);
        assert_eq!(fast.lto, LtoPolicy::None);

        let rel = BuildPolicy::resolve(&req(Profile::Release, vec![]), TargetKind::LinuxX86_64)
            .expect("release");
        assert_eq!(rel.profile, OptProfile::Release);
        assert_eq!(rel.llvm_opt, OptLevel::O2);
        assert_eq!(rel.debug_info, DebugInfoPolicy::LineTables);
        assert_eq!(rel.lto, LtoPolicy::None);

        let max = BuildPolicy::resolve(
            &req(Profile::Release, vec![("build.profile", "max")]),
            TargetKind::LinuxX86_64,
        )
        .expect("max");
        assert_eq!(max.profile, OptProfile::Max);
        assert_eq!(max.llvm_opt, OptLevel::O3);
        assert_eq!(max.llc_opt, OptLevel::O3);
        assert_eq!(max.debug_info, DebugInfoPolicy::None);
        assert_eq!(max.lto, LtoPolicy::Thin);
        assert_eq!(
            max.llvm_opt.opt_passes(max.lto),
            "verify,thinlto-pre-link<O3>"
        );
    }

    #[test]
    fn orthogonal_overrides_and_wasm32_unsupported_capability_refusal() {
        let rel_thin = BuildPolicy::resolve(
            &req(
                Profile::Release,
                vec![("option.lto", "thin"), ("option.debug-info", "full")],
            ),
            TargetKind::LinuxX86_64,
        )
        .expect("release + thin lto");
        assert_eq!(rel_thin.llvm_opt, OptLevel::O2);
        assert_eq!(rel_thin.lto, LtoPolicy::Thin);
        assert_eq!(rel_thin.debug_info, DebugInfoPolicy::Full);

        // Wasm32 explicitly refuses unsupported LTO and PGO capabilities.
        let err_lto = BuildPolicy::resolve(
            &req(Profile::Release, vec![("option.lto", "thin")]),
            TargetKind::Wasm32,
        )
        .expect_err("wasm32 thin lto must fail");
        assert_eq!(err_lto[0].code, "P012");
        assert!(
            err_lto[0]
                .message
                .contains("not supported on target `wasm32")
        );

        let err_pgo = BuildPolicy::resolve(
            &req(
                Profile::Release,
                vec![("option.pgo-profile", "prof.profdata")],
            ),
            TargetKind::Wasm32,
        )
        .expect_err("wasm32 pgo must fail");
        assert_eq!(err_pgo[0].code, "P012");
        assert!(err_pgo[0].message.contains("PGO training profile"));

        // Max on wasm32 defaults LTO to none so `flick build --target native --triple wasm32-unknown-unknown --profile max` works cleanly.
        let max_wasm = BuildPolicy::resolve(
            &req(
                Profile::Release,
                vec![
                    ("build.profile", "max"),
                    ("option.vm-profile", "profiles/train.vmprof"),
                ],
            ),
            TargetKind::Wasm32,
        )
        .expect("max wasm32 with vm-profile");
        assert_eq!(max_wasm.llvm_opt, OptLevel::O3);
        assert_eq!(max_wasm.lto, LtoPolicy::None);
        assert_eq!(
            max_wasm.vm_profile.as_deref(),
            Some("profiles/train.vmprof")
        );

        let descs = option_descriptors();
        for name in ["pgo-profile", "vm-profile"] {
            let opt = descs
                .iter()
                .find(|d| d.parameter.name == name)
                .expect("profile option declared");
            assert_eq!(opt.parameter.kind, ValueKind::Path);
        }
    }
}
