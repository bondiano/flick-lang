//! Built-in in-process VM target (`--target vm`) on `flick_vm::{tier0, tier1, tier2}`.

#[cfg(feature = "vm")]
mod build;
#[cfg(feature = "vm")]
pub(crate) mod lower;
#[cfg(feature = "vm")]
mod run;
#[cfg(feature = "vm")]
mod run_image;
#[cfg(feature = "vm")]
mod test;
#[cfg(feature = "vm")]
mod test_report;

#[cfg(feature = "vm")]
use std::collections::BTreeMap;
#[cfg(feature = "vm")]
use std::path::PathBuf;
use std::process::ExitCode;

#[cfg(any(test, feature = "vm"))]
use flick_core::diagnostics::suggest;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
#[cfg(feature = "vm")]
use flick_core::project::TargetOverride;
#[cfg(any(test, feature = "vm"))]
use flick_core::project::config::TargetValue;
use flick_core::project::{Compilation, Project};
#[cfg(not(feature = "vm"))]
use flick_core::source::SourceMap;

use crate::args::{GlobalArguments, RunArguments, TestArguments};
use crate::backends::options;
use crate::commands::build::{BuildPlan, Emission};
#[cfg(not(feature = "vm"))]
use crate::report;

/// Supported VM execution tiers.
#[cfg(any(test, feature = "vm"))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum VmTier {
    /// Reference counted tier-0 executor (`flick_vm::tier0`).
    Tier0,
    /// Register bytecode tier-1 executor (`flick_vm::tier1`).
    Tier1,
    /// Cranelift-compiled native-loop tier-2 executor (`flick_vm::tier2`).
    Tier2,
}

#[cfg(any(test, feature = "vm"))]
impl VmTier {
    const VALID: [&str; 6] = ["0", "tier0", "1", "tier1", "2", "tier2"];

    fn parse(raw: &str) -> Option<Self> {
        match raw {
            "0" | "tier0" => Some(Self::Tier0),
            "1" | "tier1" => Some(Self::Tier1),
            "2" | "tier2" => Some(Self::Tier2),
            _ => None,
        }
    }

    /// Default tier for native runs and tests: tier 2 when `native-regions` is
    /// enabled, falling back cleanly to tier 1 otherwise.
    pub(crate) const fn default_tier() -> Self {
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        {
            Self::Tier2
        }
        #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
        {
            Self::Tier1
        }
    }
}

/// Whether the effective target for this command is `vm`.
pub(crate) fn is_vm_target(cli_target: Option<&str>, project: Option<&Project>) -> bool {
    options::resolve_target(cli_target, project).is_ok_and(|(choice, _)| choice.is_vm())
}

/// Validates `[target.vm]` in `project` and `--vm-tier`, returning the active tier.
#[cfg(any(test, feature = "vm"))]
pub(crate) fn resolve_tier(
    cli_tier: Option<&str>,
    project: Option<&Project>,
) -> Result<VmTier, Vec<Diagnostic>> {
    let mut diagnostics = Vec::new();
    let mut toml_tier: Option<VmTier> = None;

    if let Some(table) = project.and_then(|p| p.config.targets.get("vm")) {
        for (key, entry) in table {
            if key != "tier" {
                let mut diag = Diagnostic::error(
                    codes::P058,
                    format!("unknown option `{key}` in `[target.vm]` for `flick/vm`"),
                    entry.key_span,
                );
                if let Some(closest) = suggest::closest(key, ["tier"]) {
                    diag = diag.did_you_mean(entry.key_span, || Some(closest.to_owned()));
                }
                diagnostics.push(diag);
                continue;
            }
            match &entry.value {
                TargetValue::String(text) => {
                    if let Some(tier) = VmTier::parse(text) {
                        toml_tier = Some(tier);
                    } else {
                        let mut diag = Diagnostic::error(
                            codes::P058,
                            format!(
                                "invalid value `{text}` for option `tier` of `flick/vm`; \
                                 expected one of: `0`, `tier0`, `1`, `tier1`, `2`, `tier2`"
                            ),
                            entry.value_span,
                        );
                        if let Some(closest) = suggest::closest(text, VmTier::VALID) {
                            diag = diag
                                .did_you_mean(entry.value_span, || Some(format!("\"{closest}\"")));
                        }
                        diagnostics.push(diag);
                    }
                }
                _ => {
                    diagnostics.push(Diagnostic::error(
                        codes::P058,
                        "option `tier` of `flick/vm` expects a string \
                         (`\"0\"`, `\"tier0\"`, `\"1\"`, `\"tier1\"`, `\"2\"`, or `\"tier2\"`)",
                        entry.value_span,
                    ));
                }
            }
        }
    }

    let cli_parsed = match cli_tier {
        Some(raw) => {
            if let Some(tier) = VmTier::parse(raw) {
                Some(tier)
            } else {
                let mut diag = Diagnostic::new(
                    codes::P058,
                    Severity::Error,
                    format!(
                        "invalid VM tier `{raw}` for `--vm-tier`; \
                         expected one of: `0`, `tier0`, `1`, `tier1`, `2`, `tier2`"
                    ),
                );
                if let Some(closest) = suggest::closest(raw, VmTier::VALID) {
                    diag = diag
                        .with_fix(|| (format!("did you mean `--vm-tier {closest}`?"), Vec::new()));
                }
                diagnostics.push(diag);
                None
            }
        }
        None => None,
    };

    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok(cli_parsed
        .or(toml_tier)
        .unwrap_or_else(VmTier::default_tier))
}

/// Builds the compiler `TargetOverride` for the `vm` target.
#[cfg(feature = "vm")]
pub(super) fn target_override(
    target_overridden: bool,
    for_tests: bool,
    test_paths: Vec<PathBuf>,
    no_native_overrides: bool,
) -> TargetOverride {
    TargetOverride {
        target: Some("vm".to_owned()),
        target_overridden,
        backend: None,
        options: BTreeMap::new(),
        rt: Some(false),
        ui: None,
        effect_adapter: None,
        for_tests,
        test_paths,
        skip_backend_check_target: true,
        disable_native_overrides: no_native_overrides,
        repl_private_access: BTreeMap::new(),
    }
}

/// Emits standalone `.fvm` VM image artifacts for `flick build --target vm`.
pub(crate) fn build_artifacts(
    project: Option<&Project>,
    compilation: &Compilation,
    output: &BuildPlan,
) -> Emission {
    #[cfg(feature = "vm")]
    {
        build::artifacts(project, compilation, output)
    }
    #[cfg(not(feature = "vm"))]
    {
        let _ = (project, compilation, output);
        Emission {
            artifacts: Vec::new(),
            diagnostics: vec![disabled_diagnostic()],
        }
    }
}

/// Diagnostic emitted when `flick dev --target vm` is invoked.
pub(crate) fn unsupported_dev_diagnostic() -> Diagnostic {
    Diagnostic::new(
        codes::P012,
        Severity::Error,
        "`flick dev --target vm` is not supported yet; \
         use `flick run --target vm` or `flick test --target vm`",
    )
}

/// Diagnostic emitted when `flick inspect --emit output --target vm` is invoked.
pub(crate) fn unsupported_inspect_diagnostic() -> Diagnostic {
    Diagnostic::new(
        codes::P012,
        Severity::Error,
        "`flick inspect --emit output --target vm` is not supported yet; \
         use `--emit typed-ir`, `--emit iface`, or `--emit ast`",
    )
}

/// Diagnostic emitted when `--target vm` is selected in a build without the `vm` Cargo feature.
#[cfg(not(feature = "vm"))]
pub(crate) fn disabled_diagnostic() -> Diagnostic {
    Diagnostic::new(
        codes::P013,
        Severity::Error,
        "the `vm` target is not enabled in this build of `flick` \
         (compiled without the `vm` feature)",
    )
}

/// Status lines reported by `flick doctor --target vm`.
pub(crate) fn doctor_lines() -> Vec<(Option<bool>, String, String)> {
    #[cfg(all(
        feature = "vm",
        feature = "native-regions",
        not(target_arch = "wasm32")
    ))]
    {
        vec![(
            Some(true),
            "backend".to_owned(),
            "flick/vm (in-process, tier 2 default with Cranelift native loops; tier 1 and tier 0 oracle available)"
                .to_owned(),
        )]
    }
    #[cfg(all(
        feature = "vm",
        not(all(feature = "native-regions", not(target_arch = "wasm32")))
    ))]
    {
        vec![(
            Some(true),
            "backend".to_owned(),
            "flick/vm (in-process, tier 1 default; tier 0 oracle available)".to_owned(),
        )]
    }
    #[cfg(not(feature = "vm"))]
    {
        vec![(
            Some(false),
            "backend".to_owned(),
            "flick/vm is not enabled in this build (compiled without the `vm` feature)".to_owned(),
        )]
    }
}

/// Runs a project entry or standalone `.fl` file in process on the VM.
pub(crate) fn run(options: &RunArguments, global: &GlobalArguments) -> ExitCode {
    #[cfg(feature = "vm")]
    {
        run::run(options, global)
    }
    #[cfg(not(feature = "vm"))]
    {
        let _ = options;
        let diag = disabled_diagnostic();
        report::render(global, &SourceMap::default(), &[diag]);
        ExitCode::from(2)
    }
}

/// Runs project tests in process on the VM.
pub(crate) fn test(options: &TestArguments, global: &GlobalArguments) -> ExitCode {
    #[cfg(feature = "vm")]
    {
        test::test(options, global)
    }
    #[cfg(not(feature = "vm"))]
    {
        let _ = options;
        let diag = disabled_diagnostic();
        report::render(global, &SourceMap::default(), &[diag]);
        ExitCode::from(2)
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use flick_core::project::{Project, config};
    use flick_core::source::SourceMap;

    use super::*;

    fn project_from(toml: &str) -> Project {
        let mut sources = SourceMap::default();
        let file = sources.add("flick.toml", toml);
        Project {
            root: PathBuf::from("/project"),
            config: config::parse(toml, file).expect("valid config"),
            config_file: file,
            workspace: None,
        }
    }

    #[test]
    fn resolve_tier_accepts_default_and_tier0_and_rejects_invalid() {
        let default = VmTier::default_tier();
        assert_eq!(resolve_tier(None, None), Ok(default));
        let proj_default = project_from(
            "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\ntarget = \"vm\"\n",
        );
        assert_eq!(resolve_tier(None, Some(&proj_default)), Ok(default));

        let proj = project_from(
            "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\ntarget = \"vm\"\n\
             [target.vm]\ntier = \"tier0\"\n",
        );
        assert_eq!(resolve_tier(None, Some(&proj)), Ok(VmTier::Tier0));
        assert_eq!(resolve_tier(Some("0"), Some(&proj)), Ok(VmTier::Tier0));
        assert_eq!(resolve_tier(Some("tier0"), None), Ok(VmTier::Tier0));
        assert_eq!(resolve_tier(Some("1"), Some(&proj)), Ok(VmTier::Tier1));
        assert_eq!(resolve_tier(Some("tier1"), None), Ok(VmTier::Tier1));
        assert_eq!(resolve_tier(Some("2"), Some(&proj)), Ok(VmTier::Tier2));
        assert_eq!(resolve_tier(Some("tier2"), None), Ok(VmTier::Tier2));

        let proj_t1 = project_from(
            "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\ntarget = \"vm\"\n\
             [target.vm]\ntier = \"tier1\"\n",
        );
        assert_eq!(resolve_tier(None, Some(&proj_t1)), Ok(VmTier::Tier1));
        assert_eq!(resolve_tier(Some("0"), Some(&proj_t1)), Ok(VmTier::Tier0));
        assert_eq!(resolve_tier(Some("2"), Some(&proj_t1)), Ok(VmTier::Tier2));

        let proj_t2 = project_from(
            "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\ntarget = \"vm\"\n\
             [target.vm]\ntier = \"tier2\"\n",
        );
        assert_eq!(resolve_tier(None, Some(&proj_t2)), Ok(VmTier::Tier2));
        assert_eq!(resolve_tier(Some("1"), Some(&proj_t2)), Ok(VmTier::Tier1));

        let bad_cli = resolve_tier(Some("tier9"), None).expect_err("bad cli tier");
        assert_eq!(bad_cli[0].code, codes::P058);

        let bad_toml = project_from(
            "schema-version = 1\n[project]\nkind = \"lib\"\n[target.vm]\ntier = \"3\"\n",
        );
        let errs = resolve_tier(None, Some(&bad_toml)).expect_err("bad toml tier");
        assert_eq!(errs[0].code, codes::P058);
        assert!(errs[0].span.is_some());

        let unknown_key = project_from(
            "schema-version = 1\n[project]\nkind = \"lib\"\n[target.vm]\ntire = \"0\"\n",
        );
        let errs = resolve_tier(None, Some(&unknown_key)).expect_err("unknown key");
        assert_eq!(errs[0].code, codes::P058);
        assert!(errs[0].span.is_some());
    }
}
