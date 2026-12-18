//! Built-in in-process VM target (`--target vm`) on `flick_vm::{reference, engine, engine::native}`.

#[cfg(feature = "vm")]
mod binary;
#[cfg(feature = "vm")]
mod build;
pub(crate) mod check;
mod descriptor;
#[cfg(feature = "vm")]
mod extensions;
#[cfg(feature = "vm")]
pub(crate) mod lower;
#[cfg(feature = "vm")]
mod pin;
#[cfg(feature = "vm")]
mod run;
#[cfg(feature = "vm")]
mod run_attach;
#[cfg(feature = "vm")]
mod run_image;
#[cfg(feature = "vm")]
mod signals;
#[cfg(feature = "vm")]
pub(crate) mod test;
#[cfg(feature = "vm")]
mod test_report;

#[cfg(any(test, feature = "vm"))]
use std::collections::BTreeMap;
#[cfg(feature = "vm")]
use std::path::PathBuf;
use std::process::ExitCode;

#[cfg(any(test, feature = "vm"))]
use flick_backend::Verb;
#[cfg(any(test, feature = "vm"))]
use flick_core::diagnostics::suggest;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
#[cfg(feature = "vm")]
use flick_core::project::TargetOverride;
use flick_core::project::{Compilation, Project};
use flick_core::source::SourceMap;
#[cfg(any(test, feature = "vm"))]
use flick_core::source::Span;
#[cfg(feature = "vm")]
use flick_vm::runtime::{Distribution, Runtime};

#[cfg(feature = "vm")]
pub(crate) use binary::{RuntimeBinary, cache_identity, prepare_build};
pub(crate) use descriptor::descriptor;

use crate::args::{GlobalArguments, RunArguments, TestArguments};
use crate::backends::options;
use crate::commands::build::{BuildPlan, Emission};
#[cfg(not(feature = "vm"))]
use crate::report;
use crate::sources::FsHost;

/// Supported VM execution tiers: Reference, and the Engine with or without
/// native code.
#[cfg(any(test, feature = "vm"))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum VmTier {
    /// Reference, the counted-heap executor (`flick_vm::reference`).
    Reference,
    /// The Engine interpreting register bytecode (`flick_vm::engine`).
    Engine,
    /// The Engine with native code (`flick_vm::engine::native`).
    EngineNative,
}

/// Whether the Engine runs native code when nothing says otherwise: where
/// `native-regions` is built.
#[cfg(any(test, feature = "vm"))]
const NATIVE_BY_DEFAULT: bool = cfg!(all(feature = "native-regions", not(target_arch = "wasm32")));

#[cfg(any(test, feature = "vm"))]
impl VmTier {
    const NAMES: [&str; 2] = ["reference", "engine"];

    /// Selects the tier `name` names; `native` switches the Engine's native
    /// code and Reference ignores it.
    fn select(name: &str, native: Option<bool>) -> Option<Self> {
        match name {
            "reference" => Some(Self::Reference),
            "engine" => Some(Self::engine(native.unwrap_or(NATIVE_BY_DEFAULT))),
            _ => None,
        }
    }

    const fn engine(native: bool) -> Self {
        if native {
            Self::EngineNative
        } else {
            Self::Engine
        }
    }

    /// The tier a value from before the rename selected: `0`, `1` or `2`,
    /// each also written with a `tier` prefix.
    fn renamed(raw: &str) -> Option<Self> {
        match raw.strip_prefix("tier").unwrap_or(raw) {
            "0" => Some(Self::Reference),
            "1" => Some(Self::Engine),
            "2" => Some(Self::EngineNative),
            _ => None,
        }
    }

    /// The default tier for runs and tests: the Engine, with native code
    /// where `native-regions` is built.
    pub(crate) const fn default_tier() -> Self {
        Self::engine(NATIVE_BY_DEFAULT)
    }
}

/// The diagnostic for a tier `raw` given to `flag`; a value from before the
/// rename names its replacement.
#[cfg(any(test, feature = "vm"))]
fn invalid_tier(raw: &str, flag: &str, span: Option<Span>) -> Diagnostic {
    let message = match VmTier::renamed(raw) {
        Some(tier) => {
            let (cli, manifest) = match tier {
                VmTier::Reference => ("reference", "tier = \"reference\""),
                VmTier::Engine => (
                    "engine --native off",
                    "tier = \"engine\"` and `native = false",
                ),
                VmTier::EngineNative => ("engine", "tier = \"engine\""),
            };
            format!(
                "VM tier `{raw}` was renamed: use `{flag} {cli}` \
                 (in `[target.vm]`: `{manifest}`)"
            )
        }
        None => format!("invalid VM tier `{raw}` for `{flag}`; expected `reference` or `engine`"),
    };
    let mut diag = match span {
        Some(span) => Diagnostic::error(codes::P058, message, span),
        None => Diagnostic::new(codes::P058, Severity::Error, message),
    };
    if VmTier::renamed(raw).is_none()
        && let Some(closest) = suggest::closest(raw, VmTier::NAMES)
    {
        diag = diag.with_fix(|| (format!("did you mean `{flag} {closest}`?"), Vec::new()));
    }
    diag
}

/// Resolves the `tier` and `native` options of `flick/vm`; `span` locates a
/// tier written in `flick.toml`.
#[cfg(any(test, feature = "vm"))]
pub(crate) fn tier_from_options(
    tier: Option<&str>,
    native: Option<&str>,
    span: Option<Span>,
) -> Result<VmTier, Diagnostic> {
    let native = native.map(|value| value == "on");
    match tier {
        None => Ok(native.map_or_else(VmTier::default_tier, VmTier::engine)),
        Some(raw) => VmTier::select(raw, native).ok_or_else(|| invalid_tier(raw, "--tier", span)),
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
    resolve_tier_with_options(Verb::Run, cli_tier, &BTreeMap::new(), project)
}

/// Validates `[target.vm]`, backend CLI options, and `--vm-tier`, returning the active tier.
#[cfg(any(test, feature = "vm"))]
pub(crate) fn resolve_tier_with_options(
    verb: Verb,
    cli_tier: Option<&str>,
    backend_options: &BTreeMap<String, Vec<String>>,
    project: Option<&Project>,
) -> Result<VmTier, Vec<Diagnostic>> {
    let resolved = options::resolve(&descriptor(), verb, project, backend_options)?;
    resolved_tier(cli_tier, backend_options, project, &resolved)
}

#[cfg(any(test, feature = "vm"))]
fn resolved_tier(
    cli_tier: Option<&str>,
    backend_options: &BTreeMap<String, Vec<String>>,
    project: Option<&Project>,
    resolved: &options::ResolvedOptions,
) -> Result<VmTier, Vec<Diagnostic>> {
    let native = resolved.get("native");
    if let Some(raw) = cli_tier {
        let native = native.map(|value| value == "on");
        return VmTier::select(raw, native)
            .ok_or_else(|| vec![invalid_tier(raw, "--vm-tier", None)]);
    }
    // A tier from `--tier` has no span; one from `flick.toml` points at its value.
    let span = if backend_options.contains_key("tier") {
        None
    } else {
        project
            .and_then(|p| p.config.targets.get("vm"))
            .and_then(|table| table.get("tier"))
            .map(|entry| entry.value_span)
    };
    tier_from_options(resolved.get("tier"), native, span).map_err(|diag| vec![diag])
}

#[cfg(feature = "vm")]
pub(crate) fn resolve_runtime(
    cli: Option<&str>,
    project: Option<&Project>,
) -> Result<Runtime, Diagnostic> {
    let mut flags = BTreeMap::new();
    if let Some(name) = cli {
        flags.insert("runtime".to_owned(), vec![name.to_owned()]);
    }
    let resolved = options::resolve(&descriptor(), Verb::Run, project, &flags)
        .map_err(|mut diagnostics| diagnostics.remove(0))?;
    selected_runtime(&resolved)
}

#[cfg(feature = "vm")]
fn requested_distribution(resolved: &options::ResolvedOptions) -> Result<Distribution, Diagnostic> {
    resolved
        .get("runtime")
        .unwrap_or("dev")
        .parse()
        .map_err(|e: String| Diagnostic::new(codes::P058, Severity::Error, e))
}

#[cfg(feature = "vm")]
fn selected_runtime(resolved: &options::ResolvedOptions) -> Result<Runtime, Diagnostic> {
    let distribution = requested_distribution(resolved)?;
    let runtime = Runtime::select(distribution)
        .map_err(|e| Diagnostic::new(codes::P012, Severity::Error, e))?;
    tracing::debug!(%distribution, "selected VM runtime");
    Ok(runtime)
}

#[cfg(feature = "vm")]
#[derive(Clone, Copy)]
struct Execution {
    tier: VmTier,
    runtime: Runtime,
    explicit_tier: bool,
}

#[cfg(feature = "vm")]
fn resolve_execution(
    verb: Verb,
    cli_tier: Option<&str>,
    flags: &BTreeMap<String, Vec<String>>,
    project: Option<&Project>,
) -> Result<Execution, Vec<Diagnostic>> {
    let resolved = options::resolve(&descriptor(), verb, project, flags)?;
    let tier = resolved_tier(cli_tier, flags, project, &resolved)?;
    let runtime = selected_runtime(&resolved).map_err(|e| vec![e])?;
    Ok(Execution {
        tier,
        runtime,
        explicit_tier: cli_tier.is_some() || resolved.get("tier").is_some(),
    })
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
        external_interfaces: BTreeMap::new(),
        external_privates: BTreeMap::new(),
    }
}

/// Emits standalone `.fvm` VM image artifacts for `flick build --target vm`
/// and, with `--store`, pins each entry's program and image in that store,
/// printing each entry's name and root on stdout.
pub(crate) fn build_artifacts(
    host: &FsHost,
    sources: &mut SourceMap,
    project: Option<&Project>,
    compilation: &Compilation,
    output: &BuildPlan,
) -> Emission {
    #[cfg(feature = "vm")]
    {
        let mut emission = build::artifacts(project, compilation, output);
        if let Some(dir) = output.options.get("store")
            && emission.diagnostics.is_empty()
        {
            let pinned = pin::pin(
                host,
                sources,
                project,
                compilation,
                &output.entries,
                output.release,
                &emission.artifacts,
                &host.cwd.join(dir),
            );
            match pinned {
                Ok(pinned) => {
                    for (name, root) in pinned {
                        println!("{name} {root}");
                    }
                }
                Err(diagnostic) => emission.diagnostics.push(diagnostic),
            }
        }
        emission
    }
    #[cfg(not(feature = "vm"))]
    {
        let _ = (host, sources, project, compilation, output);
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
            "flick/vm (in-process, the Engine with native code by default; `--native off` and Reference available)"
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
            "flick/vm (in-process, the Engine without native code by default; Reference available)"
                .to_owned(),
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

    fn vm_project(table: &str) -> Project {
        project_from(&format!(
            "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\ntarget = \"vm\"\n\
             [target.vm]\n{table}"
        ))
    }

    fn cli(options: &[(&str, &str)]) -> BTreeMap<String, Vec<String>> {
        options
            .iter()
            .map(|(key, value)| ((*key).to_owned(), vec![(*value).to_owned()]))
            .collect()
    }

    #[test]
    fn resolve_tier_accepts_default_and_reference_and_rejects_invalid() {
        let default = VmTier::default_tier();
        assert_eq!(resolve_tier(None, None), Ok(default));
        let proj_default = project_from(
            "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\ntarget = \"vm\"\n",
        );
        assert_eq!(resolve_tier(None, Some(&proj_default)), Ok(default));

        let proj = vm_project("tier = \"reference\"\n");
        assert_eq!(resolve_tier(None, Some(&proj)), Ok(VmTier::Reference));
        assert_eq!(resolve_tier(Some("reference"), None), Ok(VmTier::Reference));
        assert_eq!(resolve_tier(Some("engine"), Some(&proj)), Ok(default));

        let proj_engine = vm_project("tier = \"engine\"\n");
        assert_eq!(resolve_tier(None, Some(&proj_engine)), Ok(default));
        assert_eq!(
            resolve_tier(Some("reference"), Some(&proj_engine)),
            Ok(VmTier::Reference)
        );

        let bad_cli = resolve_tier(Some("enigne"), None).expect_err("bad cli tier");
        assert_eq!(bad_cli[0].code, codes::P058);
        assert!(
            bad_cli[0]
                .message
                .contains("expected `reference` or `engine`")
        );

        let bad_toml = vm_project("tier = \"3\"\n");
        let errs = resolve_tier(None, Some(&bad_toml)).expect_err("bad toml tier");
        assert_eq!(errs[0].code, codes::P058);
        assert!(errs[0].span.is_some());

        let unknown_key = vm_project("tire = \"reference\"\n");
        let errs = resolve_tier(None, Some(&unknown_key)).expect_err("unknown key");
        assert_eq!(errs[0].code, codes::P058);
        assert!(errs[0].span.is_some());
    }

    #[test]
    fn native_switches_the_engine_and_reference_ignores_it() {
        let run = |cli_tier, options: &[(&str, &str)], project: Option<&Project>| {
            resolve_tier_with_options(Verb::Run, cli_tier, &cli(options), project)
        };
        assert_eq!(run(None, &[("native", "off")], None), Ok(VmTier::Engine));
        assert_eq!(
            run(None, &[("native", "on")], None),
            Ok(VmTier::EngineNative)
        );
        assert_eq!(
            run(Some("engine"), &[("native", "off")], None),
            Ok(VmTier::Engine)
        );
        assert_eq!(
            run(Some("reference"), &[("native", "on")], None),
            Ok(VmTier::Reference)
        );
        assert_eq!(
            run(None, &[("tier", "engine"), ("native", "on")], None),
            Ok(VmTier::EngineNative)
        );

        let off = vm_project("tier = \"engine\"\nnative = false\n");
        assert_eq!(run(None, &[], Some(&off)), Ok(VmTier::Engine));
        assert_eq!(
            run(None, &[("native", "on")], Some(&off)),
            Ok(VmTier::EngineNative)
        );
        let on = vm_project("native = true\n");
        assert_eq!(run(None, &[], Some(&on)), Ok(VmTier::EngineNative));
        let text = vm_project("native = \"yes\"\n");
        assert_eq!(
            run(None, &[], Some(&text)).expect_err("bad native")[0].code,
            codes::P058
        );
    }

    #[test]
    fn every_tier_from_before_the_rename_names_its_replacement() {
        for (digit, cli, manifest) in [
            ("0", "--vm-tier reference", "tier = \"reference\""),
            (
                "1",
                "--vm-tier engine --native off",
                "tier = \"engine\"` and `native = false",
            ),
            ("2", "--vm-tier engine", "tier = \"engine\""),
        ] {
            for old in [digit.to_owned(), format!("tier{digit}")] {
                let errs = resolve_tier(Some(&old), None).expect_err("renamed tier");
                assert_eq!(errs[0].code, codes::P058);
                let message = &errs[0].message;
                assert!(
                    message.contains(&format!("VM tier `{old}` was renamed")),
                    "{message}"
                );
                assert!(message.contains(&format!("`{cli}`")), "{message}");
                assert!(message.contains(manifest), "{message}");

                let proj = vm_project(&format!("tier = \"{old}\"\n"));
                let errs = resolve_tier(None, Some(&proj)).expect_err("renamed manifest tier");
                assert!(errs[0].span.is_some());
                let flag = cli.replace("--vm-tier", "--tier");
                assert!(
                    errs[0].message.contains(&format!("`{flag}`")),
                    "{}",
                    errs[0].message
                );
            }
        }
    }
}
