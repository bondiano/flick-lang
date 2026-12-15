use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::PathBuf;

use flick_backend::command::{Parameter, ValueKind};
use flick_backend::{
    BackendId, Descriptor, Environment, Mode, NamedRange, OptionDescriptor, Profile, Verb,
    VersionRange,
};
use flick_core::diagnostics::codes;
use flick_core::project::{Project, config, official_backends};
use flick_core::source::SourceMap;

use super::scan::scan_argv;
use super::{TargetChoice, resolve, resolve_target};

fn range() -> VersionRange {
    VersionRange {
        minimum: "0.1.0".into(),
        maximum_exclusive: "0.2.0".into(),
    }
}

fn js_descriptor() -> Descriptor {
    Descriptor {
        identity: BackendId {
            id: "flick/js".into(),
            version: "0.1.0".into(),
        },
        backend_api: range(),
        ir: range(),
        language: range(),
        runtime_abis: vec![NamedRange {
            name: "flickrt".into(),
            versions: range(),
        }],
        environments: vec![Environment {
            backend: "js".into(),
            platform: "node".into(),
        }],
        tags: vec!["js".into()],
        axes: vec![],
        profiles: vec![Profile::Debug, Profile::Release],
        modes: vec![Mode::WholeProgram, Mode::PerModule],
        capabilities: vec![],
        launch_runtimes: vec!["node".into()],
        host_tools: vec!["node".into(), "pnpm".into()],
        projections: vec![],
        stages_by_class_option: Some(flick_backend::OptionValue {
            key: "runtime".into(),
            value: "rt".into(),
        }),
        foreign_extension: None,
        foreign_suffixes: vec![],
        handled_services: vec![],
        foreign_adapters: vec![],
        type_form_attributes: vec![],
        value_abi: None,
        options: vec![
            OptionDescriptor {
                parameter: Parameter {
                    name: "typescript".into(),
                    kind: ValueKind::Flag,
                    multiple: false,
                    required: false,
                    help: "Emit TypeScript.".into(),
                },
                default: Some("false".into()),
                implicit_value: None,
                choices: vec![],
                verbs: vec![Verb::Build, Verb::Inspect],
            },
            OptionDescriptor {
                parameter: Parameter {
                    name: "declarations".into(),
                    kind: ValueKind::Flag,
                    multiple: false,
                    required: false,
                    help: "Emit declarations.".into(),
                },
                default: Some("false".into()),
                implicit_value: None,
                choices: vec![],
                verbs: vec![Verb::Build],
            },
            OptionDescriptor {
                parameter: Parameter {
                    name: "runtime".into(),
                    kind: ValueKind::Text,
                    multiple: false,
                    required: false,
                    help: "JS runtime.".into(),
                },
                default: Some("rt".into()),
                implicit_value: None,
                choices: vec!["rt".into(), "effect".into()],
                verbs: vec![Verb::Build, Verb::Run, Verb::Dev, Verb::Test, Verb::Inspect],
            },
            OptionDescriptor {
                parameter: Parameter {
                    name: "devtools".into(),
                    kind: ValueKind::Text,
                    multiple: false,
                    required: false,
                    help: "DevTools URL.".into(),
                },
                default: None,
                implicit_value: Some("ws://localhost:34437".into()),
                choices: vec![],
                verbs: vec![Verb::Run, Verb::Dev],
            },
        ],
    }
}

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
fn backend_fuel_is_a_positive_host_option_for_component_generation() {
    use crate::args::CommandArguments;
    use clap::Parser;

    for verb in ["build", "run", "dev", "test", "inspect"] {
        let mut args = vec!["flick", verb];
        if verb == "inspect" {
            args.extend(["App", "--emit", "output"]);
        }
        args.push("--backend-fuel");
        let parse = |value| CommandArguments::try_parse_from(args.iter().copied().chain([value]));
        assert!(parse("30000000000").is_ok(), "{verb}");
        for invalid in ["0", "-1", "none", "18446744073709551616"] {
            assert!(parse(invalid).is_err(), "{verb} accepted {invalid}");
        }
    }
}

#[test]
fn removed_cli_flags_fail_with_p057_and_stop_at_double_dash() {
    let cases: &[(&[&str], &str)] = &[
        (&["build", "--emit", "js"], "--target js"),
        (&["build", "--emit=js"], "--target js"),
        (&["build", "--emit", "ts"], "--target js --typescript"),
        (&["build", "--emit=ts"], "--target js --typescript"),
        (&["build", "--emit", "go"], "--target go"),
        (&["build", "--emit=go"], "--target go"),
        (&["build", "--emit-dts"], "--declarations"),
        (&["build", "--rt"], "--runtime rt"),
        (&["test", "--emit", "js"], "--target js"),
        (&["test", "--emit", "go"], "--target go"),
        (&["test", "--rt"], "--runtime rt"),
        (&["run", "--rt"], "--runtime rt"),
        (&["dev", "--rt"], "--runtime rt"),
        (
            &["inspect", "App.Main", "--emit", "js"],
            "--emit output --target js",
        ),
        (
            &["inspect", "App.Main", "--emit=ts"],
            "--emit output --target js --typescript",
        ),
    ];
    for (argv, expected_fix) in cases {
        let os: Vec<OsString> = argv.iter().map(OsString::from).collect();
        let scan = scan_argv(&os);
        let diag = scan
            .removed
            .unwrap_or_else(|| panic!("expected P057 for {argv:?}"));
        assert_eq!(diag.code, codes::P057, "{argv:?}");
        let fixes = format!("{:?}", diag.fixes);
        assert!(fixes.contains(expected_fix), "{argv:?}: {fixes}");
    }
    // Passthrough after `--` is untouched.
    let passthrough: Vec<OsString> = ["run", "app", "--", "--rt", "--emit", "go", "--emit-dts"]
        .iter()
        .map(OsString::from)
        .collect();
    assert!(scan_argv(&passthrough).removed.is_none());
    // Valid `inspect --emit output` and `build --emit-ir` are untouched.
    let ok_inspect: Vec<OsString> = ["inspect", "App.Main", "--emit", "output"]
        .iter()
        .map(OsString::from)
        .collect();
    let scanned_output = scan_argv(&ok_inspect);
    assert!(scanned_output.removed.is_none());
    assert_eq!(scanned_output.emit.as_deref(), Some("output"));

    let ok_iface: Vec<OsString> = ["inspect", "App.Main", "--emit=iface"]
        .iter()
        .map(OsString::from)
        .collect();
    let scanned_iface = scan_argv(&ok_iface);
    assert!(scanned_iface.removed.is_none());
    assert_eq!(scanned_iface.emit.as_deref(), Some("iface"));

    let ok_ir: Vec<OsString> = ["build", "--emit-ir", "json"]
        .iter()
        .map(OsString::from)
        .collect();
    assert!(scan_argv(&ok_ir).removed.is_none());
}

#[test]
fn resolve_merges_cli_over_toml_over_defaults_and_scopes_by_verb() {
    let desc = js_descriptor();
    let project = project_from(
        "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[target.js]\ntypescript = true\ndeclarations = true\nruntime = \"effect\"\ndevtools = true\n",
    );
    // On `build`, typescript/declarations/runtime are active; devtools is validated in TOML
    // but not activated for `build`.
    let built = resolve(&desc, Verb::Build, Some(&project), &BTreeMap::new()).expect("build");
    assert!(built.flag("typescript"));
    assert!(built.flag("declarations"));
    assert_eq!(built.get("runtime"), Some("effect"));
    assert_eq!(built.get("devtools"), None);

    // CLI overrides TOML.
    let mut cli = BTreeMap::new();
    cli.insert("runtime".into(), vec!["rt".into()]);
    let overridden = resolve(&desc, Verb::Build, Some(&project), &cli).expect("override");
    assert_eq!(overridden.get("runtime"), Some("rt"));
    assert_ne!(built.cache_key(), overridden.cache_key());

    // On `run`, devtools = true expands to implicit value, while Build-only flags stay inactive.
    let run = resolve(&desc, Verb::Run, Some(&project), &BTreeMap::new()).expect("run");
    assert_eq!(run.get("devtools"), Some("ws://localhost:34437"));
    assert_eq!(run.get("runtime"), Some("effect"));
    assert_eq!(run.get("typescript"), None);
    assert_eq!(run.get("declarations"), None);
}

#[test]
fn resolve_rejects_unknown_toml_keys_wrong_types_and_bad_choices_with_p058() {
    let desc = js_descriptor();
    let typo = project_from(
        "schema-version = 1\n[project]\nkind = \"lib\"\n[target.js]\ntypscript = true\n",
    );
    let errs = resolve(&desc, Verb::Build, Some(&typo), &BTreeMap::new()).expect_err("typo");
    assert_eq!(errs[0].code, codes::P058);
    assert!(errs[0].span.is_some());
    assert!(format!("{:?}", errs[0].fixes).contains("typescript"));

    let bad_type = project_from(
        "schema-version = 1\n[project]\nkind = \"lib\"\n[target.js]\ntypescript = \"yes\"\n",
    );
    let errs =
        resolve(&desc, Verb::Build, Some(&bad_type), &BTreeMap::new()).expect_err("bad type");
    assert_eq!(errs[0].code, codes::P058);

    let bad_choice = project_from(
        "schema-version = 1\n[project]\nkind = \"lib\"\n[target.js]\nruntime = \"efect\"\n",
    );
    let errs =
        resolve(&desc, Verb::Build, Some(&bad_choice), &BTreeMap::new()).expect_err("bad choice");
    assert_eq!(errs[0].code, codes::P058);
    assert!(format!("{:?}", errs[0].fixes).contains("effect"));
}

#[test]
fn unknown_target_fails_with_p059_and_suggests_closest() {
    let err = resolve_target(Some("gp"), None).expect_err("unknown target");
    assert_eq!(err.code, codes::P059);
    assert!(format!("{:?}", err.fixes).contains("--target go"));

    let project =
        project_from("schema-version = 1\n[project]\nkind = \"lib\"\n[build]\ntarget = \"go\"\n");
    let (choice, overridden) = resolve_target(None, Some(&project)).expect("go from config");
    assert_eq!(choice.short(), "go");
    assert!(!overridden);

    let (choice, overridden) =
        resolve_target(Some("js"), Some(&project)).expect("cli overrides config");
    assert!(choice.is_official_js());
    assert!(overridden);

    let bad_env = project_from(
        "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"ruby/mri\"\n",
    );
    let err = resolve_target(None, Some(&bad_env)).expect_err("unknown env backend");
    assert_eq!(err.code, codes::P059);
}

/// External backends resolve via `[build.backend]` or `FLICK_BACKENDS_PATH`
/// and fail with `P059` when unpinned in a default checkout.
#[cfg(feature = "wasm-backends")]
#[test]
fn external_backend_resolves_via_pinned_build_backend_or_explicit_backends_path() {
    use crate::backends::official::checkout_root_in;
    use std::path::Path;

    let unpinned = project_from("schema-version = 1\n[project]\nkind = \"lib\"\n");
    let err = resolve_target(Some("ext"), Some(&unpinned)).expect_err("unpinned external");
    assert_eq!(err.code, codes::P059);

    let pinned = project_from(&format!(
        "schema-version = 1\n[project]\nkind = \"lib\"\n\
         [build.backend]\nid = \"flick/ext\"\nversion = \"0.1.0\"\n\
         sha256 = \"{}\"\ncomponent = \"backends/ext.wasm\"\n",
        "a".repeat(64)
    ));
    for name in ["ext", "flick/ext"] {
        let (choice, overridden) =
            resolve_target(Some(name), Some(&pinned)).expect("pinned external");
        let TargetChoice::Pinned { package, short } = &choice else {
            panic!("{name}: {choice:?}");
        };
        assert_eq!((package.id.as_str(), short.as_str()), ("flick/ext", "ext"));
        assert!(!overridden);
    }

    let resolved_dir = checkout_root_in(
        "flick/ext",
        Some(Path::new("/opt/flick-ext/backends")),
        None,
        None,
    )
    .expect("explicit FLICK_BACKENDS_PATH");
    assert_eq!(
        resolved_dir,
        Path::new("/opt/flick-ext/backends/ext/package")
    );
}

#[test]
fn official_js_backend_descriptor_matches_core_official_backends() {
    use flick_backend::Backend as _;
    let desc = flick_backend_js::Javascript.describe();
    assert!(flick_backend::validate_tags(&desc).is_ok());
    assert!(flick_backend::validate_foreign_metadata(&desc).is_ok());
    let from_component = super::descriptor_tags(&desc);
    let from_core = official_backends()
        .into_iter()
        .find(|b| b.id == "flick/js")
        .expect("official js backend");
    assert_eq!(from_component, from_core);
}

#[test]
fn target_override_preserves_non_rt_stage_mode_for_go() {
    use flick_core::project::stages_by_class;

    use super::{OFFICIAL_GO, ResolvedOptions, TargetChoice};
    use crate::backends::Selected;
    use crate::commands::build::target_override;
    use crate::sources::FsHost;

    let default_js_project =
        project_from("schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App\"\n");
    let choice = TargetChoice::Official {
        id: OFFICIAL_GO,
        short: "go",
    };
    let ov = target_override(
        &Selected::Native,
        &choice,
        true,
        &ResolvedOptions::default(),
        false,
        false,
        Vec::new(),
    );
    assert_eq!(ov.rt, Some(false));
    assert!(
        !ov.skip_backend_check_target,
        "target_override must not skip backend check-target by default (pack/doc rely on it)"
    );
    assert!(!stages_by_class(
        &FsHost::without_backends(),
        Some(&default_js_project),
        ov.rt
    ));
}
