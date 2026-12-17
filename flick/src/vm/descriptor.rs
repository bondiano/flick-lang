//! Backend option descriptor, sandbox policy parsing, and prebuilt runtime
//! binary resolution for the built-in `flick/vm` target (`--target vm`).

use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

use flick_backend::command::{Parameter, ValueKind};
use flick_backend::{
    Abi as WireAbi, AbiConversion as WireConversion, AbiDirection as WireDirection, AdapterArg,
    AdapterArgKind as WireArgKind, AdapterWord, BackendId, Capability as BackendCapability,
    Descriptor, Environment, Mode, OptionDescriptor, Profile, TypeFormAttribute,
    ValueAbi as WireValueAbi, ValueAbiEntry as WireValueAbiEntry,
    ValueAbiRefusal as WireValueAbiRefusal, Verb, VersionRange,
};
#[cfg(feature = "vm")]
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::types::{AbiConversion, AbiDirection, AdapterArgKind, ForeignBackendSpec};
#[cfg(feature = "vm")]
use flick_vm::quickbin::VmExecTier;
#[cfg(feature = "vm")]
use flick_vm::sandbox::{Capability, CapabilitySet, SandboxConfig};
use sha2::{Digest as _, Sha256};

#[cfg(feature = "vm")]
use super::VmTier;
#[cfg(feature = "vm")]
use crate::backends::options::ResolvedOptions;

const CAPABILITY_CHOICES: &[&str] = &[
    "fs", "net", "process", "env", "clock", "random", "ffi", "plugins",
];

fn opt(
    name: &str,
    kind: ValueKind,
    multiple: bool,
    default: Option<&str>,
    choices: &[&str],
    verbs: &[Verb],
    help: &str,
) -> OptionDescriptor {
    OptionDescriptor {
        parameter: Parameter {
            name: name.to_owned(),
            kind,
            multiple,
            required: false,
            help: help.to_owned(),
        },
        default: default.map(str::to_owned),
        implicit_value: None,
        choices: choices.iter().map(|s| (*s).to_owned()).collect(),
        verbs: verbs.to_vec(),
    }
}

fn vm_options() -> Vec<OptionDescriptor> {
    let mut opts = vec![
        opt(
            "exe",
            ValueKind::Flag,
            false,
            Some("false"),
            &[],
            &[Verb::Build],
            "Pack the VM image onto the prebuilt `flick-vm` runtime as a standalone executable.",
        ),
        // No fixed choices: a tier name from before the rename gets an error
        // that names its replacement, not a list of choices.
        opt(
            "tier",
            ValueKind::Text,
            false,
            None,
            &[],
            &[Verb::Build, Verb::Run, Verb::Test],
            "VM execution tier: `reference` or `engine` (the default).",
        ),
        opt(
            "native",
            ValueKind::Text,
            false,
            None,
            &["on", "off"],
            &[Verb::Build, Verb::Run, Verb::Test],
            "Whether the Engine runs native code (`on` or `off`; `native = true` or `false` in `[target.vm]`); on by default where `native-regions` is built.",
        ),
        opt(
            "capabilities",
            ValueKind::Text,
            false,
            Some("all"),
            &["all", "pure", "untrusted"],
            &[Verb::Build, Verb::Run],
            "Base host capability preset of `run` and of `--exe` (`all`, `pure`, or `untrusted`).",
        ),
        opt(
            "allow-capability",
            ValueKind::Text,
            true,
            None,
            CAPABILITY_CHOICES,
            &[Verb::Build, Verb::Run],
            "Grant an additional host capability in `run` and `--exe` (`fs`, `net`, `process`, `env`, `clock`, `random`, `ffi`, `plugins`).",
        ),
        opt(
            "deny-capability",
            ValueKind::Text,
            true,
            None,
            CAPABILITY_CHOICES,
            &[Verb::Build, Verb::Run],
            "Revoke a host capability in `run` and `--exe` (`fs`, `net`, `process`, `env`, `clock`, `random`, `ffi`, `plugins`).",
        ),
    ];
    opts.extend(vm_limit_options());
    opts
}

fn vm_limit_options() -> [OptionDescriptor; 4] {
    [
        opt(
            "fuel",
            ValueKind::Text,
            false,
            None,
            &[],
            &[Verb::Build],
            "Maximum VM instruction/step fuel embedded into `--exe` (positive integer).",
        ),
        opt(
            "heap-bytes",
            ValueKind::Text,
            false,
            None,
            &[],
            &[Verb::Build],
            "Maximum live VM heap payload budget in bytes embedded into `--exe` (positive integer).",
        ),
        opt(
            "wall-time",
            ValueKind::Text,
            false,
            None,
            &[],
            &[Verb::Build],
            "Maximum wall-clock run duration embedded into `--exe` (`500ms`, `5s`, `2m`, or milliseconds).",
        ),
        opt(
            "max-stack-depth",
            ValueKind::Text,
            false,
            None,
            &[],
            &[Verb::Build],
            "Maximum VM call-frame depth embedded into `--exe` (positive integer).",
        ),
    ]
}

/// Option and environment descriptor for the built-in `flick/vm` target.
pub(crate) fn descriptor() -> Descriptor {
    let vm_foreign = ForeignBackendSpec::vm();
    let range = |minimum: &str, maximum: &str| VersionRange {
        minimum: minimum.to_owned(),
        maximum_exclusive: maximum.to_owned(),
    };
    Descriptor {
        identity: BackendId {
            id: "flick/vm".into(),
            version: env!("CARGO_PKG_VERSION").into(),
        },
        backend_api: range("0.1.0", "0.2.0"),
        ir: range("0.26.0", "0.27.0"),
        language: range("0.3.0", "0.4.0"),
        runtime_abis: Vec::new(),
        environments: vec![Environment {
            backend: "vm".into(),
            platform: "native".into(),
        }],
        tags: vec!["vm".into()],
        axes: Vec::new(),
        profiles: vec![Profile::Debug, Profile::Release],
        modes: vec![Mode::WholeProgram],
        capabilities: flick_ir::PRIVATE_STORAGE_CAPABILITIES
            .into_iter()
            .map(|name| BackendCapability {
                name: name.into(),
                version: flick_ir::STORAGE_CAPABILITY_VERSION.into(),
            })
            .collect(),
        options: vm_options(),
        launch_runtimes: Vec::new(),
        host_tools: Vec::new(),
        projections: Vec::new(),
        stages_by_class_option: None,
        foreign_extension: None,
        foreign_suffixes: Vec::new(),
        handled_services: Vec::new(),
        foreign_adapters: vm_foreign
            .adapters
            .into_iter()
            .map(|word| AdapterWord {
                name: word.name,
                args: word
                    .args
                    .into_iter()
                    .map(|arg| AdapterArg {
                        name: arg.name,
                        kind: match arg.kind {
                            AdapterArgKind::Keyword(choices) => WireArgKind::Keyword(choices),
                            AdapterArgKind::ParamIndex => WireArgKind::ParamIndex,
                            AdapterArgKind::Uint => WireArgKind::Uint,
                            AdapterArgKind::Text => WireArgKind::Text,
                            AdapterArgKind::Word => WireArgKind::Word,
                        },
                    })
                    .collect(),
                repeatable: word.repeatable,
                doc: word.doc,
            })
            .collect(),
        type_form_attributes: vm_foreign
            .type_form_attributes
            .into_iter()
            .map(|attr| TypeFormAttribute {
                name: attr.name,
                doc: attr.doc,
            })
            .collect(),
        value_abi: vm_foreign.value_abi.map(|table| WireValueAbi {
            abi: WireAbi {
                name: table.abi.name,
                version: table.abi.version,
            },
            opaque_type: table.opaque_type,
            catch_error_type: table.catch_error_type,
            catch_lang_item: table.catch_lang_item,
            entries: table
                .entries
                .into_iter()
                .map(|e| WireValueAbiEntry {
                    key: e.key,
                    flick_type: e.flick_type,
                    host_type: e.host_type,
                    conversion: match e.conversion {
                        AbiConversion::None => WireConversion::None,
                        AbiConversion::Copy => WireConversion::Copy,
                        AbiConversion::View => WireConversion::View,
                    },
                    direction: match e.direction {
                        AbiDirection::In => WireDirection::In,
                        AbiDirection::Out => WireDirection::Out,
                        AbiDirection::Both => WireDirection::Both,
                    },
                    notes: e.notes,
                })
                .collect(),
            unsupported: table
                .unsupported
                .into_iter()
                .map(|u| WireValueAbiRefusal {
                    key: u.key,
                    reason: u.reason,
                })
                .collect(),
            fallback_reason: table.fallback_reason,
            admits_copied_data: table.admits_copied_data,
        }),
    }
}

/// Resolves the path to the prebuilt `flick-vm` runtime binary.
///
/// Honors `FLICK_VM_BIN` when explicitly set to a non-empty path; otherwise
/// inspects the directory containing the running `flick` executable. Never
/// searches `PATH` or downloads from the network.
pub(crate) fn locate_runtime_binary_path() -> (PathBuf, bool) {
    if let Some(explicit) = env::var_os("FLICK_VM_BIN")
        && !explicit.is_empty()
    {
        return (PathBuf::from(explicit), true);
    }
    let bin_name = format!("flick-vm{}", env::consts::EXE_SUFFIX);
    let sibling = env::current_exe()
        .ok()
        .and_then(|exe| exe.parent().map(|dir| dir.join(&bin_name)))
        .unwrap_or_else(|| PathBuf::from(bin_name));
    (sibling, false)
}

/// Fingerprint of the prebuilt `flick-vm` runtime binary for `.flick/cache` keys.
pub(crate) fn runtime_cache_fingerprint() -> String {
    let (path, _) = locate_runtime_binary_path();
    let Ok(bytes) = fs::read(&path) else {
        return format!("missing:{}", path.display());
    };
    let digest = Sha256::digest(&bytes);
    let mut hex = String::with_capacity(64);
    for byte in digest {
        let _ = write!(hex, "{byte:02x}");
    }
    hex
}

#[cfg(feature = "vm")]
pub(super) fn read_runtime_binary() -> Result<(PathBuf, Vec<u8>), Diagnostic> {
    let (path, from_env) = locate_runtime_binary_path();
    fs::read(&path).map(|bytes| (path.clone(), bytes)).map_err(|err| {
        let detail = if from_env {
            format!(
                "cannot read `flick-vm` runtime binary at `{}` (from `FLICK_VM_BIN`): {err}",
                path.display()
            )
        } else {
            format!(
                "cannot read prebuilt `flick-vm` runtime binary beside `flick` at `{}` ({err}); \
                 install `flick-vm` from the matching release beside `flick` or set `FLICK_VM_BIN`",
                path.display()
            )
        };
        Diagnostic::new(codes::P013, Severity::Error, detail)
    })
}

#[cfg(feature = "vm")]
pub(super) fn parse_exec_tier(options: &ResolvedOptions) -> Result<VmExecTier, Diagnostic> {
    Ok(
        match super::tier_from_options(options.get("tier"), options.get("native"), None)? {
            VmTier::Reference => VmExecTier::Reference,
            VmTier::Engine => VmExecTier::Engine,
            VmTier::EngineNative => VmExecTier::EngineNative,
        },
    )
}

#[cfg(feature = "vm")]
fn parse_capability(name: &str, opt_name: &str) -> Result<Capability, Diagnostic> {
    match name {
        "fs" => Ok(Capability::Fs),
        "net" => Ok(Capability::Net),
        "process" => Ok(Capability::Process),
        "env" => Ok(Capability::Env),
        "clock" => Ok(Capability::Clock),
        "random" => Ok(Capability::Random),
        "ffi" => Ok(Capability::Ffi),
        "plugins" => Ok(Capability::Plugins),
        other => Err(Diagnostic::new(
            codes::P058,
            Severity::Error,
            format!(
                "invalid capability `{other}` for `--{opt_name}` of `flick/vm`; \
                 expected one of: `fs`, `net`, `process`, `env`, `clock`, `random`, `ffi`, `plugins`"
            ),
        )),
    }
}

#[cfg(feature = "vm")]
fn parse_positive_u64(raw: &str, opt_name: &str) -> Result<u64, Diagnostic> {
    let cleaned = raw.trim().replace('_', "");
    match cleaned.parse::<u64>() {
        Ok(n) if n > 0 => Ok(n),
        _ => Err(Diagnostic::new(
            codes::P058,
            Severity::Error,
            format!(
                "invalid value `{raw}` for `--{opt_name}` of `flick/vm`: expected a positive integer"
            ),
        )),
    }
}

#[cfg(feature = "vm")]
fn parse_positive_usize(raw: &str, opt_name: &str) -> Result<usize, Diagnostic> {
    let cleaned = raw.trim().replace('_', "");
    match cleaned.parse::<usize>() {
        Ok(n) if n > 0 => Ok(n),
        _ => Err(Diagnostic::new(
            codes::P058,
            Severity::Error,
            format!(
                "invalid value `{raw}` for `--{opt_name}` of `flick/vm`: expected a positive integer"
            ),
        )),
    }
}

#[cfg(feature = "vm")]
fn parse_duration_ms(raw: &str, opt_name: &str) -> Result<u64, Diagnostic> {
    let trimmed = raw.trim();
    let (num_str, mul) = if let Some(s) = trimmed.strip_suffix("ms") {
        (s, 1u64)
    } else if let Some(s) = trimmed.strip_suffix('s') {
        (s, 1_000u64)
    } else if let Some(s) = trimmed.strip_suffix('m') {
        (s, 60_000u64)
    } else {
        (trimmed, 1u64)
    };
    let cleaned = num_str.trim().replace('_', "");
    match cleaned.parse::<u64>().ok().and_then(|n| n.checked_mul(mul)) {
        Some(ms) if ms > 0 => Ok(ms),
        _ => Err(Diagnostic::new(
            codes::P058,
            Severity::Error,
            format!(
                "invalid duration `{raw}` for `--{opt_name}` of `flick/vm`: \
                 write a positive duration such as `500ms`, `5s`, `2m`, or milliseconds"
            ),
        )),
    }
}

#[cfg(feature = "vm")]
pub(super) fn parse_sandbox_config(
    options: &ResolvedOptions,
) -> Result<SandboxConfig, Vec<Diagnostic>> {
    let mut diagnostics = Vec::new();
    let base_caps = match options.get("capabilities").unwrap_or("all") {
        "all" => CapabilitySet::all(),
        "pure" => CapabilitySet::pure(),
        "untrusted" => CapabilitySet::default_untrusted(),
        other => {
            diagnostics.push(Diagnostic::new(
                codes::P058,
                Severity::Error,
                format!(
                    "invalid value `{other}` for `--capabilities` of `flick/vm`; \
                     expected `all`, `pure`, or `untrusted`"
                ),
            ));
            CapabilitySet::all()
        }
    };

    let mut caps = base_caps;
    for item in options
        .values
        .get("allow-capability")
        .map_or(&[][..], Vec::as_slice)
    {
        match parse_capability(item, "allow-capability") {
            Ok(cap) => caps.grant(cap),
            Err(diag) => diagnostics.push(diag),
        }
    }
    for item in options
        .values
        .get("deny-capability")
        .map_or(&[][..], Vec::as_slice)
    {
        match parse_capability(item, "deny-capability") {
            Ok(cap) => caps.revoke(cap),
            Err(diag) => diagnostics.push(diag),
        }
    }

    let mut config = SandboxConfig {
        capabilities: caps,
        ..SandboxConfig::unrestricted()
    };

    if let Some(raw) = options.get("fuel") {
        match parse_positive_u64(raw, "fuel") {
            Ok(fuel) => config = config.with_fuel(fuel),
            Err(diag) => diagnostics.push(diag),
        }
    }
    if let Some(raw) = options.get("heap-bytes") {
        match parse_positive_usize(raw, "heap-bytes") {
            Ok(bytes) => config = config.with_heap_bytes(bytes),
            Err(diag) => diagnostics.push(diag),
        }
    }
    if let Some(raw) = options.get("wall-time") {
        match parse_duration_ms(raw, "wall-time") {
            Ok(ms) => config = config.with_wall_time_ms(ms),
            Err(diag) => diagnostics.push(diag),
        }
    }
    if let Some(raw) = options.get("max-stack-depth") {
        match parse_positive_usize(raw, "max-stack-depth") {
            Ok(depth) => config = config.with_max_stack_depth(depth),
            Err(diag) => diagnostics.push(diag),
        }
    }

    if diagnostics.is_empty() {
        Ok(config)
    } else {
        Err(diagnostics)
    }
}

#[test]
fn the_vm_declares_only_the_storage_guarantees_checked_by_lowering() {
    use flick_ir::{
        MemoryPlace, MemoryProperty, PRIVATE_STORAGE_CAPABILITIES, STORAGE_CAPABILITY_VERSION,
        VERSION,
    };
    let d = descriptor();
    assert_eq!(d.ir.minimum, VERSION);
    for name in PRIVATE_STORAGE_CAPABILITIES {
        assert!(
            d.capabilities
                .iter()
                .any(|c| c.name == name && c.version == STORAGE_CAPABILITY_VERSION)
        );
    }
    for property in [
        MemoryProperty::Location(MemoryPlace::ExternalRam),
        MemoryProperty::Alignment(32),
        MemoryProperty::NoAlloc,
    ] {
        let name = property
            .capability()
            .expect("requires its own backend contract");
        assert!(!d.capabilities.iter().any(|c| c.name == name));
    }
}
