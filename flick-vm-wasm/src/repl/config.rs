//! Configuration parsing and JSON request/response helpers for [`super::ReplVmSession`].

use flick_core::ir::memory::Name;
use flick_vm::reference::HostMode;
use flick_vm::sandbox::{Capability, CapabilitySet, ResourceLimits, SandboxConfig};
use serde::Deserialize;
use serde_json::json;

use crate::host::platform_wall_clock;
use crate::wire::{NameJson, PrintLimitsJson, TypeDescriptorJson};

/// JSON configuration accepted by `ReplVmSession::new` and `ReplVmSession::set_config`.
#[derive(Debug, Default, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ReplVmConfigJson {
    /// Explicit capability allowlist. When omitted, defaults to browser REPL
    /// capabilities (`["clock", "random"]`, plus `"net"` if `fetchEnabled`).
    #[serde(default)]
    pub capabilities: Option<Vec<String>>,
    /// Explicit toggle for `Capability::Net` (`fetch`). Off by default.
    #[serde(default)]
    pub fetch_enabled: Option<bool>,
    /// Host service mode: `"live"` (default) or `"deterministic"`.
    #[serde(default)]
    pub host_mode: Option<String>,
    /// Per-phrase fuel budget (defaults to `ResourceLimits::sandbox_defaults()`).
    #[serde(default)]
    pub fuel: Option<u64>,
    /// Live heap byte cap (defaults to `ResourceLimits::sandbox_defaults()`).
    #[serde(default)]
    pub heap_bytes: Option<usize>,
    /// Per-phrase wall-clock deadline in milliseconds (defaults to `sandbox_defaults()`).
    #[serde(default)]
    pub wall_time_ms: Option<u64>,
    /// Maximum call-frame stack depth (defaults to `sandbox_defaults()`).
    #[serde(default)]
    pub max_stack_depth: Option<usize>,
    /// Optional CLI arguments exposed through `Host.Arguments.args`.
    #[serde(default)]
    pub program_args: Option<Vec<String>>,
    /// Runs the Engine with native code: browser WebAssembly regions (default: `true`).
    #[serde(default)]
    pub native: Option<bool>,
    /// Test hook: forces a Wasm guard bailout in native pure regions (default: `false`).
    #[serde(default)]
    pub force_region_guard_fail: Option<bool>,
}

pub(super) struct ResolvedReplConfig {
    pub(super) host_mode: HostMode,
    pub(super) sandbox: SandboxConfig,
    pub(super) program_args: Vec<String>,
    pub(super) native: bool,
    pub(super) force_region_guard_fail: bool,
}

const fn default_browser_capabilities() -> CapabilitySet {
    CapabilitySet::pure()
        .allow(Capability::Clock)
        .allow(Capability::Random)
}

pub(super) fn parse_repl_config(raw: Option<&str>) -> Result<ResolvedReplConfig, String> {
    let cfg: ReplVmConfigJson = match raw {
        Some(text) if !text.trim().is_empty() => serde_json::from_str(text)
            .map_err(|err| format!("invalid REPL VM config JSON: {err}"))?,
        _ => ReplVmConfigJson::default(),
    };

    let mut caps = if let Some(cap_names) = cfg.capabilities {
        let mut set = CapabilitySet::pure();
        for name in cap_names {
            let cap: Capability = name.parse().map_err(|err| format!("{err}"))?;
            set.grant(cap);
        }
        set
    } else {
        default_browser_capabilities()
    };

    if let Some(fetch_enabled) = cfg.fetch_enabled {
        if fetch_enabled {
            caps.grant(Capability::Net);
        } else {
            caps.revoke(Capability::Net);
        }
    }

    let mut limits = ResourceLimits::sandbox_defaults();
    if let Some(fuel) = cfg.fuel {
        limits.fuel = Some(fuel);
    }
    if let Some(heap_bytes) = cfg.heap_bytes {
        limits.heap_bytes = Some(heap_bytes);
    }
    if let Some(wall_time_ms) = cfg.wall_time_ms {
        limits.wall_time_ms = Some(wall_time_ms);
    }
    if let Some(max_stack_depth) = cfg.max_stack_depth {
        limits.max_stack_depth = Some(max_stack_depth);
    }
    limits = limits.with_clock(platform_wall_clock());

    let host_mode = match cfg.host_mode.as_deref() {
        None | Some("live") => HostMode::LiveOs,
        Some("deterministic") => HostMode::Deterministic,
        Some(other) => {
            return Err(format!(
                "unknown hostMode `{other}` (expected `live` or `deterministic`)"
            ));
        }
    };

    Ok(ResolvedReplConfig {
        host_mode,
        sandbox: SandboxConfig::untrusted()
            .with_capabilities(caps)
            .with_limits(limits),
        program_args: cfg.program_args.unwrap_or_default(),
        native: cfg.native.unwrap_or(true),
        force_region_guard_fail: cfg.force_region_guard_fail.unwrap_or(false),
    })
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) struct StartPhraseRequest {
    #[serde(default)]
    pub(super) kind: String,
    #[serde(default)]
    pub(super) module: String,
    #[serde(default)]
    pub(super) entry: Option<NameJson>,
    #[serde(default)]
    pub(super) show_entry: Option<NameJson>,
    #[serde(default)]
    pub(super) root: Option<NameJson>,
    #[serde(default)]
    pub(super) await_task: bool,
    #[serde(default)]
    pub(super) type_descriptor: Option<TypeDescriptorJson>,
    #[serde(default)]
    pub(super) limits: Option<PrintLimitsJson>,
    #[serde(default)]
    pub(super) let_bang: Option<LetBangStartJson>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) struct LetBangStartJson {
    pub(super) rhs_entry: NameJson,
    pub(super) val_entry: NameJson,
    #[serde(default)]
    pub(super) binder_entries: Vec<NameJson>,
    #[serde(default)]
    pub(super) binder_types: Vec<BinderTypeJson>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) struct BinderTypeJson {
    pub(super) name: String,
    pub(super) type_descriptor: TypeDescriptorJson,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) struct HandlerStyleJson {
    pub(super) kind: String,
    #[serde(default)]
    pub(super) returns_task: bool,
}

pub(super) fn parse_optional_name(raw: Option<&str>) -> Result<Option<Name>, String> {
    match raw {
        Some(text) if !text.trim().is_empty() && text.trim() != "null" => {
            let parsed: NameJson = serde_json::from_str(text)
                .map_err(|err| format!("invalid root name JSON: {err}"))?;
            Ok(Some(parsed.into_name()))
        }
        _ => Ok(None),
    }
}

pub(super) fn fault_json(message: &str) -> String {
    json!({
        "kind": "fault",
        "message": message,
        "stdout": "",
    })
    .to_string()
}

pub(super) fn start_fault_json(message: &str) -> String {
    json!({
        "ok": false,
        "outcome": {
            "kind": "fault",
            "message": message,
            "stdout": "",
        },
    })
    .to_string()
}

pub(super) fn fault_step_json(message: &str) -> String {
    json!({
        "status": "faulted",
        "message": message,
        "stdout": "",
    })
    .to_string()
}
