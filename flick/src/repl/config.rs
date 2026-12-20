//! Persistent REPL editor configuration (`editmode = emacs | vi`).

use std::fmt;
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::time::Duration;
use std::{env, fs, io};

use flick_core::project::normalize;
use flick_core::repl::{PrintLimits, PrintOptions};
#[cfg(feature = "vm")]
use flick_vm::runtime::Runtime;
use serde::{Deserialize, Serialize};

use super::output::{DEFAULT_MAX_VALUE_BYTES, current_terminal_width};
#[cfg(feature = "vm")]
pub use super::vm_pinned::Pinning;
use crate::saved;

/// Project discovery parameters captured when launching a REPL session.
#[derive(Debug, Clone)]
pub struct ProjectContext {
    /// Working directory for discovering `flick.toml` and resolving relative `:load` paths.
    pub start_dir: PathBuf,
    /// Optional explicit `--project <path>` override.
    pub explicit_project: Option<PathBuf>,
    /// Fixed at launch so restart, replay and full reload keep the same services.
    #[cfg(feature = "vm")]
    pub runtime: Runtime,
    /// The store, pinned code and sandbox preset of the VM session (`#1538`).
    #[cfg(feature = "vm")]
    pub pinning: Pinning,
}

impl ProjectContext {
    /// Creates a launch context with the default VM runtime (when VM support is enabled).
    #[must_use]
    pub fn new(start_dir: PathBuf, explicit_project: Option<PathBuf>) -> Self {
        Self {
            start_dir,
            explicit_project,
            #[cfg(feature = "vm")]
            runtime: Runtime::compiled(),
            #[cfg(feature = "vm")]
            pinning: Pinning::default(),
        }
    }

    /// Resolves a relative `:load` path against this launch context and an
    /// optional discovered project root.
    ///
    /// When `--project <path>` is explicitly set, checks the project root
    /// before `start_dir`; otherwise checks `start_dir` before the discovered
    /// project root.
    #[must_use]
    pub fn resolve_relative_path(&self, path: &Path, discovered_root: Option<&Path>) -> PathBuf {
        if path.is_absolute() {
            return normalize(path);
        }
        let explicit_dir = self.explicit_project.as_deref().map(|raw| {
            let full = if raw.is_absolute() {
                raw.to_path_buf()
            } else {
                self.start_dir.join(raw)
            };
            if full.is_file() {
                full.parent()
                    .map_or_else(|| full.clone(), Path::to_path_buf)
            } else {
                full
            }
        });
        let project_root = discovered_root.map(Path::to_path_buf).or(explicit_dir);
        let candidates: [Option<&Path>; 2] = if self.explicit_project.is_some() {
            [project_root.as_deref(), Some(self.start_dir.as_path())]
        } else {
            [Some(self.start_dir.as_path()), project_root.as_deref()]
        };
        for base in candidates.into_iter().flatten() {
            let candidate = normalize(&base.join(path));
            if candidate.exists() {
                return candidate;
            }
        }
        let fallback = candidates
            .into_iter()
            .flatten()
            .next()
            .unwrap_or(self.start_dir.as_path());
        normalize(&fallback.join(path))
    }
}

impl Default for ProjectContext {
    fn default() -> Self {
        Self {
            start_dir: env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
            explicit_project: None,
            #[cfg(feature = "vm")]
            runtime: Runtime::compiled(),
            #[cfg(feature = "vm")]
            pinning: Pinning::default(),
        }
    }
}

/// Active line-editing keymap mode.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum EditModeKind {
    #[default]
    Emacs,
    Vi,
}

impl fmt::Display for EditModeKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Emacs => f.write_str("emacs"),
            Self::Vi => f.write_str("vi"),
        }
    }
}

impl FromStr for EditModeKind {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "emacs" => Ok(Self::Emacs),
            "vi" => Ok(Self::Vi),
            other => Err(format!(
                "invalid editmode `{other}`: expected `emacs` or `vi`"
            )),
        }
    }
}

/// Policy when a `replay`-mode backend must re-execute a prior non-serializable `let!`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ReplayEffectsPolicy {
    #[default]
    Warn,
    Refuse,
}

impl fmt::Display for ReplayEffectsPolicy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Warn => f.write_str("warn"),
            Self::Refuse => f.write_str("refuse"),
        }
    }
}

impl FromStr for ReplayEffectsPolicy {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "warn" => Ok(Self::Warn),
            "refuse" => Ok(Self::Refuse),
            other => Err(format!(
                "invalid replay-effects `{other}`: expected `warn` or `refuse`"
            )),
        }
    }
}

/// Policy for plain redefinitions of existing names in the REPL.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum RedefMode {
    /// Default: plain `let` shadows the name; existing closures and `:bg` tasks keep the old definition.
    #[default]
    Shadow,
    /// Plain `let` on an existing name hot-swaps it in place (like `:redef`).
    Hotswap,
}

impl fmt::Display for RedefMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Shadow => f.write_str("shadow"),
            Self::Hotswap => f.write_str("hotswap"),
        }
    }
}

impl FromStr for RedefMode {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "shadow" | "off" => Ok(Self::Shadow),
            "hotswap" | "on" => Ok(Self::Hotswap),
            other => Err(format!(
                "invalid redef-mode `{other}`: expected `shadow`/`off` or `hotswap`/`on`"
            )),
        }
    }
}

/// Persistent user preferences for `flick repl`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct ReplConfig {
    pub edit_mode: EditModeKind,
}

/// Outcome of handling a `:set` command.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SetOutcome {
    /// Informational message to print on stdout; `changed_mode` signals a live switch.
    Ok {
        message: String,
        changed_mode: Option<EditModeKind>,
    },
    /// Usage or persistence error to report on stderr.
    Error(String),
}

/// Resolves the user config directory for Flick (`FLICK_CONFIG_DIR`, `XDG_CONFIG_HOME/flick`,
/// `APPDATA/flick`, or `$HOME/.config/flick`).
pub fn config_dir() -> Option<PathBuf> {
    if let Some(dir) = env::var_os("FLICK_CONFIG_DIR").filter(|d| !d.is_empty()) {
        return Some(PathBuf::from(dir));
    }
    if let Some(dir) = env::var_os("XDG_CONFIG_HOME").filter(|d| !d.is_empty()) {
        return Some(PathBuf::from(dir).join("flick"));
    }
    if cfg!(windows)
        && let Some(dir) = env::var_os("APPDATA").filter(|d| !d.is_empty())
    {
        return Some(PathBuf::from(dir).join("flick"));
    }
    env::var_os("HOME")
        .filter(|h| !h.is_empty())
        .map(|home| PathBuf::from(home).join(".config").join("flick"))
}

/// Default path to the persisted REPL config file.
pub fn config_path() -> Option<PathBuf> {
    config_dir().map(|dir| dir.join("repl.json"))
}

/// Loads [`ReplConfig`] from `path`, falling back to defaults with a warning on corruption.
pub fn load(path: &Path) -> (ReplConfig, Option<String>) {
    let text = match fs::read_to_string(path) {
        Ok(text) => text,
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            return (ReplConfig::default(), None);
        }
        Err(err) => {
            return (
                ReplConfig::default(),
                Some(format!(
                    "warning: could not read REPL config `{}`: {err}",
                    path.display()
                )),
            );
        }
    };
    match serde_json::from_str::<ReplConfig>(&text) {
        Ok(config) => (config, None),
        Err(err) => (
            ReplConfig::default(),
            Some(format!(
                "warning: ignoring invalid REPL config `{}`: {err}",
                path.display()
            )),
        ),
    }
}

/// Saves `config` atomically to `path`.
pub fn save(path: &Path, config: &ReplConfig) -> io::Result<()> {
    let mut bytes = serde_json::to_vec_pretty(config).map_err(io::Error::other)?;
    bytes.push(b'\n');
    saved::write(path, &bytes)
}

/// Active REPL session preferences combining persisted config with per-session
/// print limits and phrase timeout.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SessionSettings {
    pub config: ReplConfig,
    pub print_depth: usize,
    /// Explicit column override (`None` queries live terminal width / `$COLUMNS`).
    pub print_width: Option<usize>,
    pub max_value_bytes: usize,
    pub timeout: Option<Duration>,
    pub replay_effects: ReplayEffectsPolicy,
    pub redef_mode: RedefMode,
}

impl SessionSettings {
    /// Creates session settings from persisted `config` and an initial `timeout`.
    pub fn new(config: ReplConfig, timeout: Option<Duration>) -> Self {
        Self {
            config,
            print_depth: PrintLimits::default().max_depth,
            print_width: None,
            max_value_bytes: DEFAULT_MAX_VALUE_BYTES,
            timeout,
            replay_effects: ReplayEffectsPolicy::Warn,
            redef_mode: RedefMode::Shadow,
        }
    }

    /// Computes live [`PrintOptions`], querying the current terminal width when
    /// `print_width` is not pinned.
    pub fn print_options(&self, color: bool) -> PrintOptions {
        let width = self.print_width.unwrap_or_else(current_terminal_width);
        let limits = PrintLimits {
            max_depth: self.print_depth,
            ..PrintLimits::default()
        };
        PrintOptions::plain()
            .with_width(width)
            .with_color(color)
            .with_limits(limits)
    }

    fn summary(&self) -> String {
        let width = match self.print_width {
            Some(w) => w.to_string(),
            None => format!("auto ({})", current_terminal_width()),
        };
        let timeout = match self.timeout {
            Some(dur) => format_duration(dur),
            None => "off".to_owned(),
        };
        format!(
            "editmode = {}\nprint-depth = {}\nprint-width = {width}\ntimeout = {timeout}\nreplay-effects = {}\nredef-mode = {}",
            self.config.edit_mode, self.print_depth, self.replay_effects, self.redef_mode
        )
    }
}

/// Parses a timeout duration such as `500ms`, `10s`, `2m`, or `off`/`0`.
pub fn parse_timeout(raw: &str) -> Result<Option<Duration>, String> {
    let text = raw.trim();
    if matches!(
        text.to_ascii_lowercase().as_str(),
        "off" | "none" | "0" | "0ms" | "0s" | "0m"
    ) {
        return Ok(None);
    }
    let (num_str, multiplier_ms) = if let Some(s) = text.strip_suffix("ms") {
        (s, 1.0)
    } else if let Some(s) = text.strip_suffix('s') {
        (s, 1_000.0)
    } else if let Some(s) = text.strip_suffix('m') {
        (s, 60_000.0)
    } else {
        (text, 1_000.0)
    };
    let parsed = num_str
        .parse::<f64>()
        .ok()
        .filter(|n| n.is_finite() && *n > 0.0);
    let Some(value) = parsed else {
        return Err(format!(
            "invalid timeout `{text}`: expected e.g. `500ms`, `10s`, `2m`, or `off`"
        ));
    };
    let ms = (value * multiplier_ms).round();
    if !ms.is_finite() || ms < 1.0 || ms > 86_400_000.0 {
        return Err(format!("timeout `{text}` is out of supported range"));
    }
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "bounded finite positive milliseconds in 1..=86_400_000"
    )]
    Ok(Some(Duration::from_millis(ms as u64)))
}

/// Formats `duration` concisely as `<n>ms`, `<n>s`, or `<n>m`.
pub fn format_duration(duration: Duration) -> String {
    let ms = duration.as_millis();
    if ms.is_multiple_of(60_000) && ms >= 60_000 {
        format!("{}m", ms / 60_000)
    } else if ms.is_multiple_of(1_000) && ms >= 1_000 {
        format!("{}s", ms / 1_000)
    } else {
        format!("{ms}ms")
    }
}

/// Applies `:set [option [value]]` to `settings`, persisting `editmode` to `path`.
#[allow(clippy::too_many_lines)]
pub fn apply_set_session(
    args: &str,
    settings: &mut SessionSettings,
    path: Option<&Path>,
) -> SetOutcome {
    let parts: Vec<&str> = args.split_whitespace().collect();
    match parts.as_slice() {
        [] => SetOutcome::Ok {
            message: settings.summary(),
            changed_mode: None,
        },
        ["editmode", ..] => apply_set(args, &mut settings.config, path),
        ["print-depth"] => SetOutcome::Ok {
            message: format!("print-depth = {}", settings.print_depth),
            changed_mode: None,
        },
        ["print-depth", value] => match value.parse::<usize>() {
            Ok(n) if n >= 1 => {
                settings.print_depth = n;
                SetOutcome::Ok {
                    message: format!("print-depth = {n}"),
                    changed_mode: None,
                }
            }
            _ => SetOutcome::Error(format!(
                "invalid print-depth `{value}`: expected an integer >= 1"
            )),
        },
        ["print-depth", ..] => SetOutcome::Error("usage: :set print-depth <N>".to_owned()),
        ["print-width"] => {
            let shown = match settings.print_width {
                Some(w) => w.to_string(),
                None => format!("auto ({})", current_terminal_width()),
            };
            SetOutcome::Ok {
                message: format!("print-width = {shown}"),
                changed_mode: None,
            }
        }
        ["print-width", value] if value.eq_ignore_ascii_case("auto") => {
            settings.print_width = None;
            SetOutcome::Ok {
                message: format!("print-width = auto ({})", current_terminal_width()),
                changed_mode: None,
            }
        }
        ["print-width", value] => match value.parse::<usize>() {
            Ok(n) if (20..=400).contains(&n) => {
                settings.print_width = Some(n);
                SetOutcome::Ok {
                    message: format!("print-width = {n}"),
                    changed_mode: None,
                }
            }
            _ => SetOutcome::Error(format!(
                "invalid print-width `{value}`: expected `auto` or an integer in 20..=400"
            )),
        },
        ["print-width", ..] => SetOutcome::Error("usage: :set print-width <N|auto>".to_owned()),
        ["timeout"] => {
            let shown = match settings.timeout {
                Some(dur) => format_duration(dur),
                None => "off".to_owned(),
            };
            SetOutcome::Ok {
                message: format!("timeout = {shown}"),
                changed_mode: None,
            }
        }
        ["timeout", value] => match parse_timeout(value) {
            Ok(dur) => {
                settings.timeout = dur;
                let shown = match dur {
                    Some(d) => format_duration(d),
                    None => "off".to_owned(),
                };
                SetOutcome::Ok {
                    message: format!("timeout = {shown}"),
                    changed_mode: None,
                }
            }
            Err(msg) => SetOutcome::Error(msg),
        },
        ["timeout", ..] => SetOutcome::Error("usage: :set timeout <duration|off>".to_owned()),
        ["replay-effects"] => SetOutcome::Ok {
            message: format!("replay-effects = {}", settings.replay_effects),
            changed_mode: None,
        },
        ["replay-effects", value] => match ReplayEffectsPolicy::from_str(value) {
            Ok(policy) => {
                settings.replay_effects = policy;
                SetOutcome::Ok {
                    message: format!("replay-effects = {policy}"),
                    changed_mode: None,
                }
            }
            Err(msg) => SetOutcome::Error(msg),
        },
        ["replay-effects", ..] => {
            SetOutcome::Error("usage: :set replay-effects <warn|refuse>".to_owned())
        }
        ["redef-mode" | "redef"] => SetOutcome::Ok {
            message: format!("redef-mode = {}", settings.redef_mode),
            changed_mode: None,
        },
        ["redef-mode" | "redef", value] => match RedefMode::from_str(value) {
            Ok(mode) => {
                settings.redef_mode = mode;
                SetOutcome::Ok {
                    message: format!("redef-mode = {mode}"),
                    changed_mode: None,
                }
            }
            Err(msg) => SetOutcome::Error(msg),
        },
        ["redef-mode" | "redef", ..] => {
            SetOutcome::Error("usage: :set redef-mode <shadow|hotswap>".to_owned())
        }
        [other, ..] => SetOutcome::Error(format!(
            "unknown option `{other}` (supported: `editmode`, `print-depth`, `print-width`, `timeout`, `replay-effects`, `redef-mode`)"
        )),
    }
}

/// Applies `:set [option [value]]` to `config`, persisting to `path` when given.
pub fn apply_set(args: &str, config: &mut ReplConfig, path: Option<&Path>) -> SetOutcome {
    let parts: Vec<&str> = args.split_whitespace().collect();
    match parts.as_slice() {
        [] | ["editmode"] => SetOutcome::Ok {
            message: format!("editmode = {}", config.edit_mode),
            changed_mode: None,
        },
        ["editmode", value] => match EditModeKind::from_str(value) {
            Ok(mode) => {
                config.edit_mode = mode;
                if let Some(file) = path
                    && let Err(err) = save(file, config)
                {
                    return SetOutcome::Error(format!(
                        "editmode switched to `{mode}`, but saving `{}` failed: {err}",
                        file.display()
                    ));
                }
                SetOutcome::Ok {
                    message: format!("editmode = {mode}"),
                    changed_mode: Some(mode),
                }
            }
            Err(msg) => SetOutcome::Error(msg),
        },
        ["editmode", ..] => SetOutcome::Error("usage: :set editmode <emacs|vi>".to_owned()),
        [other, ..] => SetOutcome::Error(format!(
            "unknown option `{other}` (supported: `editmode <emacs|vi>`)"
        )),
    }
}

#[cfg(test)]
#[path = "config_tests.rs"]
mod tests;
