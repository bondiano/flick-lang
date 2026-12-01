//! REPL code-view commands (`:js`, `:go`, `:ir`, `:bc`), flag parsing,
//! and unified rendering pipeline (emit -> fold -> highlight).

use flick_core::repl::Session;

use super::engine::EngineResponse;
use super::{view_emit, view_fold, view_highlight};

/// Target representation rendered by a REPL code-view command.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CodeViewKind {
    /// Emitted JavaScript (`:js`).
    Js,
    /// Emitted Go (`:go`).
    Go,
    /// Portable IR (`:ir` / `:ir --opt`).
    Ir,
    /// Prepared tier-1 VM bytecode (`:bc`).
    Bytecode,
}

impl CodeViewKind {
    /// Returns the REPL command name for this view.
    #[must_use]
    pub const fn command(self) -> &'static str {
        match self {
            Self::Js => ":js",
            Self::Go => ":go",
            Self::Ir => ":ir",
            Self::Bytecode => ":bc",
        }
    }

    /// Parses a REPL command token into a [`CodeViewKind`].
    #[must_use]
    pub fn from_command(cmd: &str) -> Option<Self> {
        match cmd {
            ":js" => Some(Self::Js),
            ":go" => Some(Self::Go),
            ":ir" => Some(Self::Ir),
            ":bc" | ":bytecode" => Some(Self::Bytecode),
            _ => None,
        }
    }
}

/// Whether a code view folds session/runtime prelude code or shows the full output.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum ViewScope {
    /// Show only the phrase's generated code, folding prelude/session code.
    #[default]
    PhraseOnly,
    /// Show the complete emitted module or bytecode image (`--all`).
    All,
}

/// Compilation profile override for a code view.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum ViewProfile {
    /// Inherit the REPL session's active profile.
    #[default]
    Session,
    /// Force debug compilation (`--debug`).
    Debug,
    /// Force release compilation (`--release`).
    Release,
}

impl ViewProfile {
    pub(super) const fn resolve_release(self, default_release: bool) -> bool {
        match self {
            Self::Session => default_release,
            Self::Debug => false,
            Self::Release => true,
        }
    }
}

/// Pipeline stage for `:ir`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum IrStage {
    /// Portable IR right after lowering (default for `:ir`).
    #[default]
    Lowered,
    /// Optimized portable IR after the optimizer (`:ir --opt`).
    Optimized,
}

/// Parsed options for a single REPL code-view invocation.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CodeViewOptions {
    pub scope: ViewScope,
    pub profile: ViewProfile,
    pub ir_stage: IrStage,
}

/// Parses leading `--all`, `--release`, `--debug`, and `--opt` flags from `rest`,
/// returning `(phrase, options)`.
///
/// # Errors
/// Returns a user-facing usage or flag validation error string.
pub fn parse_view_args(kind: CodeViewKind, rest: &str) -> Result<(&str, CodeViewOptions), String> {
    let mut options = CodeViewOptions::default();
    let mut cursor = rest.trim_start();
    while let Some(after_dash) = cursor.strip_prefix("--") {
        let end = after_dash
            .find(char::is_whitespace)
            .unwrap_or(after_dash.len());
        let flag = &cursor[..2 + end];
        let next = after_dash[end..].trim_start();
        match flag {
            "--" => {
                cursor = next;
                break;
            }
            "--all" => options.scope = ViewScope::All,
            "--release" => {
                if options.profile == ViewProfile::Debug {
                    return Err("cannot combine `--debug` and `--release`".to_owned());
                }
                options.profile = ViewProfile::Release;
            }
            "--debug" => {
                if options.profile == ViewProfile::Release {
                    return Err("cannot combine `--debug` and `--release`".to_owned());
                }
                options.profile = ViewProfile::Debug;
            }
            "--opt" => {
                if kind != CodeViewKind::Ir {
                    return Err(format!(
                        "`--opt` is only supported for `:ir`, not `{}`",
                        kind.command()
                    ));
                }
                options.ir_stage = IrStage::Optimized;
            }
            other => {
                return Err(format!("unknown option `{other}` for `{}`", kind.command()));
            }
        }
        cursor = next;
    }

    let phrase = cursor.trim();
    if phrase.is_empty() {
        let usage = match kind {
            CodeViewKind::Ir => {
                "usage: :ir [--opt] [--all] [--debug|--release] <phrase>".to_owned()
            }
            _ => format!(
                "usage: {} [--all] [--debug|--release] <phrase>",
                kind.command()
            ),
        };
        return Err(usage);
    }
    Ok((phrase, options))
}

/// Compiles, folds, and optionally syntax-highlights `expr` for `kind`.
pub(crate) fn render_code_view(
    session: &mut Session,
    kind: CodeViewKind,
    expr: &str,
    options: CodeViewOptions,
    default_release: bool,
    color: bool,
) -> EngineResponse {
    let release = options.profile.resolve_release(default_release);
    match view_emit::emit(session, kind, expr, options, release, color) {
        Ok(raw) => {
            let folded = view_fold::fold(kind, &raw, options.scope);
            let rendered = view_highlight::highlight(kind, &folded, color);
            EngineResponse::Output {
                stdout: String::new(),
                result: Some(rendered),
            }
        }
        Err(message) => EngineResponse::Error {
            stdout: String::new(),
            message,
        },
    }
}
