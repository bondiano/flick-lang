//! Static catalogs and argument-table completions for REPL `:` commands
//! (`:set`, `:backend`, and command `--flags`).

use super::clamp_char_boundary;
use super::complete::{ReplCompletion, word_prefix};

/// Complete catalog of REPL `:` commands for completion.
const REPL_COMMANDS: &[(&str, &str)] = &[
    (
        ":t",
        "print the type of an expression without evaluating it",
    ),
    (
        ":type",
        "print the type of an expression without evaluating it",
    ),
    (":k", "print the kind of a type expression"),
    (":kind", "print the kind of a type expression"),
    (
        ":i",
        "inspect a name, its definition, and instances in scope",
    ),
    (
        ":info",
        "inspect a name, its definition, and instances in scope",
    ),
    (
        ":browse",
        "list exports of a module (or the current session)",
    ),
    (":b", "list exports of a module (or the current session)"),
    (
        ":ls",
        "list visible names or narrow by module or name prefix",
    ),
    (":doc", "render documentation for a name or module"),
    (":search", "search functions by type signature or name"),
    #[cfg(not(target_arch = "wasm32"))]
    (":deps", "list the definitions a value uses directly"),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":dependents",
        "list the definitions and phrases that use a value directly",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":impact",
        "trace an edit of a value to every definition and phrase it reaches",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":load",
        "load a `.fl` module or replay a stashed transcript into the current session",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":save",
        "save the session as a checked `.fl` module with latest declarations and `session`",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":promote",
        "preview moving a session definition into a project module; `:promote apply` writes it",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":stash",
        "write every phrase and command verbatim (including failed ones) to a transcript file",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":edit",
        "open a phrase in `$VISUAL`/`$EDITOR` as a temp `.fl` file and submit if modified",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":image",
        "save or load a live VM session `.fvm` image (`:image save <path>` / `:image load <path>`)",
    ),
    #[cfg(target_arch = "wasm32")]
    (
        ":image",
        "save, load, or list VM session images (`:image save <name>` / `:image load <name>` / `:image list`)",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":reload",
        "re-check changed project modules and hot-swap compatible definitions",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":watch",
        "pin a pure project expression, refreshed after each accepted reload",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":watches",
        "list pinned expressions with their values and revisions",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (":unwatch", "unpin a watched expression by id"),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":reload!",
        "force a full reload of project modules and replay declarations",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":test",
        "run the project's tests as the accepted revision has them",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":module",
        "focus a module (including private names) or `-` to reset",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":redef",
        "hot-swap a definition in place (or migrate state with `with <fn>`)",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":migrate",
        "migrate a live state cell atomically via a pure `Old -> New` function",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (":js", "show emitted JavaScript for a phrase"),
    #[cfg(not(target_arch = "wasm32"))]
    (":go", "show emitted Go for a phrase"),
    (":ir", "show portable IR for a phrase"),
    (":bc", "show prepared VM bytecode for a phrase"),
    (":bytecode", "show prepared VM bytecode for a phrase"),
    #[cfg(not(target_arch = "wasm32"))]
    (":tui", "open the native terminal inspector"),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":debug",
        "step through a VM expression in the terminal inspector",
    ),
    (":fix", "preview safe fixes for the last failed phrase"),
    (
        ":fix!",
        "apply safe fixes for the last failed phrase immediately",
    ),
    (":handle", "install a session-wide effect handler"),
    (":provide", "install a session-wide service layer"),
    #[cfg(not(target_arch = "wasm32"))]
    (":bg", "run a task in the background"),
    #[cfg(not(target_arch = "wasm32"))]
    (":jobs", "list background jobs"),
    #[cfg(not(target_arch = "wasm32"))]
    (":kill", "stop a background job with finalization"),
    (
        ":backend",
        "show or switch the active REPL execution backend",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":restart",
        "restart the active REPL engine and restore declarations and plain-data `let!` values",
    ),
    (
        ":rerun",
        "re-run a recorded phrase by number (e.g. to recreate a lost `let!` binding)",
    ),
    (
        ":break",
        "stop at a function, a file line, an operation, a machine's steps or a raised failure (VM)",
    ),
    (":breaks", "list the breakpoints"),
    (":delete", "delete a breakpoint by number"),
    (":continue", "run the paused phrase on to its next stop"),
    (
        ":step",
        "step the paused phrase to the next line, into calls",
    ),
    (
        ":next",
        "step the paused phrase to the next line, over calls",
    ),
    (
        ":finish",
        "run the paused phrase until its function returns",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":pause",
        "stop the attached program where it is (`flick repl --attach`)",
    ),
    (
        ":stack",
        "list the paused phrase's frames (`--handlers` with their handlers)",
    ),
    (
        ":frame",
        "select a frame of the paused phrase and show its values",
    ),
    (":locals", "show the selected frame's values"),
    (":abort", "end the paused phrase, running its finalizers"),
    (
        ":time",
        "measure wall time (and VM dispatch/frame counts or replay build/run split)",
    ),
    (
        ":alloc",
        "measure exact Reference VM allocations, frees, FBIP reuse, RC ops, and peak live objects",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":profile",
        "sample the VM frame stack at a fixed instruction interval and print a source-mapped profile",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (":compare", "compare an expression across backends"),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":output",
        "show full stdout buffered from the last truncated phrase",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        ":paste",
        "read raw lines until Ctrl-D or :end and evaluate together",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (":set", "configure REPL session options"),
    (
        ":reset",
        "clear all committed phrases and reset the session",
    ),
    #[cfg(target_arch = "wasm32")]
    (
        ":clear",
        "clear all committed phrases and reset the session",
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (":drop", "drop the last committed phrase"),
    (":help", "show available REPL commands"),
    (":h", "show available REPL commands"),
    (":?", "show available REPL commands"),
    #[cfg(not(target_arch = "wasm32"))]
    (":quit", "exit the REPL"),
    #[cfg(not(target_arch = "wasm32"))]
    (":q", "exit the REPL"),
];

const SET_OPTIONS: &[(&str, &str)] = &[
    ("editmode", "line-editing keymap (`emacs` or `vi`)"),
    ("print-depth", "maximum nesting depth for printed values"),
    (
        "print-width",
        "line width for printed values (`<N>` or `auto`)",
    ),
    (
        "timeout",
        "per-phrase evaluation timeout (`500ms`, `10s`, `off`)",
    ),
    (
        "replay-effects",
        "policy for non-data `let!` replay (`warn` or `refuse`)",
    ),
    ("redef-mode", "redefinition mode (`shadow` or `hotswap`)"),
    ("redef", "toggle hot-swap redef mode (`on` or `off`)"),
];

const BACKENDS: &[(&str, &str)] = &[
    ("vm", "in-process Flick virtual machine"),
    ("js", "live JavaScript backend session"),
    #[cfg(not(target_arch = "wasm32"))]
    ("go", "replay Go backend session"),
];

pub(super) fn complete_commands(prefix: &str) -> Vec<ReplCompletion> {
    REPL_COMMANDS
        .iter()
        .filter(|&&(cmd, _)| cmd.starts_with(prefix))
        .map(|&(cmd, desc)| ReplCompletion {
            label: cmd.to_owned(),
            kind: "command",
            detail: Some(desc.to_owned()),
            documentation: None,
        })
        .collect()
}

pub(super) fn complete_backend_names(arg: &str, rel_cursor: usize) -> Vec<ReplCompletion> {
    let prefix = word_prefix(arg, rel_cursor);
    BACKENDS
        .iter()
        .filter(|&&(name, _)| name.starts_with(prefix))
        .map(|&(name, desc)| ReplCompletion {
            label: name.to_owned(),
            kind: "keyword",
            detail: Some(desc.to_owned()),
            documentation: None,
        })
        .collect()
}

pub(super) fn complete_set_args(arg: &str, rel_cursor: usize) -> Vec<ReplCompletion> {
    let before = &arg[..clamp_char_boundary(arg, rel_cursor)];
    let trimmed = before.trim_start();
    let trailing_ws = before.ends_with(char::is_whitespace);
    let tokens: Vec<&str> = trimmed.split_whitespace().collect();

    if tokens.is_empty() || (tokens.len() == 1 && !trailing_ws) {
        let prefix = tokens.first().copied().unwrap_or("");
        return SET_OPTIONS
            .iter()
            .filter(|&&(opt, _)| opt.starts_with(prefix))
            .map(|&(opt, desc)| ReplCompletion {
                label: opt.to_owned(),
                kind: "option",
                detail: Some(desc.to_owned()),
                documentation: None,
            })
            .collect();
    }

    let opt = tokens[0];
    let val_prefix = if trailing_ws && tokens.len() == 1 {
        ""
    } else if tokens.len() == 2 && !trailing_ws {
        tokens[1]
    } else {
        return Vec::new();
    };

    let values: &[(&str, &str)] = match opt {
        "editmode" => &[
            ("emacs", "Emacs keybindings (default)"),
            ("vi", "Vi modal keybindings"),
        ],
        "replay-effects" => &[
            ("warn", "warn before re-executing non-data let! effects"),
            ("refuse", "refuse to re-execute non-data let! effects"),
        ],
        "redef-mode" => &[
            ("shadow", "new declarations shadow earlier names (default)"),
            (
                "hotswap",
                "redefining an existing name hot-swaps it live in place",
            ),
        ],
        "redef" => &[
            ("on", "enable live hot-swap redef mode"),
            ("off", "use default shadowing for plain declarations"),
        ],
        "print-width" => &[("auto", "follow current terminal width")],
        "timeout" => &[
            ("off", "disable per-phrase evaluation timeout"),
            ("5s", "5-second timeout"),
            ("30s", "30-second timeout"),
            ("60s", "60-second timeout"),
        ],
        _ => &[],
    };
    values
        .iter()
        .filter(|&&(v, _)| v.starts_with(val_prefix))
        .map(|&(v, desc)| ReplCompletion {
            label: v.to_owned(),
            kind: "keyword",
            detail: Some(desc.to_owned()),
            documentation: None,
        })
        .collect()
}

pub(super) fn complete_flag_prefix(
    arg: &str,
    rel_cursor: usize,
    flags: &[(&str, &str)],
) -> Vec<ReplCompletion> {
    maybe_complete_flags(arg, rel_cursor, flags).unwrap_or_default()
}

pub(super) fn maybe_complete_flags(
    arg: &str,
    rel_cursor: usize,
    flags: &[(&str, &str)],
) -> Option<Vec<ReplCompletion>> {
    let before = &arg[..clamp_char_boundary(arg, rel_cursor)];
    let start = before
        .char_indices()
        .rev()
        .find(|&(_, c)| c.is_whitespace())
        .map_or(0, |(i, c)| i + c.len_utf8());
    let token = &before[start..];
    if !token.starts_with('-') {
        return None;
    }
    Some(
        flags
            .iter()
            .filter(|&&(flag, _)| flag.starts_with(token))
            .map(|&(flag, desc)| ReplCompletion {
                label: flag.to_owned(),
                kind: "option",
                detail: Some(desc.to_owned()),
                documentation: None,
            })
            .collect(),
    )
}

pub(super) fn skip_leading_flags(arg: &str, limit: usize, value_flags: &[&str]) -> usize {
    let slice = &arg[..clamp_char_boundary(arg, limit)];
    let mut pos = 0;
    while pos < slice.len() {
        let rest = &slice[pos..];
        let ws = rest.len() - rest.trim_start().len();
        pos += ws;
        if pos >= slice.len() {
            break;
        }
        let tok_rest = &slice[pos..];
        let tok_len = tok_rest.find(char::is_whitespace).unwrap_or(tok_rest.len());
        let tok = &tok_rest[..tok_len];
        if !tok.starts_with("--") {
            break;
        }
        pos += tok_len;
        if value_flags.contains(&tok) {
            let after_ws = &slice[pos..];
            let gap = after_ws.len() - after_ws.trim_start().len();
            pos += gap;
            if pos < slice.len() {
                let val_rest = &slice[pos..];
                let val_len = val_rest.find(char::is_whitespace).unwrap_or(val_rest.len());
                pos += val_len;
            }
        }
    }
    pos
}
