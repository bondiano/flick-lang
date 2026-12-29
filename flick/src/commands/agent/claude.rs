//! What `flick agent init --claude` adds for Claude Code beside `AGENTS.md`:
//! the server of `flick mcp`, and a hook that has it fix each edited file.

use std::collections::BTreeMap;
use std::path::Path;

use flick_core::diagnostics::Diagnostic;
use flick_core::project::Host;
use flick_core::source::SourceMap;
use serde::Serialize;
use serde_json::{Value, json};

use crate::lsp::canonical;
use crate::sources::FsHost;

use super::init::{Action, Edited, existing, refused, write};
use super::insert::{Part, pretty};

const SERVER: &str = "flick";

#[derive(Serialize)]
struct Server {
    command: &'static str,
    args: [&'static str; 3],
}

#[derive(Serialize)]
struct Matched {
    matcher: &'static str,
    hooks: [Hook; 1],
}

#[derive(Serialize)]
struct Hook {
    r#type: &'static str,
    server: &'static str,
    tool: &'static str,
    input: Input,
}

#[derive(Serialize)]
struct Input {
    path: &'static str,
    hook: bool,
}

fn server() -> Server {
    Server {
        command: "flick",
        args: ["mcp", "--stdio", "--allow-fix"],
    }
}

fn hook() -> Matched {
    Matched {
        matcher: "Edit|Write",
        hooks: [Hook {
            r#type: "mcp_tool",
            server: SERVER,
            tool: "flick_fix",
            input: Input {
                path: "${tool_input.file_path}",
                hook: true,
            },
        }],
    }
}

/// What became of the settings: each file edited or already right, and why
/// any other was left alone.
#[derive(Default)]
pub struct Settings {
    pub files: Vec<Edited>,
    pub refused: Vec<Diagnostic>,
}

/// Adds the server and the hook to the settings of the project at `dir`.
pub fn settings(host: &FsHost, sources: &mut SourceMap, dir: &Path, dry_run: bool) -> Settings {
    let servers = BTreeMap::from([("mcpServers", BTreeMap::from([(SERVER, server())]))]);
    let hooks = BTreeMap::from([("hooks", BTreeMap::from([("PostToolUse", [hook()])]))]);
    let mut done = Settings::default();
    for (path, add, whole) in [
        (".mcp.json", with_server as Add, pretty(&servers, "  ")),
        (".claude/settings.json", with_hook, pretty(&hooks, "  ")),
    ] {
        match edit(host, sources, dir, path, add, dry_run) {
            Ok(edited) => done.files.push(edited),
            Err(diagnostic) => done.refused.push(diagnostic.with_fix(|| {
                let hint = format!("add this to `{path}` by hand:\n{whole}");
                (hint, Vec::new())
            })),
        }
    }
    done
}

/// The text with the setting in it, `None` when it is there, or why it
/// cannot be added.
type Add = fn(&Part<'_>) -> Result<Option<String>, &'static str>;

fn edit(
    host: &FsHost,
    sources: &mut SourceMap,
    dir: &Path,
    name: &str,
    add: Add,
    dry_run: bool,
) -> Result<Edited, Diagnostic> {
    let target = dir.join(name);
    let path = host.display(&target);
    // a linked directory may be the one of the user's own settings
    let parent = target.parent().unwrap_or(dir);
    if canonical(parent) != canonical(dir).join(parent.strip_prefix(dir).unwrap_or(parent)) {
        let message = format!("`{path}` is outside the project: a directory of it is a link");
        return Err(refused(message));
    }
    let file = existing(sources, &target, &path)?;
    let before = file.map(|file| sources.get(file).text.as_str());
    let text = before.unwrap_or("{}\n");
    let after = Part::whole(text)
        .map_err(|why| format!("it is not plain JSON, {why}"))
        .and_then(|whole| add(&whole).map_err(str::to_owned))
        .map_err(|why| refused(format!("cannot edit `{path}`: {why}")))?;
    let action = match (&after, before) {
        (None, _) => Action::Unchanged,
        (_, None) => Action::Created,
        _ => Action::Added,
    };
    let new = after.unwrap_or_else(|| text.to_owned());
    write(&target, path, before, &new, action, dry_run)
}

fn with_server(whole: &Part<'_>) -> Result<Option<String>, &'static str> {
    let members = whole.members().ok_or("it is no JSON object")?;
    let Some(servers) = members.get("mcpServers") else {
        let servers = BTreeMap::from([(SERVER, server())]);
        return Ok(Some(whole.with(Some("mcpServers"), &servers)));
    };
    let known = (servers.members()).ok_or("its `mcpServers` is no JSON object")?;
    match known.get(SERVER) {
        None => Ok(Some(servers.with(Some(SERVER), &server()))),
        Some(own) if own.value() == json!(server()) => Ok(None),
        Some(_) => Err("it has another server `flick`"),
    }
}

fn with_hook(whole: &Part<'_>) -> Result<Option<String>, &'static str> {
    let members = whole.members().ok_or("it is no JSON object")?;
    let Some(hooks) = members.get("hooks") else {
        let hooks = BTreeMap::from([("PostToolUse", [hook()])]);
        return Ok(Some(whole.with(Some("hooks"), &hooks)));
    };
    let events = hooks.members().ok_or("its `hooks` is no JSON object")?;
    let Some(after_tools) = events.get("PostToolUse") else {
        return Ok(Some(hooks.with(Some("PostToolUse"), &[hook()])));
    };
    let known = (after_tools.items()).ok_or("its `PostToolUse` is no JSON array")?;
    let known: Vec<Value> = known.iter().map(Part::value).collect();
    if known.contains(&json!(hook())) {
        return Ok(None);
    }
    // two hooks that fix one file would run at the same time
    let fixes = |value: &Value| {
        let words = value.to_string().replace("\",\"", " ");
        words.contains("flick_fix") || words.contains("agent fix")
    };
    if known.iter().any(fixes) {
        return Err("it has another hook that runs the fixes of Flick");
    }
    Ok(Some(after_tools.with(None, &hook())))
}
