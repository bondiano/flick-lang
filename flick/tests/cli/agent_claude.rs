//! `flick agent init --claude`: the settings of Claude Code it adds, and the
//! files it leaves to their owner.

use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::Path;

use serde_json::{Value, json};

use super::agent_init::{LIB, init, project};
use super::agent_json::{ask, mismatch, schema};

const SERVERS: &str = ".mcp.json";
const HOOKS: &str = ".claude/settings.json";

fn text(dir: &Path, path: &str) -> String {
    fs::read_to_string(dir.join(path)).expect("a file")
}

/// Sets a project up and returns its `.mcp.json` and `.claude/settings.json`.
pub fn settings(dir: &Path) -> (Value, Value) {
    let (code, _, stderr) = init(dir, &["--claude"]);
    assert_eq!((code, stderr.as_str()), (Some(0), ""));
    let read = |path| serde_json::from_str(&text(dir, path)).expect("JSON");
    (read(SERVERS), read(HOOKS))
}

fn server() -> Value {
    json!({ "command": "flick", "args": ["mcp", "--stdio", "--allow-fix"] })
}

fn hook() -> Value {
    json!({
        "matcher": "Edit|Write",
        "hooks": [{
            "type": "mcp_tool", "server": "flick", "tool": "flick_fix",
            "input": { "path": "${tool_input.file_path}", "hook": true },
        }],
    })
}

#[test]
fn absent_settings_are_created_once() {
    let dir = project("claude_absent", &[("flick.toml", LIB)]);
    let (code, planned, _) = init(&dir, &["--claude", "--dry-run"]);
    assert_eq!(code, Some(0));
    for said in [
        "Would create AGENTS.md\n",
        "Would create .mcp.json\n--- /dev/null\n",
        "+++ .claude/settings.json\n",
    ] {
        assert!(planned.contains(said), "no `{said}` in {planned}");
    }
    assert!(!dir.join(SERVERS).exists() && !dir.join(".claude").exists());

    let (servers, hooks) = settings(&dir);
    assert_eq!(servers, json!({ "mcpServers": { "flick": server() } }));
    assert_eq!(hooks, json!({ "hooks": { "PostToolUse": [hook()] } }));
    // the order a reader expects, not that of the alphabet
    assert!(
        text(&dir, SERVERS)
            .starts_with("{\n  \"mcpServers\": {\n    \"flick\": {\n      \"command\"")
    );
    let before = (text(&dir, SERVERS), text(&dir, HOOKS));
    let (code, said, _) = init(&dir, &["--claude"]);
    assert_eq!(code, Some(0));
    assert_eq!(
        said,
        "AGENTS.md is up to date\n.mcp.json is up to date\n.claude/settings.json is up to date\n"
    );
    assert_eq!((text(&dir, SERVERS), text(&dir, HOOKS)), before);

    // without the flag nobody's settings are looked at
    fs::write(dir.join(SERVERS), "nonsense").expect("write");
    let (code, said, _) = init(&dir, &[]);
    assert_eq!(
        (code, said.as_str()),
        (Some(0), "AGENTS.md is up to date\n")
    );
}

#[test]
fn other_settings_stay_byte_for_byte() {
    let servers = "{\r\n\t\"mcpServers\" : {\r\n\t\t\"b\": { \"command\":\"b\" },\r\n\t\t\"a\": {}\r\n\t},\r\n\t\"z\": 1.0\r\n}";
    let hooks = "{\n    \"permissions\": {\"allow\": [ ]},\n    \"hooks\": {\n        \"PostToolUse\": [\n            {\"matcher\": \"Bash\", \"hooks\": []}\n        ],\n        \"Stop\": []\n    },\n    \"a\": 1e2\n}\n";
    let files = [("flick.toml", LIB), (SERVERS, servers), (HOOKS, hooks)];
    let dir = project("claude_joined", &files);
    let (joined, joined_hooks) = settings(&dir);
    assert_eq!(joined["mcpServers"]["flick"], server());
    assert_eq!(joined_hooks["hooks"]["PostToolUse"][1], hook());
    for (path, before) in [(SERVERS, servers), (HOOKS, hooks)] {
        let after = text(&dir, path);
        let same = before
            .bytes()
            .zip(after.bytes())
            .take_while(|(a, b)| a == b);
        let head = same.count();
        assert!(after.ends_with(&before[head..]), "{after}");
        assert!(after.len() > before.len());
        assert_eq!(after.contains("\r\n"), before.contains("\r\n"));
        assert_eq!(
            after.matches('\n').count(),
            after.lines().count() - usize::from(!after.ends_with('\n'))
        );
    }
    let before = (text(&dir, SERVERS), text(&dir, HOOKS));
    settings(&dir);
    assert_eq!((text(&dir, SERVERS), text(&dir, HOOKS)), before);
}

#[test]
fn settings_that_say_otherwise_are_left_with_a_hint() {
    let schema = schema();
    let own = json!({ "command": "flick", "args": ["mcp", "--stdio"] });
    let by_command = json!({ "hooks": { "PostToolUse": [{ "matcher": "Write", "hooks": [
        { "type": "command", "command": "flick", "args": ["agent", "fix", "--hook"] },
    ] }] } });
    for (name, path, before, said) in [
        (
            "other",
            SERVERS,
            json!({ "mcpServers": { "flick": own } }).to_string(),
            "another server",
        ),
        (
            "comment",
            SERVERS,
            "{\n  // ours\n  \"mcpServers\": {}\n}\n".to_owned(),
            "not plain JSON",
        ),
        (
            "list",
            SERVERS,
            "{\"mcpServers\": []}".to_owned(),
            "is no JSON object",
        ),
        ("empty", HOOKS, String::new(), "not plain JSON"),
        ("array", HOOKS, "[]".to_owned(), "is no JSON object"),
        ("command", HOOKS, by_command.to_string(), "another hook"),
    ] {
        let files = [("flick.toml", LIB), (path, before.as_str())];
        let dir = project(&format!("claude_{name}"), &files);
        let (code, value) = ask(&dir, &["agent", "--json", "init", "--claude"]);
        assert_eq!(
            (code, &value["outcome"]),
            (Some(0), &"partial".into()),
            "{name}: {value:#}"
        );
        assert_eq!(mismatch(&schema, &schema, &value, "$"), None, "{name}");
        assert_eq!(text(&dir, path), before, "{name}");
        // the other file is not held up
        assert_eq!(value["payload"]["claude"].as_array().map(Vec::len), Some(1));
        let diagnostic = &value["diagnostics"][0];
        assert!(
            diagnostic["message"]
                .as_str()
                .is_some_and(|m| m.contains(said)),
            "{diagnostic:#}"
        );
        let hint = diagnostic["fixes"][0]["message"].as_str().expect("a hint");
        assert!(hint.contains("flick"), "{hint}");
        let (_, _, stderr) = init(&dir, &["--claude"]);
        assert!(
            stderr.contains(path) && stderr.contains("by hand"),
            "{stderr}"
        );
    }
}

#[cfg(unix)]
#[test]
fn a_link_out_of_the_project_is_not_followed() {
    let dir = project("claude_link", &[("flick.toml", LIB)]);
    let home = project("claude_home", &[("settings.json", "{}\n")]);
    symlink(&home, dir.join(".claude")).expect("a link");
    symlink(home.join("settings.json"), dir.join(SERVERS)).expect("a link");
    let (code, _, stderr) = init(&dir, &["--claude"]);
    assert_eq!(code, Some(0));
    assert!(stderr.contains("outside the project"), "{stderr}");
    assert_eq!(text(&home, "settings.json"), "{}\n");
}
