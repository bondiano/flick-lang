//! `flick_fix`: the hook after an edit as a host runs it, and what the tool
//! does to a buffer, to another file and without the flag.

use std::collections::VecDeque;

use super::super::agent_claude::settings;
use super::super::agent_fix::{DEEP, HIDDEN, MIXED, WRITTEN, project as fixed_project, text};
use super::*;
use crate::common::flick_in;

const USERS: &str = "src/Users.fl";

fn allowed(dir: &Path) -> Mcp {
    Mcp::greeted(dir, &["--allow-fix"])
}

/// An agent without a model: it takes the next canned response, runs the
/// edits in it and after each the hooks of the project's settings.
struct Host {
    server: Mcp,
    hooks: Value,
    responses: VecDeque<Value>,
    /// What the next request would tell the model.
    told: Vec<Value>,
    model_requests: usize,
    edits: usize,
    hook_calls: usize,
}

impl Host {
    /// The host of a project that `flick agent init --claude` set up.
    fn new(dir: &Path, responses: Vec<Value>) -> Self {
        let (servers, settings) = settings(dir);
        let server = &servers["mcpServers"]["flick"];
        assert_eq!(server["command"], "flick");
        let args = server["args"].as_array().expect("arguments");
        let args: Vec<_> = args.iter().filter_map(Value::as_str).collect();
        // `spawn` starts it with the first two
        assert_eq!(args[..2], ["mcp", "--stdio"]);
        Self {
            server: Mcp::greeted(dir, &args[2..]),
            hooks: settings["hooks"]["PostToolUse"].clone(),
            responses: responses.into(),
            told: Vec::new(),
            model_requests: 0,
            edits: 0,
            hook_calls: 0,
        }
    }

    /// One request to the model and the work of its response.
    fn turn(&mut self) {
        self.model_requests += 1;
        self.told.clear();
        let response = self.responses.pop_front().expect("a canned response");
        for edit in response.as_array().expect("tool calls") {
            let path = edit["input"]["file_path"].as_str().expect("a path");
            let content = edit["input"]["content"].as_str().expect("content");
            fs::write(path, content).expect("write");
            self.edits += 1;
            self.after(edit);
        }
    }

    fn after(&mut self, edit: &Value) {
        let tool = edit["name"].as_str().expect("a tool");
        for group in self.hooks.as_array().expect("groups").clone() {
            let matcher = group["matcher"].as_str().expect("a matcher");
            if !matcher.split('|').any(|name| name == tool) {
                continue;
            }
            for hook in group["hooks"].as_array().expect("hooks") {
                assert_eq!(
                    (&hook["type"], &hook["server"]),
                    (&"mcp_tool".into(), &"flick".into())
                );
                let mut input = hook["input"].clone();
                let wanted = input["path"].as_str().expect("a path");
                assert_eq!(wanted, "${tool_input.file_path}");
                input["path"] = edit["input"]["file_path"].clone();
                let params = json!({ "name": hook["tool"], "arguments": input });
                let result = self.server.request("tools/call", &params)["result"].take();
                self.hook_calls += 1;
                self.told.push(hook_answer(&result));
            }
        }
    }
}

/// The JSON a hook reads from the one text item of a tool result.
fn hook_answer(result: &Value) -> Value {
    assert_eq!(result["isError"], false, "{result:#}");
    let content = result["content"].as_array().expect("content");
    assert_eq!(content.len(), 1);
    let text = content[0]["text"].as_str().expect("text");
    serde_json::from_str(text).expect("only JSON")
}

fn write(dir: &Path, path: &str, content: &str) -> Value {
    json!({ "name": "Write", "input": { "file_path": dir.join(path), "content": content } })
}

#[test]
fn one_response_of_a_model_is_repaired_before_its_next_request() {
    let start = "module Users exposing ()\n";
    let dir = fixed_project("mcp_host", &[(USERS, start)]);
    let by_check = fixed_project("mcp_host_check", &[(USERS, WRITTEN)]);
    let checked = flick_in(&by_check, &["check", "--fix"]);
    assert!(checked.status.success(), "{checked:?}");

    let mut host = Host::new(&dir, vec![json!([write(&dir, USERS, WRITTEN)])]);
    host.turn();
    assert_eq!(text(&dir, USERS), text(&by_check, USERS));
    assert_eq!(
        (host.model_requests, host.edits, host.hook_calls),
        (1, 1, 1)
    );
    let context = &host.told[0]["hookSpecificOutput"]["additionalContext"];
    assert!(
        context.as_str().is_some_and(|c| c.contains("FLICK-T097")),
        "{:?}",
        host.told
    );
    let checked = flick_in(&dir, &["check"]);
    assert!(checked.status.success(), "{checked:?}");

    // the file as it is now, written once more
    let fixed = text(&dir, USERS);
    host.responses
        .push_back(json!([write(&dir, USERS, &fixed)]));
    host.turn();
    assert_eq!(text(&dir, USERS), fixed);
    assert_eq!(host.told, [json!({})]);
    assert_eq!(
        (host.model_requests, host.edits, host.hook_calls),
        (2, 2, 2)
    );
    host.server.close();
}

#[test]
fn a_call_the_signature_does_not_allow_stays_for_the_model() {
    let start = "module Mixed exposing ()\n";
    let dir = fixed_project("mcp_mixed", &[("src/Mixed.fl", start)]);
    let response = json!([write(&dir, "src/Mixed.fl", MIXED)]);
    let mut host = Host::new(&dir, vec![response]);
    host.turn();
    let after = MIXED.replace("(\\user -> user.email)", ".email");
    assert_eq!(text(&dir, "src/Mixed.fl"), after);
    assert_eq!(host.told[0]["decision"], "block");
    let reason = host.told[0]["reason"].as_str().expect("a reason");
    let (line, column) = position(&after, "Mail.send \"");
    let place = format!("src/Mixed.fl:{line}:{column}: FLICK-");
    assert!(reason.contains(&place), "{reason}");
    assert_eq!((host.model_requests, host.hook_calls), (1, 1));

    // a later edit elsewhere is not held up by what is no Flick file
    let edit = write(&dir, "notes.md", "- users\n");
    host.responses.push_back(json!([edit]));
    host.turn();
    assert_eq!(host.told, [json!({})]);
    host.server.close();
}

#[test]
fn a_buffer_is_fixed_in_memory_and_the_disk_kept() {
    let dir = fixed_project("mcp_fix_buffer", &[(USERS, WRITTEN)]);
    let before = tree(&dir);
    let mut mcp = allowed(&dir);
    let seen = mcp.call("flick_diagnostics", &json!({ "path": USERS }))["revision"].clone();
    let typed = WRITTEN.replace("module Users", "/// Who.\nmodule Users");
    mcp.ask("flick_buffer", &json!({ "path": USERS, "text": typed }));
    // the text that was seen is not the text there is
    let stale = mcp.call("flick_fix", &json!({ "path": USERS, "revision": seen }));
    assert_eq!(stale["outcome"], "invalid", "{stale:#}");
    let said = stale["diagnostics"][0]["message"].as_str().expect("why");
    assert!(said.contains("no longer at"), "{said}");

    let ask = json!({ "path": USERS, "preview": true });
    let planned = mcp.call("flick_fix", &ask);
    assert_eq!(planned["payload"]["text"], Value::Null, "{planned:#}");
    assert_eq!(
        mcp.codes(&json!({ "path": USERS })),
        ["FLICK-T097", "FLICK-T097"]
    );

    // a preview is about the files as they still are
    let now = &planned["revision"];
    assert_eq!(*now, planned["payload"]["revision-before"]);
    assert_ne!(*now, planned["payload"]["revision-after"]);
    let done = mcp.ask("flick_fix", &json!({ "path": USERS, "revision": now }));
    assert_eq!(
        (&done["result"], &done["written"]),
        (&"fixed".into(), &json!(false))
    );
    let text = done["text"].as_str().expect("the text of the buffer");
    assert!(text.starts_with("/// Who.\n") && text.contains("List.map .email allowed"));
    // the server holds that text from now on
    assert_eq!(mcp.codes(&json!({ "path": USERS })), [""; 0]);
    assert_eq!(
        mcp.ask("flick_fix", &json!({ "path": USERS }))["result"],
        "unchanged"
    );
    mcp.ask("flick_buffer", &json!({ "path": USERS }));
    assert_eq!(
        mcp.codes(&json!({ "path": USERS })),
        ["FLICK-T097", "FLICK-T097"]
    );
    mcp.close();
    assert!(tree(&dir) == before, "a buffer reached the disk");
}

#[test]
fn a_refused_fix_changes_neither_the_disk_nor_the_answers() {
    let files = [
        ("src/Deep.fl", DEEP),
        ("src/Hidden.fl", HIDDEN),
        (USERS, WRITTEN),
    ];
    let dir = fixed_project("mcp_fix_refused", &files);
    fs::write(dir.with_file_name("mcp_fix_outside.fl"), WRITTEN).expect("write");
    let before = tree(&dir);
    let mut mcp = allowed(&dir);
    let all = mcp.call("flick_diagnostics", &json!({}));
    for (path, reason) in [
        ("src/Deep.fl", "not-settled"),
        ("src/Hidden.fl", "new-error"),
    ] {
        let answer = mcp.call("flick_fix", &json!({ "path": path }));
        assert_eq!(answer["outcome"], "partial");
        assert_eq!(answer["payload"]["refusal"]["reason"], reason);
        assert_eq!(answer["revision"], all["revision"]);
        assert_eq!(answer["payload"]["revision-after"], all["revision"]);
        let params = json!({ "name": "flick_fix", "arguments": { "path": path, "hook": true } });
        let hook = hook_answer(&mcp.request("tools/call", &params)["result"]);
        assert_eq!(hook["decision"], "block", "{hook:#}");
    }
    let planned = mcp.ask("flick_fix", &json!({ "path": USERS, "preview": true }));
    assert_eq!(
        (&planned["result"], &planned["written"]),
        (&"fixed".into(), &json!(false))
    );
    assert_eq!(mcp.call("flick_diagnostics", &json!({})), all);

    // the disk moved on since the answer the caller has
    fs::write(dir.join(USERS), format!("{WRITTEN}\n")).expect("edit");
    let ask = json!({ "path": USERS, "revision": all["revision"] });
    assert_eq!(mcp.call("flick_fix", &ask)["outcome"], "invalid");
    fs::write(dir.join(USERS), WRITTEN).expect("edit");

    for (arguments, message) in [
        (json!({ "path": "../mcp_fix_outside.fl" }), "is outside"),
        (json!({}), "needs a `path`"),
        (
            json!({ "path": USERS, "hook": true, "preview": true }),
            "no `preview`",
        ),
        (json!({ "path": USERS, "text": "" }), "takes no `text`"),
    ] {
        let answer = mcp.call("flick_fix", &arguments);
        assert_eq!(answer["outcome"], "invalid", "{answer:#}");
        let said = answer["diagnostics"][0]["message"].as_str().expect("why");
        assert!(said.contains(message), "{said}");
    }
    mcp.close();
    assert!(tree(&dir) == before, "a refused fix changed a file");
}

#[test]
fn the_tool_is_there_only_with_the_flag() {
    let dir = fixed_project("mcp_fix_flag", &[(USERS, WRITTEN)]);
    let listed = |mcp: &mut Mcp| {
        let reply = mcp.request("tools/list", &json!({}));
        let tools = reply["result"]["tools"].as_array().expect("tools").clone();
        tools.into_iter().find(|tool| tool["name"] == "flick_fix")
    };
    let mut mcp = Mcp::start(&dir);
    assert_eq!(listed(&mut mcp), None);
    let call = json!({ "name": "flick_fix", "arguments": { "path": USERS } });
    let error = &mcp.request("tools/call", &call)["error"];
    let said = error["message"].as_str().expect("a message");
    assert!(said.contains("flick mcp --stdio --allow-fix"), "{error}");
    mcp.close();
    assert_eq!(text(&dir, USERS), WRITTEN);

    let mut mcp = allowed(&dir);
    let tool = listed(&mut mcp).expect("the tool");
    assert_eq!(tool["annotations"]["readOnlyHint"], false);
    assert_eq!(tool["annotations"]["destructiveHint"], true);
    mcp.close();
}
