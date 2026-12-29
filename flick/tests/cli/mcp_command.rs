//! `flick mcp --stdio` as a client sees it: one JSON value per line in each
//! direction, over the two modules of the `flick agent` tests. No model and
//! no network.

#[path = "mcp_command/effects.rs"]
mod effects;
#[path = "mcp_command/fix.rs"]
mod fix;
#[path = "mcp_command/freshness.rs"]
mod freshness;
#[path = "mcp_command/parity.rs"]
mod parity;
#[path = "mcp_command/protocol.rs"]
mod protocol;

use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use serde_json::{Value, json};

use super::agent_context::project;
use crate::common::project as files;

struct Mcp {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    next: u64,
}

impl Mcp {
    /// A server after its handshake.
    fn start(dir: &Path) -> Self {
        Self::greeted(dir, &[])
    }

    fn greeted(dir: &Path, args: &[&str]) -> Self {
        let mut mcp = Self::spawn(dir, args);
        let hello = json!({
            "protocolVersion": "2025-11-25",
            "capabilities": {},
            "clientInfo": { "name": "test", "version": "0" },
        });
        let reply = mcp.request("initialize", &hello);
        assert_eq!(reply["result"]["serverInfo"]["name"], "flick", "{reply}");
        mcp.send(&json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }));
        mcp
    }

    fn spawn(dir: &Path, args: &[&str]) -> Self {
        let log = fs::File::create(log_of(dir)).expect("log file");
        let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["mcp", "--stdio"])
            .args(args)
            .current_dir(dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(log)
            .spawn()
            .expect("flick mcp");
        Self {
            input: child.stdin.take().expect("stdin"),
            output: BufReader::new(child.stdout.take().expect("stdout")),
            child,
            next: 0,
        }
    }

    fn write(&mut self, text: &str) {
        self.input.write_all(text.as_bytes()).expect("write");
    }

    fn send(&mut self, message: &Value) {
        self.write(&format!("{message}\n"));
    }

    fn receive(&mut self) -> Value {
        let mut line = String::new();
        self.output.read_line(&mut line).expect("read");
        assert!(line.ends_with('\n'), "the server ended: {line:?}");
        serde_json::from_str(&line).expect("a line is one JSON value")
    }

    fn request(&mut self, method: &str, params: &Value) -> Value {
        self.next += 1;
        let id = self.next;
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        let reply = self.receive();
        assert_eq!(reply["id"], id, "{reply}");
        reply
    }

    /// The answer of a tool. The text a client may read instead of the
    /// structured content holds the same object and nothing else.
    fn call(&mut self, tool: &str, arguments: &Value) -> Value {
        let params = json!({ "name": tool, "arguments": arguments });
        let result = self.request("tools/call", &params)["result"].take();
        let answer = &result["structuredContent"];
        let content = result["content"].as_array().expect("content");
        assert_eq!(content.len(), 1, "{result}");
        let text = content[0]["text"].as_str().expect("text");
        assert_eq!(*answer, serde_json::from_str::<Value>(text).expect("JSON"));
        assert_eq!(
            (&answer["schema-version"], &answer["command"]),
            (&1.into(), &tool.into())
        );
        let answered = ["success", "partial"]
            .map(Value::from)
            .contains(&answer["outcome"]);
        assert_eq!(result["isError"], !answered, "{answer:#}");
        answer.clone()
    }

    /// The payload of a complete answer.
    fn ask(&mut self, tool: &str, arguments: &Value) -> Value {
        let answer = self.call(tool, arguments);
        assert_eq!(answer["outcome"], "success", "{answer:#}");
        assert!(answer["revision"].is_string(), "{answer:#}");
        answer["payload"].clone()
    }

    fn hover(&mut self, symbol: &str) -> String {
        let answer = self.call("flick_hover", &json!({ "symbol": symbol }));
        let text = answer["payload"]["markdown"].as_str();
        text.unwrap_or_else(|| panic!("{answer:#}")).to_owned()
    }

    /// The codes `flick_diagnostics` reports, of the whole project or a file.
    fn codes(&mut self, arguments: &Value) -> Vec<String> {
        let payload = self.ask("flick_diagnostics", arguments);
        let listed = payload["diagnostics"].as_array().expect("diagnostics");
        let codes = listed.iter().filter_map(|d| d["code"].as_str());
        codes.map(str::to_owned).collect()
    }

    /// Ends the input; the server leaves nothing unsaid and no error code.
    fn close(self) {
        let Self {
            mut child,
            input,
            mut output,
            ..
        } = self;
        drop(input);
        let mut rest = String::new();
        output.read_to_string(&mut rest).expect("read");
        assert_eq!(rest, "");
        assert_eq!(child.wait().expect("exit").code(), Some(0));
    }
}

/// Beside the project, whose files a test compares.
fn log_of(dir: &Path) -> PathBuf {
    dir.with_extension("log")
}

/// Every file under `dir` with its content.
fn tree(dir: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let mut files = BTreeMap::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for entry in fs::read_dir(dir).expect("directory") {
            let path = entry.expect("entry").path();
            if path.is_dir() {
                pending.push(path);
            } else {
                files.insert(path.clone(), fs::read(&path).expect("file"));
            }
        }
    }
    files
}

/// The line and column, in characters from 1, of `needle` in `text`.
fn position(text: &str, needle: &str) -> (usize, usize) {
    let before = &text[..text.find(needle).expect("occurs")];
    let line = before.rfind('\n').map_or(0, |at| at + 1);
    (
        before.matches('\n').count() + 1,
        before[line..].chars().count() + 1,
    )
}

fn at(dir: &Path, path: &str, needle: &str) -> Value {
    let text = fs::read_to_string(dir.join(path)).expect("source");
    let (line, column) = position(&text, needle);
    json!({ "path": path, "line": line, "column": column })
}

const STORE: &str = "src/App/Store.fl";
const CHECKOUT: &str = "src/App/Checkout.fl";

#[test]
fn a_client_finds_a_declaration_of_another_module() {
    let dir = project("mcp_smoke");
    let before = tree(&dir);
    let mut mcp = Mcp::start(&dir);
    let reply = mcp.request("tools/list", &json!({}));
    let tools = reply["result"]["tools"].as_array().expect("tools");
    let names: Vec<_> = tools.iter().filter_map(|t| t["name"].as_str()).collect();
    assert_eq!(
        names,
        [
            "flick_hover",
            "flick_signature",
            "flick_definition",
            "flick_references",
            "flick_symbols",
            "flick_diagnostics",
            "flick_code_actions",
            "flick_context",
            "flick_effects",
            "flick_dependencies",
            "flick_impact",
            "flick_buffer",
        ]
    );
    for tool in tools {
        assert_eq!(tool["inputSchema"]["type"], "object");
        assert_eq!(tool["annotations"]["destructiveHint"], false);
    }

    let send = at(&dir, CHECKOUT, "Mail.send found");
    let place = json!({
        "path": CHECKOUT, "line": send["line"],
        "column": send["column"].as_u64().expect("column") + 5,
    });
    let found = mcp.ask("flick_definition", &place);
    let store = fs::read_to_string(dir.join(STORE)).expect("source");
    let start = store.find("send :").expect("declared");
    let (line, column) = position(&store, "send :");
    let declared = json!({
        "path": STORE, "range": { "start": start, "end": start + 4 },
        "line": line, "column": column,
    });
    assert_eq!(
        found,
        json!({ "definitions": [{ "module": "App.Store", "place": declared }] })
    );
    // the name leads to the same place
    for name in ["App.Store.Mail.send", "Mail.send", "send"] {
        assert_eq!(
            mcp.ask("flick_definition", &json!({ "symbol": name })),
            found
        );
    }
    let used = mcp.ask("flick_references", &json!({ "symbol": "Mail.send" }));
    let places: Vec<_> = (used["references"].as_array().expect("places").iter())
        .map(|place| (place["path"].clone(), place["line"].clone()))
        .collect();
    assert_eq!(
        places,
        [
            (CHECKOUT.into(), send["line"].clone()),
            (STORE.into(), line.into())
        ]
    );
    assert!(
        mcp.hover("Checkout.dispatch")
            .contains("Users, Mail; Timeout")
    );
    let signature = mcp.ask("flick_signature", &json!({ "symbol": "dispatch" }));
    assert_eq!(
        signature["signature"],
        "dispatch : List Int ->{Users, Mail; Timeout} (List String)"
    );
    mcp.close();
    assert!(tree(&dir) == before, "a question changed a file");
}

#[test]
fn a_name_of_several_declarations_lists_them() {
    let dir = project("mcp_names");
    fs::create_dir_all(dir.join("src/Old")).expect("dirs");
    let old = "module Old.Store exposing (Size(..), find)\n\ntype Size = Small | Large\n\nfind : Int\nlet find = 1\n";
    fs::write(dir.join("src/Old/Store.fl"), old).expect("source");
    let mut mcp = Mcp::start(&dir);
    let answer = mcp.call("flick_hover", &json!({ "symbol": "find" }));
    assert_eq!(answer["outcome"], "ambiguous");
    let payload = &answer["payload"];
    assert_eq!(
        payload["candidates"],
        json!(["App.Store.Users.find", "Old.Store.find"])
    );
    assert_eq!(payload["places"][1]["path"], "src/Old/Store.fl");
    // each candidate, and the name in one file, selects one
    for candidate in payload["candidates"].as_array().expect("candidates") {
        mcp.ask("flick_hover", &json!({ "symbol": candidate }));
    }
    let one = json!({ "symbol": "find", "path": "src/Old/Store.fl" });
    let hover = mcp.ask("flick_hover", &one);
    assert_eq!(hover["place"], payload["places"][1]);
    // a constructor with and without its type
    let small = mcp.ask(
        "flick_definition",
        &json!({ "symbol": "Old.Store.Size.Small" }),
    );
    assert_eq!(
        small,
        mcp.ask("flick_definition", &json!({ "symbol": "Old.Store.Small" }))
    );

    for (symbol, near) in [
        ("dispach", &["App.Checkout.dispatch"][..]),
        ("Nowhere", &[]),
    ] {
        let answer = mcp.call("flick_references", &json!({ "symbol": symbol }));
        assert_eq!(answer["outcome"], "missing");
        assert_eq!(answer["payload"]["candidates"], json!(near));
        assert_eq!(answer["diagnostics"][0]["code"], "FLICK-P018");
        assert_eq!(answer["diagnostics"][1], Value::Null);
    }
    // the error that hides a name is part of the answer
    fs::write(dir.join("src/Old/Store.fl"), "module Old.Store exposing (").expect("source");
    let answer = mcp.call("flick_hover", &json!({ "symbol": "Old.Store.find" }));
    assert_eq!(answer["outcome"], "missing");
    assert_eq!(answer["diagnostics"][1]["path"], "src/Old/Store.fl");
    mcp.close();
}

#[test]
fn a_limit_counts_what_it_leaves_out() {
    let dir = project("mcp_limit");
    let mut mcp = Mcp::start(&dir);
    for (tool, list, mut arguments) in [
        (
            "flick_references",
            "references",
            json!({ "symbol": "Timeout" }),
        ),
        ("flick_symbols", "symbols", json!({ "path": STORE })),
        ("flick_symbols", "symbols", json!({ "query": "i" })),
    ] {
        let all = mcp.ask(tool, &arguments);
        let items = all[list].as_array().expect("a list");
        assert!(items.len() > 1, "{all:#}");
        assert_eq!(all[format!("omitted-{list}")], 0);
        arguments["limit"] = 1.into();
        let cut = mcp.ask(tool, &arguments);
        assert_eq!(cut[list], json!([items[0]]));
        assert_eq!(cut[format!("omitted-{list}")], items.len() - 1);
    }
    mcp.close();
}

#[test]
fn a_file_nobody_checked_is_not_a_clean_one() {
    let dir = project("mcp_unchecked");
    fs::write(dir.join("notes.txt"), "not Flick\n").expect("notes");
    let mut mcp = Mcp::start(&dir);
    for tool in ["flick_diagnostics", "flick_symbols"] {
        let answer = mcp.call(tool, &json!({ "path": "notes.txt" }));
        assert_eq!(answer["outcome"], "missing", "{answer:#}");
        // one that was: a module, and a manifest
        assert_eq!(
            mcp.call(tool, &json!({ "path": STORE }))["outcome"],
            "success"
        );
    }
    assert_eq!(mcp.codes(&json!({ "path": "flick.toml" })), [""; 0]);
    mcp.close();
}

#[test]
fn a_workspace_answers_for_all_its_members() {
    const MEMBER: &str = "schema-version = 1\n\n[project]\nkind = \"lib\"\n";
    let used = "module Use exposing (two)\n\nimport Shapes exposing (size)\n\ntwo : Int\nlet two = size + size\n";
    let manifest =
        |member: &str| format!("{member}\n[dependencies]\nlib = {{ path = \"../lib\" }}\n");
    let dir = files(
        "mcp_workspace",
        &[
            (
                "flick.toml",
                "schema-version = 1\n\n[workspace]\nmembers = [\"lib\", \"app\"]\n",
            ),
            ("lib/flick.toml", MEMBER),
            (
                "lib/src/Shapes.fl",
                "module Shapes exposing (size)\n\nsize : Int\nlet size = 1\n",
            ),
            ("app/flick.toml", &manifest(MEMBER)),
            ("app/src/Use.fl", used),
        ],
    );
    // from a member too: the rest of the workspace is not outside
    for (cwd, up) in [(dir.clone(), ""), (dir.join("app"), "../")] {
        let mut mcp = Mcp::start(&cwd);
        let found = mcp.ask("flick_references", &json!({ "symbol": "size" }));
        let lib = found["references"].as_array().expect("places").iter();
        let lib = lib.filter(|p| p["path"].as_str().is_some_and(|p| p.ends_with("Shapes.fl")));
        assert_eq!(lib.count(), 3, "{found:#}");
        assert_eq!(found["references"].as_array().expect("places").len(), 6);
        // one analysis is of one member, and the answer names the other
        let impact = mcp.ask("flick_impact", &json!({ "symbol": "size" }));
        let others = impact["projects-not-searched"].as_array().expect("a list");
        let [other] = &others[..] else {
            panic!("{impact:#}")
        };
        let other = cwd.join(other.as_str().expect("a path"));
        let app = fs::canonicalize(dir.join("app")).expect("a member");
        assert_eq!(fs::canonicalize(other).expect("a project"), app);
        // the members share the manifest of the workspace, which is no project
        assert_eq!(mcp.codes(&json!({})), [""; 0]);
        let shared = json!({ "path": format!("{up}flick.toml") });
        assert_eq!(mcp.codes(&shared), [""; 0]);
        let member = json!({ "path": format!("{up}lib/flick.toml") });
        assert_eq!(mcp.codes(&member), [""; 0]);
        mcp.close();
    }
}

#[test]
fn no_question_leaves_the_project() {
    let outer = project("mcp_outer");
    let dir = outer.join("inner");
    fs::create_dir_all(dir.join("src")).expect("dirs");
    fs::copy(outer.join("flick.toml"), dir.join("flick.toml")).expect("manifest");
    let own = "module Main exposing (one)\n\none : Int\nlet one = 1\n";
    fs::write(dir.join("src/Main.fl"), own).expect("source");
    let outside = outer.join(STORE);
    #[allow(unused_mut, reason = "links need a permission on Windows")]
    let mut paths = vec![
        outside.display().to_string(),
        format!("../{STORE}"),
        format!("src/../../{STORE}"),
        format!("nowhere/../../{STORE}"),
    ];
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        symlink(&outside, dir.join("src/Linked.fl")).expect("link");
        symlink(outer.join("src"), dir.join("linked")).expect("link");
        paths.push("src/Linked.fl".to_owned());
        paths.push("linked/App/Store.fl".to_owned());
        paths.push("linked/App/New.fl".to_owned());
    }
    let mut mcp = Mcp::start(&dir);
    for path in &paths {
        for (tool, arguments) in [
            (
                "flick_hover",
                json!({ "path": path, "line": 1, "column": 8 }),
            ),
            ("flick_symbols", json!({ "path": path })),
            ("flick_diagnostics", json!({ "path": path })),
            (
                "flick_code_actions",
                json!({ "path": path, "symbol": "User" }),
            ),
            ("flick_buffer", json!({ "path": path, "text": "" })),
        ] {
            let answer = mcp.call(tool, &arguments);
            assert_eq!(answer["outcome"], "invalid", "{path}: {answer:#}");
            let message = answer["diagnostics"][0]["message"].as_str();
            assert!(
                message.is_some_and(|m| m.contains("is outside")),
                "{answer:#}"
            );
        }
    }
    // nor does a name, through a link the analysis follows
    let answer = mcp.call("flick_hover", &json!({ "symbol": "User" }));
    assert_eq!(answer["outcome"], "missing", "{answer:#}");
    let listed = mcp.call("flick_symbols", &json!({}));
    let names: Vec<_> = (listed["payload"]["symbols"]
        .as_array()
        .expect("symbols")
        .iter())
    .map(|symbol| symbol["name"].clone())
    .collect();
    assert_eq!(names, ["one"]);
    mcp.close();
}
