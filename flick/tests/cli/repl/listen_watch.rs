//! CLI acceptance test for project watches over `flick repl --listen --watch`
//! (#1536): two watch clients and one that knows only the older methods
//! share a session; an edit of a transitive dependency on disk is evaluated
//! once and reaches both watch clients as the same snapshot.

use std::fs;
use std::io::{BufRead, BufReader};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use super::listen::{read_rpc, recv_response_for, unique_tmp, write_rpc};

const CART: &str = "module App.Cart exposing (total)\n\nimport App.Calc\n\ntotal : Int\nlet total = App.Calc.price 21\n";

fn calc(factor: u32) -> String {
    format!("module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x * {factor}\n")
}

/// A project depending on `std`, with `App.Cart` reading `App.Calc`.
fn project(tag: &str) -> PathBuf {
    let dir = unique_tmp(tag);
    let std_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    fs::create_dir_all(dir.join("src/App")).expect("mkdir src/App");
    let manifest = format!(
        "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n\n\
         [dependencies]\nstd = {{ path = '{}' }}\n",
        std_dir.display()
    );
    fs::write(dir.join("flick.toml"), manifest).expect("write flick.toml");
    write_source(&dir, "App/Calc.fl", &calc(2));
    write_source(&dir, "App/Cart.fl", CART);
    dir
}

/// Writes through a sibling and a rename, as editors that save atomically do.
fn write_source(dir: &Path, rel: &str, text: &str) {
    let path = dir.join("src").join(rel);
    let tmp = path.with_extension("fl.tmp");
    fs::write(&tmp, text)
        .and_then(|()| fs::rename(&tmp, &path))
        .expect("write a source");
}

struct Client {
    write: UnixStream,
    read: BufReader<UnixStream>,
    next_id: u64,
}

impl Client {
    fn connect(sock: &Path) -> Self {
        let write = UnixStream::connect(sock).expect("connect to the session");
        let read = BufReader::new(write.try_clone().expect("clone the stream"));
        Self {
            write,
            read,
            next_id: 0,
        }
    }

    /// The result of `method`, with the notifications that came before it.
    fn call(&mut self, method: &str, params: &Value) -> (Value, Vec<Value>) {
        self.next_id += 1;
        let msg =
            json!({ "jsonrpc": "2.0", "id": self.next_id, "method": method, "params": params });
        write_rpc(&mut self.write, &msg);
        let (resp, notes) = recv_response_for(&mut self.read, self.next_id);
        (resp["result"].clone(), notes)
    }

    /// The first `watch/changed` snapshot whose first watch shows `value`.
    fn wait_for_value(&mut self, value: &str) -> Value {
        let deadline = Instant::now() + Duration::from_mins(1);
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            assert!(!left.is_zero(), "no watch/changed with {value}");
            self.read
                .get_ref()
                .set_read_timeout(Some(left))
                .expect("set a timeout");
            let note = read_rpc(&mut self.read).expect("the session is open");
            if note["method"] == "watch/changed" && note["params"]["watches"][0]["value"] == value {
                return note["params"].clone();
            }
        }
    }
}

/// How many watch calculations the session has traced.
fn watch_runs(trace: &Path) -> usize {
    let text = fs::read_to_string(trace).unwrap_or_default();
    text.lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|line| line["ev"] == "phase" && line["name"] == "watch-run")
        .count()
}

#[test]
fn a_disk_edit_is_evaluated_once_and_reaches_both_watch_clients() {
    let dir = project("watch-proj");
    let trace = dir.join("watch-trace.jsonl");
    let sock = unique_tmp("watch.sock");
    let _ = fs::remove_file(&sock);
    let mut server = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            &dir.display().to_string(),
            "repl",
            "--watch",
            "--listen",
        ])
        .arg(&sock)
        .env("PATH", "")
        .env("FLICK_REPL_WATCH_TRACE", &trace)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn flick repl --watch --listen");
    let mut ready = String::new();
    BufReader::new(server.stdout.take().expect("server stdout"))
        .read_line(&mut ready)
        .expect("read the ready line");
    assert!(ready.contains("flick-repl/0.1"), "{ready}");

    let mut editor = Client::connect(&sock);
    let mut viewer = Client::connect(&sock);
    let mut old = Client::connect(&sock);
    let (describe, _) = old.call("describe", &json!({}));
    assert_eq!(describe["capabilities"]["watch"], true);
    assert_eq!(describe["capabilities"]["watchFiles"], true);

    let (added, _) = editor.call("watch/add", &json!({ "expr": "App.Cart.total" }));
    assert_eq!(added["watch"]["value"], "42", "{added}");
    let (listed, _) = viewer.call("watch/list", &json!({}));
    assert_eq!(listed["seq"], added["seq"]);
    assert_eq!(listed["watches"][0], added["watch"]);
    let runs = watch_runs(&trace);

    write_source(&dir, "App/Calc.fl", &calc(3));
    let on_editor = editor.wait_for_value("63");
    let on_viewer = viewer.wait_for_value("63");
    assert_eq!(on_editor, on_viewer);
    assert!(
        on_editor["seq"].as_u64() > added["seq"].as_u64(),
        "{on_editor}"
    );
    assert!(
        on_editor["revision"].as_u64() > listed["revision"].as_u64(),
        "{on_editor}"
    );
    // one calculation served both clients
    assert_eq!(watch_runs(&trace), runs + 1);

    // the watches outlive a connection; a new one catches up with watch/list
    drop(viewer);
    let mut returning = Client::connect(&sock);
    let (current, _) = returning.call("watch/list", &json!({}));
    assert_eq!(current, on_editor);

    let (_, notes) = old.call("describe", &json!({}));
    assert!(
        notes.iter().all(|n| n["method"] != "watch/changed"),
        "a client that never asked got {notes:?}"
    );
    let (shutdown, _) = editor.call("shutdown", &json!({}));
    assert_eq!(shutdown["shutdown"], true);
    let status = server.wait().expect("wait for the session");
    assert!(status.success(), "{status:?}");
    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_file(&sock);
}
