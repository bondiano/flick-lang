//! `watch/*` over one shared hub (#1536): every subscriber gets the same
//! snapshot, clients that never asked get none, and `seq` orders them.

use std::path::PathBuf;
use std::sync::{Arc, mpsc};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs, process};

use flick_core::repl::PrintOptions;
use serde_json::{Value, json};

use super::hub::SessionHub;
use crate::repl::backend_switch::{SwitchingReplEngine, resolve_cli_backend};
use crate::repl::config::ProjectContext;

const CART: &str = "module App.Cart exposing (total)\nimport App.Calc\ntotal : Int\nlet total = App.Calc.price 21\n";

fn calc(factor: u32) -> String {
    format!("module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x * {factor}\n")
}

/// A project whose `App.Cart.total` reaches `App.Calc` only through `App.Cart`.
struct Project(PathBuf);

impl Project {
    fn new(tag: &str) -> Self {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = env::temp_dir().join(format!(
            "flick-listen-watch-{tag}-{}-{stamp}",
            process::id()
        ));
        fs::create_dir_all(dir.join("src/App")).expect("create the project");
        let project = Self(dir);
        project.write(
            "flick.toml",
            "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n",
        );
        project.write("src/App/Calc.fl", &calc(2));
        project.write("src/App/Cart.fl", CART);
        project
    }

    /// Writes through a sibling and a rename, so the watcher never reads a
    /// half-written module.
    fn write(&self, rel: &str, text: &str) {
        let path = self.0.join(rel);
        let tmp = self.0.join(format!(".{}.tmp", rel.replace('/', "_")));
        fs::write(&tmp, text)
            .and_then(|()| fs::rename(&tmp, &path))
            .expect("write a project file");
    }

    fn hub(&self) -> Arc<SessionHub> {
        let context = ProjectContext {
            start_dir: self.0.clone(),
            ..ProjectContext::default()
        };
        let engine = SwitchingReplEngine::new_vm_with_project(
            PrintOptions::plain(),
            Box::new(resolve_cli_backend),
            context,
        );
        SessionHub::start(engine, Some(vec![self.0.clone()]))
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// One connection: its frames, with notifications kept until read.
struct Client {
    id: u64,
    tx: mpsc::Sender<Value>,
    rx: mpsc::Receiver<Value>,
    notes: Vec<Value>,
    next: u64,
}

impl Client {
    fn connect(hub: &SessionHub) -> Self {
        let (tx, rx) = mpsc::channel();
        let id = hub.register_client(tx.clone());
        Self {
            id,
            tx,
            rx,
            notes: Vec::new(),
            next: 0,
        }
    }

    fn call(&mut self, hub: &SessionHub, method: &str, params: &Value) -> Value {
        self.next += 1;
        let msg = json!({ "jsonrpc": "2.0", "id": self.next, "method": method, "params": params });
        hub.handle_message(Some(self.id), &msg, &self.tx);
        loop {
            let frame = self
                .rx
                .recv_timeout(Duration::from_secs(60))
                .expect("a reply to every request");
            if frame["id"] == json!(self.next) {
                return frame.get("result").cloned().unwrap_or(frame);
            }
            self.notes.push(frame);
        }
    }

    /// Every `watch/changed` snapshot received so far, oldest first.
    fn changes(&mut self) -> Vec<Value> {
        self.notes.extend(self.rx.try_iter());
        self.notes
            .iter()
            .filter(|n| n["method"] == "watch/changed")
            .map(|n| n["params"].clone())
            .collect()
    }

    /// Waits for a `watch/changed` snapshot that `done` accepts.
    fn wait_for(&mut self, done: impl Fn(&Value) -> bool) -> Value {
        let deadline = Instant::now() + Duration::from_secs(60);
        loop {
            if let Some(found) = self.changes().into_iter().find(|s| done(s)) {
                return found;
            }
            let left = deadline.saturating_duration_since(Instant::now());
            let Ok(frame) = self.rx.recv_timeout(left) else {
                panic!("no matching watch/changed in {:?}", self.changes());
            };
            self.notes.push(frame);
        }
    }
}

fn first_value(snapshot: &Value) -> &Value {
    &snapshot["watches"][0]["value"]
}

fn seqs(snapshots: &[Value]) -> Vec<u64> {
    snapshots.iter().filter_map(|s| s["seq"].as_u64()).collect()
}

#[test]
fn an_edit_on_disk_reaches_every_subscriber_once_and_no_other_client() {
    let project = Project::new("subscribers");
    let hub = project.hub();
    let mut editor = Client::connect(&hub);
    let mut viewer = Client::connect(&hub);
    let mut old = Client::connect(&hub);

    let describe = old.call(&hub, "describe", &json!({}));
    assert_eq!(describe["capabilities"]["watch"], true);
    assert_eq!(describe["capabilities"]["watchFiles"], true);

    let added = editor.call(&hub, "watch/add", &json!({ "expr": "App.Cart.total" }));
    assert_eq!(added["ok"], true, "{added}");
    let watch = &added["watch"];
    assert_eq!(
        (&watch["value"], &watch["type"]),
        (&json!("42"), &json!("Int"))
    );
    assert_eq!(watch["status"], "current");
    let listed = viewer.call(&hub, "watch/list", &json!({}));
    assert_eq!(listed["seq"], added["seq"]);
    assert_eq!(&listed["watches"][0], watch);

    project.write("src/App/Calc.fl", &calc(3));
    let on_editor = editor.wait_for(|s| first_value(s) == "63");
    let on_viewer = viewer.wait_for(|s| first_value(s) == "63");
    assert_eq!(on_editor, on_viewer);
    assert!(
        on_editor["seq"].as_u64() > added["seq"].as_u64(),
        "{on_editor}"
    );
    let revision = &on_editor["revision"];
    assert!(
        revision.as_u64() > listed["revision"].as_u64(),
        "{on_editor}"
    );
    assert_eq!(&on_editor["watches"][0]["valueRevision"], revision);
    // two quick saves: whatever the watcher coalesces, snapshots come in seq
    // order, revisions never go back, and the newest shows the last save
    project.write("src/App/Calc.fl", &calc(4));
    project.write("src/App/Calc.fl", &calc(5));
    editor.wait_for(|s| first_value(s) == "105");
    let seen = editor.changes();
    let ordered = |w: &[Value]| {
        w[0]["seq"].as_u64() < w[1]["seq"].as_u64()
            && w[0]["revision"].as_u64() <= w[1]["revision"].as_u64()
    };
    assert!(seen.windows(2).all(ordered), "{seen:?}");
    assert_eq!(seen.last().map(first_value), Some(&json!("105")));
    // a client that never called watch/* receives only what it did before
    assert_eq!(old.changes(), Vec::<Value>::new());
    hub.shutdown_sync();
}

#[test]
fn a_rejected_save_keeps_the_value_and_returning_clients_get_the_current_snapshot() {
    let project = Project::new("rejected");
    let hub = project.hub();
    let mut first = Client::connect(&hub);
    let added = first.call(&hub, "watch/add", &json!({ "expr": "App.Cart.total" }));
    let accepted_at = added["watch"]["valueRevision"].clone();

    project.write(
        "src/App/Calc.fl",
        "module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x ++ \"a\"\n",
    );
    let rejected = first.wait_for(|s| s["watches"][0]["status"] == "kept");
    assert_eq!(first_value(&rejected), "42");
    assert_eq!(rejected["watches"][0]["valueRevision"], accepted_at);
    assert!(
        rejected["rejected"]["message"]
            .as_str()
            .is_some_and(|m| !m.is_empty()),
        "{rejected}"
    );
    assert!(
        !rejected["rejected"]["diagnostics"]
            .as_array()
            .is_none_or(Vec::is_empty),
        "{rejected}"
    );

    // the watches belong to the session: they outlive the connection
    hub.unregister_client(first.id);
    let mut returning = Client::connect(&hub);
    let current = returning.call(&hub, "watch/list", &json!({}));
    assert_eq!(current, rejected);

    project.write("src/App/Calc.fl", &calc(5));
    let repaired = returning.wait_for(|s| first_value(s) == "105");
    assert_eq!(repaired["watches"][0]["status"], "current");
    assert_eq!(repaired.get("rejected"), None, "{repaired}");
    let mut late = Client::connect(&hub);
    assert_eq!(late.call(&hub, "watch/list", &json!({})), repaired);
    let seen = seqs(&returning.changes());
    assert!(seen.windows(2).all(|w| w[0] < w[1]), "{seen:?}");
    hub.shutdown_sync();
}

#[test]
fn refusals_carry_diagnostics_inside_the_expression_and_restart_clears_the_watches() {
    let project = Project::new("refusals");
    let hub = project.hub();
    let mut client = Client::connect(&hub);

    let expr = "1 + \"a\"";
    let refused = client.call(&hub, "watch/add", &json!({ "expr": expr }));
    assert_eq!(refused["ok"], false, "{refused}");
    let diagnostic = &refused["diagnostics"][0];
    assert!(
        diagnostic["code"]
            .as_str()
            .is_some_and(|c| c.starts_with("FLICK-")),
        "{refused}"
    );
    let range = &diagnostic["range"];
    assert_eq!(range["start"]["line"], 0, "{refused}");
    let width = expr.encode_utf16().count() as u64;
    assert!(
        range["end"]["character"]
            .as_u64()
            .is_some_and(|end| end <= width),
        "{refused}"
    );
    assert_eq!(
        client.call(&hub, "watch/list", &json!({}))["watches"],
        json!([])
    );

    let added = client.call(&hub, "watch/add", &json!({ "expr": "6 * 7" }));
    let id = added["watch"]["id"].clone();
    let removed = client.call(&hub, "watch/remove", &json!({ "id": id }));
    assert_eq!((&removed["ok"], &removed["removed"]), (&json!(true), &id));
    assert!(removed["seq"].as_u64() > added["seq"].as_u64());
    let missing = client.call(&hub, "watch/remove", &json!({ "id": 99 }));
    assert_eq!(missing["ok"], false);
    let no_expr = client.call(&hub, "watch/add", &json!({}));
    assert_eq!(no_expr["error"]["code"], -32602, "{no_expr}");

    client.call(&hub, "watch/add", &json!({ "expr": "6 * 7" }));
    client.call(&hub, "restart", &json!({}));
    let cleared = client.wait_for(|s| {
        s["watches"] == json!([]) && s["seq"].as_u64() > removed["seq"].as_u64().map(|seq| seq + 1)
    });
    assert_eq!(client.call(&hub, "watch/list", &json!({})), cleared);
    hub.shutdown_sync();
}
