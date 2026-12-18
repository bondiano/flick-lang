//! CLI acceptance test for `checkBuffer` over `flick repl --listen stdio`
//! (`#1528`): an unsaved project buffer is checked against the accepted
//! revision, and nothing in the session, the VM or on disk changes.

use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::process::{ChildStdout, Command, Stdio};
use std::{fs, process};

use serde_json::{Value, json};

use super::listen::{recv_response_for, unique_tmp, write_rpc};

const CALC: &str = "\
module App.Calc exposing (price)

/// Цена: the price.
price : Int -> Int
let price x = x * 2
";

const CART: &str = "\
module App.Cart exposing (total)

import App.Calc

total : Int
let total = App.Calc.price 21
";

pub(super) struct Repl {
    stdin: process::ChildStdin,
    pub(super) stdout: BufReader<ChildStdout>,
    next_id: u64,
}

impl Repl {
    /// A project with `std` and the given sources under `src/`, and a
    /// session serving it over `--listen stdio`.
    pub(super) fn start(tag: &str, sources: &[(&str, &str)]) -> (PathBuf, process::Child, Self) {
        let dir = unique_tmp(tag);
        let std_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
        let manifest = format!(
            "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n\n\
             [dependencies]\nstd = {{ path = '{}' }}\n",
            std_dir.display()
        );
        fs::create_dir_all(dir.join("src")).expect("mkdir src");
        fs::write(dir.join("flick.toml"), manifest).expect("write flick.toml");
        for (path, text) in sources {
            let path = dir.join("src").join(path);
            fs::create_dir_all(path.parent().expect("a parent")).expect("mkdir");
            fs::write(path, text).expect("write a source");
        }
        let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args([
                "--project",
                &dir.display().to_string(),
                "repl",
                "--listen",
                "stdio",
            ])
            .env("PATH", "")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn flick repl --listen stdio");
        let repl = Self {
            stdin: child.stdin.take().expect("stdin"),
            stdout: BufReader::new(child.stdout.take().expect("stdout")),
            next_id: 0,
        };
        (dir, child, repl)
    }

    /// Shuts the session down and waits for a clean exit.
    pub(super) fn stop(mut self, mut child: process::Child) {
        let (resp, _) = self.call("shutdown", &json!({}));
        assert_eq!(resp["result"]["shutdown"], true);
        drop(self.stdin);
        let status = child.wait().expect("wait flick repl");
        assert!(status.success(), "{status:?}");
    }

    pub(super) fn send(&mut self, method: &str, params: &Value) -> u64 {
        self.next_id += 1;
        let msg = json!({"jsonrpc": "2.0", "id": self.next_id, "method": method, "params": params});
        write_rpc(&mut self.stdin, &msg);
        self.next_id
    }

    /// The response to `method` with the notifications sent before it.
    pub(super) fn call(&mut self, method: &str, params: &Value) -> (Value, Vec<Value>) {
        let id = self.send(method, params);
        recv_response_for(&mut self.stdout, id)
    }

    pub(super) fn eval(&mut self, text: &str) -> String {
        let (resp, _) = self.call("eval", &json!({ "text": text }));
        resp["result"]["display"]
            .as_str()
            .unwrap_or_default()
            .to_owned()
    }

    pub(super) fn history_len(&mut self) -> usize {
        let (resp, _) = self.call("history", &json!({}));
        resp["result"]["entries"].as_array().map_or(0, Vec::len)
    }
}

fn range(start: (u64, u64), end: (u64, u64)) -> Value {
    json!({
        "start": { "line": start.0, "character": start.1 },
        "end": { "line": end.0, "character": end.1 },
    })
}

#[test]
#[allow(clippy::too_many_lines)]
fn check_buffer_reports_versioned_diagnostics_without_running_or_committing() {
    let (dir, child, mut repl) = Repl::start(
        "check-buffer",
        &[("App/Calc.fl", CALC), ("App/Cart.fl", CART)],
    );
    let calc_path = dir.join("src/App/Calc.fl");
    let cart_path = dir.join("src/App/Cart.fl");
    let calc = calc_path.display().to_string();
    let cart = cart_path.display().to_string();

    // `describe` advertises the check next to the methods it leaves alone.
    let (resp, _) = repl.call("describe", &json!({}));
    assert_eq!(resp["result"]["protocol"], "flick-repl/0.1", "{resp}");
    assert_eq!(
        resp["result"]["capabilities"]["checkBuffer"], true,
        "{resp}"
    );
    assert_eq!(resp["result"]["capabilities"]["evalBuffer"], true, "{resp}");

    assert_eq!(repl.eval("App.Calc.price 10"), "20 : Int");
    let history = repl.history_len();

    let mut check = |file: &str, version: i64, text: &str| {
        let (resp, notes) = repl.call(
            "checkBuffer",
            &json!({ "file": file, "version": version, "text": text }),
        );
        // a check runs nothing and tells no other client anything
        assert_eq!(notes, Vec::<Value>::new(), "{resp}");
        let result = resp["result"].clone();
        assert_eq!(result["version"], version, "{resp}");
        assert_eq!(result["revision"], 1, "{resp}");
        assert_eq!(result["file"], file, "{resp}");
        result
    };

    // An erroneous body: the range counts the Cyrillic literal in UTF-16
    // units (6), not in bytes (10).
    let broken = CALC.replace("x * 2", "x * \"цена\"");
    let result = check(&calc, 1, &broken);
    assert_eq!(result["ok"], false, "{result}");
    let diags = result["diagnostics"].as_array().expect("diagnostics");
    assert_eq!(diags.len(), 1, "{result}");
    assert_eq!(diags[0]["file"], calc.as_str());
    assert_eq!(diags[0]["severity"], "error");
    assert_eq!(diags[0]["range"], range((4, 18), (4, 24)), "{result}");
    assert_eq!(
        (diags[0]["line"].clone(), diags[0]["column"].clone()),
        (json!(5), json!(19))
    );

    // Repaired in memory only: the diagnostics clear.
    let result = check(&calc, 2, &CALC.replace("x * 2", "x * 5"));
    assert_eq!(result["ok"], true, "{result}");
    assert_eq!(result["diagnostics"], json!([]), "{result}");

    // The buffer's imports resolve against the project.
    let result = check(&cart, 1, &CART.replace("price 21", "price \"двадцать\""));
    assert_eq!(result["ok"], false, "{result}");
    assert_eq!(result["diagnostics"][0]["file"], cart.as_str());
    let at = range((5, 27), (5, 37));
    assert_eq!(result["diagnostics"][0]["range"], at, "{result}");

    // An edit that breaks a dependent module names that module's file.
    let retyped = CALC
        .replace("Int -> Int", "String -> Int")
        .replace("x = x * 2", "_ = 0");
    let result = check(&calc, 3, &retyped);
    assert_eq!(result["ok"], false, "{result}");
    assert_eq!(result["diagnostics"].as_array().map(Vec::len), Some(1));
    assert_eq!(result["diagnostics"][0]["file"], cart.as_str(), "{result}");
    let at = range((5, 27), (5, 29));
    assert_eq!(result["diagnostics"][0]["range"], at, "{result}");

    // An effectful operation in the buffer is checked, never run.
    let effectful = CALC.replace("(price)", "(price, boom)\n\nimport Console")
        + "\nlet boom = task { Console.log \"boom\" }\n";
    let result = check(&calc, 4, &effectful);
    assert_eq!(result["ok"], true, "{result}");

    // Two versions in flight: each reply names its version, so a client
    // keeps the newest and drops the older one.
    let older = repl.send(
        "checkBuffer",
        &json!({ "file": calc, "version": 5, "text": broken }),
    );
    let newer = repl.send(
        "checkBuffer",
        &json!({ "file": calc, "version": 6, "text": CALC }),
    );
    let (older, _) = recv_response_for(&mut repl.stdout, older);
    let (newer, _) = recv_response_for(&mut repl.stdout, newer);
    let latest = [&older["result"], &newer["result"]]
        .into_iter()
        .max_by_key(|r| r["version"].as_i64())
        .expect("two replies");
    assert_eq!(latest["version"], 6);
    assert_eq!(latest["diagnostics"], json!([]), "{latest}");
    assert_eq!(older["result"]["ok"], false, "{older}");

    // No check changed the files, the history, `it` or the live definitions.
    assert_eq!(fs::read_to_string(&calc_path).expect("read Calc.fl"), CALC);
    assert_eq!(fs::read_to_string(&cart_path).expect("read Cart.fl"), CART);
    assert_eq!(repl.history_len(), history);
    assert_eq!(repl.eval("it"), "20 : Int");
    assert_eq!(repl.eval("App.Calc.price 10"), "20 : Int");

    // `evalBuffer` still runs what it is sent.
    let (resp, notes) = repl.call(
        "evalBuffer",
        &json!({ "text": "import Console\nConsole.log \"boom\"\n" }),
    );
    assert_eq!(resp["result"]["ok"], true, "{resp}");
    assert_eq!(resp["result"]["evaluated"], 2, "{resp}");
    assert!(
        notes
            .iter()
            .any(|n| n["method"] == "output" && n["params"]["text"] == "boom\n"),
        "{notes:?}"
    );

    let (resp, _) = repl.call("checkBuffer", &json!({ "file": calc, "text": CALC }));
    assert_eq!(resp["error"]["code"], -32602, "{resp}");

    repl.stop(child);
    let _ = fs::remove_dir_all(&dir);
}
