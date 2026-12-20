//! Adapter-only built-in bindings on `rt` without `@flick-lang/effect-ts`:
//! loading any built-in module never runs an adapter stub at import time,
//! `FileSystem.node` and an HTTP server without a `package.json` build and run
//! on `rt`, and reachable uses of remaining adapter-only bindings (such as
//! `ByteSize.json`) are still rejected with `FLICK-P064`.

use std::collections::BTreeSet;
use std::fs;
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

use super::common::{APP, flick_in, project};

const HTTP_SERVER_MAIN: &str = r#"module App.Main exposing (main)

import Http.Router
import Http.Server
import Http.ServerRequest exposing (ServerRequest)
import Http.ServerResponse exposing (ServerResponse)
import Http.Body
import Host
import Http.ServerError
import Http.Method
import Platform
import Deferred
import App

ping : ServerRequest ->{; Http.Body.HttpBodyError} ServerResponse
let ping _ = Http.ServerResponse.text "pong" Http.ServerResponse.defaults

main : Unit ->{State, Host.Console, Async; AppError} Unit
let main () =
  provide Http.Server.layer_services {
    try
      scope s {
        app :
          ServerRequest ->{; Http.Body.HttpBodyError, Http.ServerError.HttpServerError}
          ServerResponse
        let app =
          Http.Router.router Http.Router.config [
            Http.Router.route (Some Http.Method.GET) "/ping" ping,
          ]
        let server =
          Http.Server.serve { host = "127.0.0.1"; port = 0; gracefulShutdownTimeout = None } app
        Platform.stdout_line
          ("listening on " ++ Http.Server.format_address (Http.Server.address server))
        Deferred.await_ (Deferred.make ())
      }
    with
    | Http.ServerError.ServeError _ -> App.fail "cannot listen"
  }
"#;

#[test]
fn rt_rejects_adapter_only_without_adapter_and_builds_fs_and_http_without_package_json() {
    let uses_adapter_only = "module App.Main exposing (main)\nimport ByteSize\nmain : Unit ->{} Unit\nlet main () = ignore ByteSize.json\n";
    let rejected = project(
        "adapter_stubs/adapter_only_rejected",
        &[("flick.toml", APP), ("src/App/Main.fl", uses_adapter_only)],
    );
    for profile in ["debug", "release"] {
        let out = flick_in(&rejected, &["build", "--offline", "--profile", profile]);
        assert_eq!(out.status.code(), Some(1), "{profile}: {out:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("FLICK-P064")
                && stderr.contains("`ByteSize.json` (from package `std`)"),
            "{profile}: {stderr}"
        );
        assert!(!rejected.join("dist/flick-main.js").exists());
    }

    let uses_fs_node = "module App.Main exposing (main)\n\nimport FileSystem\nmain : Unit ->{} Unit\nlet main () = ignore FileSystem.node\n";
    let fs_app = project(
        "adapter_stubs/filesystem_node_rt",
        &[("flick.toml", APP), ("src/App/Main.fl", uses_fs_node)],
    );
    for profile in ["debug", "release"] {
        let out = flick_in(&fs_app, &["build", "--offline", "--profile", profile]);
        assert_eq!(out.status.code(), Some(0), "{profile}: {out:?}");
    }

    let http_app = project(
        "adapter_stubs/http_without_package_json_build",
        &[("flick.toml", APP), ("src/App/Main.fl", HTTP_SERVER_MAIN)],
    );
    let built = flick_in(&http_app, &["build", "--offline"]);
    assert_eq!(built.status.code(), Some(0), "{built:?}");
    let main_js = fs::read_to_string(http_app.join("dist/App/Main.js")).expect("App/Main.js");
    assert!(
        !main_js.contains("@flick-lang/effect-ts"),
        "HTTP server must not import the Effect adapter:\n{main_js}"
    );
}

#[test]
#[ignore = "needs Node and pnpm install"]
fn every_adapter_only_builtin_module_loads_on_rt_without_adapter() {
    let app = project(
        "adapter_stubs/load_all_adapter_only",
        &[
            ("flick.toml", APP),
            (
                "src/App/Main.fl",
                "module App.Main exposing (main)\nmain : Unit ->{} Unit\nlet main () = ()\n",
            ),
        ],
    );
    let built = flick_in(&app, &["build", "--offline", "--declarations"]);
    assert_eq!(built.status.code(), Some(0), "{built:?}");

    let adapter_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../runtime/adapter_only");
    let modules: BTreeSet<String> = fs::read_dir(&adapter_dir)
        .expect("runtime/adapter_only directory")
        .flatten()
        .flat_map(|entry| {
            fs::read_to_string(entry.path())
                .expect("adapter_only list")
                .lines()
                .filter_map(|line| line.rsplit_once('.').map(|(m, _)| m.to_owned()))
                .collect::<Vec<_>>()
        })
        .collect();
    assert!(!modules.is_empty());

    let mut urls = Vec::with_capacity(modules.len());
    for module in &modules {
        let rel = format!("dist/_flick/{}.js", module.replace('.', "/"));
        let path = app.join(&rel);
        assert!(path.is_file(), "expected emitted builtin module {rel}");
        urls.push(path.to_string_lossy().into_owned());
    }
    let bs_path = app
        .join("dist/_flick/ByteSize.js")
        .to_string_lossy()
        .into_owned();
    let list_json = serde_json::to_string(&urls).expect("serialize module paths");
    let bs_json = serde_json::to_string(&bs_path).expect("serialize ByteSize path");
    let script = format!(
        r#"import {{ pathToFileURL }} from "node:url";
const paths = {list_json};
for (const p of paths) {{
  await import(pathToFileURL(p).href);
}}
const bsMod = await import(pathToFileURL({bs_json}).href);
let threw = "";
try {{
  void bsMod.json.decode;
}} catch (err) {{
  threw = String(err?.message ?? err);
}}
if (!threw.includes("@flick-lang/effect-ts")) {{
  throw new Error("expected adapter error on first use of ByteSize.json, got: " + threw);
}}
process.stdout.write("loaded:" + paths.length);
"#
    );
    let run = Command::new("node")
        .args(["--input-type=module", "--eval", &script])
        .current_dir(&app)
        .output()
        .expect("node runs");
    assert!(
        run.status.success(),
        "failed loading adapter_only modules on rt:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr),
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        format!("loaded:{}", modules.len())
    );
}

#[test]
#[ignore = "needs Node and pnpm install"]
fn http_server_without_package_json_starts_and_serves_a_response() {
    let app = project(
        "adapter_stubs/http_without_package_json_run",
        &[("flick.toml", APP), ("src/App/Main.fl", HTTP_SERVER_MAIN)],
    );
    assert!(!app.join("package.json").exists());
    let built = flick_in(&app, &["build", "--offline", "--profile", "release"]);
    assert_eq!(built.status.code(), Some(0), "{built:?}");

    let mut child = Command::new("node")
        .arg(app.join("dist/flick-main.js"))
        .current_dir(&app)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn node server");
    let stdout = child.stdout.take().expect("server stdout");
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        for line in BufReader::new(stdout).lines().map_while(Result::ok) {
            if tx.send(line).is_err() {
                break;
            }
        }
    });

    let listening = loop {
        match rx.recv_timeout(Duration::from_secs(15)) {
            Ok(line) if line.starts_with("listening on http://") => break line,
            Ok(_) => {}
            Err(_) => {
                let _ = child.kill();
                let out = child.wait_with_output().expect("wait server");
                panic!(
                    "HTTP server did not start:\nstderr: {}",
                    String::from_utf8_lossy(&out.stderr)
                );
            }
        }
    };
    let url = format!(
        "{}/ping",
        listening
            .strip_prefix("listening on ")
            .expect("listening prefix")
            .trim()
    );
    let fetch_script = format!(
        "const res = await fetch({url:?}); process.stdout.write(res.status + ':' + await res.text());"
    );
    let response = Command::new("node")
        .args(["--input-type=module", "--eval", &fetch_script])
        .output()
        .expect("node fetch");
    let _ = child.kill();
    let _ = child.wait();
    assert!(
        response.status.success(),
        "fetch failed: {}",
        String::from_utf8_lossy(&response.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&response.stdout), "200:pong");
}
