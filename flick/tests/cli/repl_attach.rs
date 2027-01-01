//! End-to-end CLI integration tests for `flick run --target vm --attach` and
//! `flick repl --attach` (`#995`).

#[path = "repl_attach/control.rs"]
mod control;
#[path = "repl_attach/harness.rs"]
mod harness;

use std::fs;
#[cfg(unix)]
use std::io::Write as _;
#[cfg(unix)]
use std::net::TcpStream;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
use std::path::Path;
use std::process::Command;
#[cfg(unix)]
use std::process::Stdio;
#[cfg(unix)]
use std::thread;
use std::time::Duration;

use harness::{RunningServer, stderr_str, stdout_str};
#[cfg(unix)]
use harness::{ShortTempDir, http_get_keepalive, link_repo_node_modules};

use crate::common::{APP, project};

#[cfg(unix)]
const HTTP_ATTACH_MAIN: &str = r#"module App.Main exposing (main, greeting, handle)

import Http.Server
import Http.ServerRequest exposing (ServerRequest)
import Http.ServerResponse exposing (ServerResponse)
import Host
import Platform
import Effect
import Http.ServerError
import App

greeting : String
let greeting = "hello"

handle : ServerRequest ->{} ServerResponse
let handle req =
  Http.ServerResponse.text
    ("v1:" ++ greeting ++ ":" ++ Http.ServerRequest.url req)
    Http.ServerResponse.defaults

main : Unit ->{Host.Console, Async; AppError} Unit
let main () =
  provide Http.Server.layer_services {
    try
      scope {
        let server =
          Http.Server.serve
            { host = "127.0.0.1"; port = 0; gracefulShutdownTimeout = None }
            handle
        Platform.stdout_line
          ("READY " ++ Http.Server.format_address (Http.Server.address server))
        Effect.never ()
      }
    with
    | Http.ServerError.ServeError _ -> App.fail "cannot listen"
  }
"#;

#[cfg(unix)]
#[test]
#[ignore = "needs Node and the installed runtime"]
fn http_server_attach_inspects_globals_hotswaps_keepalive_handler_and_bounds_loops() {
    let dir = project(
        "repl_attach_http_keepalive",
        &[("flick.toml", APP), ("src/App/Main.fl", HTTP_ATTACH_MAIN)],
    );
    link_repo_node_modules(&dir);
    let xdg_guard = ShortTempDir::new("http");
    let xdg = xdg_guard.path();

    let mut server = RunningServer::spawn(&dir, xdg, &["run", "--target", "vm", "--attach"]);
    let listen_log = server.wait_for_stderr_substr(
        "[flick-attach] listening on unix://",
        Duration::from_secs(180),
    );
    let sock_path = listen_log
        .split("unix://")
        .nth(1)
        .expect("unix socket path in stderr")
        .trim()
        .to_owned();

    let mode = fs::symlink_metadata(&sock_path)
        .expect("socket metadata")
        .permissions()
        .mode()
        & 0o777;
    assert_eq!(mode, 0o600, "default Unix attach socket must be 0600");

    let ready = server.wait_for_stdout_prefix("READY http://127.0.0.1:", Duration::from_secs(180));
    let http_addr = ready
        .strip_prefix("READY http://")
        .expect("http addr")
        .trim();

    // Open ONE persistent HTTP/1.1 keep-alive connection before attaching.
    let mut keepalive_conn = TcpStream::connect(http_addr).expect("connect HTTP server");
    keepalive_conn
        .set_read_timeout(Some(Duration::from_secs(10)))
        .expect("set HTTP timeout");
    let (status1, body1) = http_get_keepalive(&mut keepalive_conn, "/before");
    assert!(status1.contains("200"), "expected 200 OK, got `{status1}`");
    assert_eq!(body1, "v1:hello:/before");

    assert_http_attach_inspect(&dir, xdg, &mut server, &mut keepalive_conn);
    assert_http_attach_fuel_and_sigint(&dir, xdg, &sock_path, &mut server, &mut keepalive_conn);
    assert_http_attach_hotswap(&dir, xdg, &sock_path, &mut server, &mut keepalive_conn);

    server.stop();
}

#[cfg(unix)]
fn assert_http_attach_inspect(
    dir: &Path,
    xdg: &Path,
    server: &mut RunningServer,
    keepalive_conn: &mut TcpStream,
) {
    let inspect_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--attach",
            "--eval",
            ":t greeting",
            "--eval",
            ":t handle",
            "--eval",
            "greeting",
            "--eval",
            ":browse",
        ])
        .current_dir(dir)
        .env("XDG_RUNTIME_DIR", xdg)
        .env("NO_COLOR", "1")
        .output()
        .expect("run flick repl --attach inspect");
    assert!(
        inspect_out.status.success(),
        "inspect failed:\nstdout={}\nstderr={}",
        stdout_str(&inspect_out),
        stderr_str(&inspect_out)
    );
    let inspect_stdout = stdout_str(&inspect_out);
    assert!(
        inspect_stdout.contains("String"),
        "expected `:t greeting` -> String, got:\n{inspect_stdout}"
    );
    assert!(
        inspect_stdout.contains("ServerRequest") && inspect_stdout.contains("ServerResponse"),
        "expected `:t handle` signature, got:\n{inspect_stdout}"
    );
    assert!(
        inspect_stdout.contains("\"hello\" : String"),
        "expected printed global `\"hello\" : String`, got:\n{inspect_stdout}"
    );
    assert!(
        inspect_stdout.contains("App.Main"),
        "expected `:browse` to list `App.Main`, got:\n{inspect_stdout}"
    );
    assert!(
        server.child.try_wait().expect("try_wait").is_none(),
        "server died after inspect:\n{}",
        server.stderr_snapshot()
    );
    let (status_warm, body_warm) = http_get_keepalive(keepalive_conn, "/after-inspect");
    assert!(status_warm.contains("200"));
    assert_eq!(body_warm, "v1:hello:/after-inspect");
}

#[cfg(unix)]
fn assert_http_attach_fuel_and_sigint(
    dir: &Path,
    xdg: &Path,
    sock_path: &str,
    server: &mut RunningServer,
    keepalive_conn: &mut TcpStream,
) {
    let loop_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--attach",
            sock_path,
            "--eval",
            "spin : Int -> Int\nlet spin n = spin (n + 1)",
            "--eval",
            "spin 0",
        ])
        .current_dir(dir)
        .env("XDG_RUNTIME_DIR", xdg)
        .env("NO_COLOR", "1")
        .output()
        .expect("run infinite loop over attach");
    assert!(
        !loop_out.status.success(),
        "infinite loop must fail at fuel limit"
    );
    assert!(
        stderr_str(&loop_out).contains("fuel"),
        "expected fuel limit diagnostic, got:\n{}",
        stderr_str(&loop_out)
    );
    assert!(
        server.child.try_wait().expect("try_wait").is_none(),
        "server died after fuel limit:\n{}",
        server.stderr_snapshot()
    );
    let (status_after_loop, body_after_loop) = http_get_keepalive(keepalive_conn, "/after-fuel");
    assert!(status_after_loop.contains("200"));
    assert_eq!(body_after_loop, "v1:hello:/after-fuel");

    let mut repl_child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--attach", sock_path])
        .current_dir(dir)
        .env("XDG_RUNTIME_DIR", xdg)
        .env("NO_COLOR", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn piped attach repl");
    {
        let stdin = repl_child.stdin.as_mut().expect("repl stdin");
        writeln!(
            stdin,
            "hang : Int -> Int\nlet hang n = hang (n + 1)\n\nhang 0"
        )
        .expect("write hang phrase");
        stdin.flush().expect("flush hang phrase");
    }
    thread::sleep(Duration::from_millis(80));
    let _ = Command::new("kill")
        .args(["-INT", &repl_child.id().to_string()])
        .status();
    drop(repl_child.stdin.take());
    let _ = repl_child.wait_with_output().expect("wait attach repl");
    assert!(
        server.child.try_wait().expect("try_wait").is_none(),
        "server died after client SIGINT:\n{}",
        server.stderr_snapshot()
    );
    let (status_after_sigint, body_after_sigint) =
        http_get_keepalive(keepalive_conn, "/after-sigint");
    assert!(status_after_sigint.contains("200"));
    assert_eq!(body_after_sigint, "v1:hello:/after-sigint");
}

#[cfg(unix)]
fn assert_http_attach_hotswap(
    dir: &Path,
    xdg: &Path,
    sock_path: &str,
    server: &mut RunningServer,
    keepalive_conn: &mut TcpStream,
) {
    let redef_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--attach",
            sock_path,
            "--eval",
            ":redef let handle req = Http.ServerResponse.text (\"v2:swapped:\" ++ Http.ServerRequest.url req) Http.ServerResponse.defaults",
        ])
        .current_dir(dir)
        .env("XDG_RUNTIME_DIR", xdg)
        .env("NO_COLOR", "1")
        .output()
        .expect("run :redef over attach");
    assert!(
        redef_out.status.success(),
        ":redef failed:\nstdout={}\nstderr={}",
        stdout_str(&redef_out),
        stderr_str(&redef_out)
    );
    assert!(
        stdout_str(&redef_out).contains("redefined handle"),
        "expected redefine summary, got:\n{}",
        stdout_str(&redef_out)
    );
    assert!(
        server.child.try_wait().expect("try_wait").is_none(),
        "server died after :redef:\n{}",
        server.stderr_snapshot()
    );

    let (status2, body2) = http_get_keepalive(keepalive_conn, "/after-swap");
    assert!(status2.contains("200"), "expected 200 OK, got `{status2}`");
    assert_eq!(body2, "v2:swapped:/after-swap");

    let server_logs = server.stderr_snapshot();
    assert!(
        server_logs.contains("[flick-attach] hot swap committed: App.Main.handle"),
        "expected hot-swap log on server stderr:\n{server_logs}"
    );
    assert!(
        !server_logs.contains("v2:swapped:") && !server_logs.contains("\"hello\""),
        "server logs MUST NOT contain runtime values:\n{server_logs}"
    );
}

// Keep a timer pending until the harness stops the server after the last client.
const TCP_ATTACH_MAIN: &str = r#"module App.Main exposing (greeting, main)

import Host
import Effect
import Duration

greeting : String
let greeting = "hello"

keep_alive : Unit ->{Async, Host.Clock} Unit
let keep_alive () =
  Effect.sleep (Result.with_default Duration.zero (Duration.millis 1000))
  keep_alive ()

main : Unit ->{Host.Console, Async, Host.Clock} Unit
let main () =
  Host.Console.stdout_line "READY_TCP_ATTACH"
  keep_alive ()
"#;

#[test]
fn tcp_attach_requires_token_refuses_unauthenticated_and_logs_without_secrets() {
    let dir = project(
        "repl_attach_tcp_auth",
        &[("flick.toml", APP), ("src/App/Main.fl", TCP_ATTACH_MAIN)],
    );
    let server_xdg = dir.join("server-xdg");
    let empty_xdg = dir.join("empty-xdg");
    fs::create_dir_all(&server_xdg).expect("server xdg");
    fs::create_dir_all(&empty_xdg).expect("empty xdg");
    let token_file = dir.join("attach.token");

    let mut server = RunningServer::spawn(
        &dir,
        &server_xdg,
        &[
            "--offline",
            "run",
            "--target",
            "vm",
            "--attach",
            "tcp://127.0.0.1:0",
            "--attach-token-file",
            token_file.to_str().expect("utf8 path"),
        ],
    );

    let listen_line = server.wait_for_stderr_substr(
        "[flick-attach] listening on tcp://127.0.0.1:",
        Duration::from_secs(180),
    );
    let tcp_addr = listen_line
        .split("listening on ")
        .nth(1)
        .and_then(|s| s.split(" (token file:").next())
        .expect("tcp:// addr")
        .trim()
        .to_owned();
    let _ = server.wait_for_stdout_prefix("READY_TCP_ATTACH", Duration::from_secs(180));

    #[cfg(unix)]
    {
        let mode = fs::metadata(&token_file)
            .expect("token metadata")
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode, 0o600, "TCP token file must be owner-only 0600");
    }

    let real_token = fs::read_to_string(&token_file)
        .expect("read token")
        .trim()
        .to_owned();
    assert_eq!(real_token.len(), 64);

    assert_tcp_auth_cases(&dir, &empty_xdg, &tcp_addr, &token_file, &mut server);

    let logs = format!("{}\n{}", server.stdout_snapshot(), server.stderr_snapshot());
    assert!(
        !logs.contains(&real_token),
        "server logs MUST NOT contain server authentication token:\n{logs}"
    );

    server.stop();
}

fn assert_tcp_auth_cases(
    dir: &Path,
    empty_xdg: &Path,
    tcp_addr: &str,
    token_file: &Path,
    server: &mut RunningServer,
) {
    let no_token_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--attach", tcp_addr, "--eval", "greeting"])
        .current_dir(dir)
        .env("XDG_RUNTIME_DIR", empty_xdg)
        .env_remove("FLICK_ATTACH_TOKEN")
        .output()
        .expect("run without token");
    assert!(!no_token_out.status.success());

    let wrong_token = "1111222233334444555566667777888899990000aaaabbbbccccddddeeeeffff";
    let wrong_token_file = dir.join("wrong.token");
    fs::write(&wrong_token_file, wrong_token).expect("write wrong token");
    let wrong_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--attach",
            tcp_addr,
            "--attach-token-file",
            wrong_token_file.to_str().expect("utf8"),
            "--eval",
            "greeting",
        ])
        .current_dir(dir)
        .env("XDG_RUNTIME_DIR", empty_xdg)
        .output()
        .expect("run with wrong token");
    assert!(!wrong_out.status.success());
    assert!(
        stderr_str(&wrong_out).contains("authentication refused"),
        "expected refusal message, got:\n{}",
        stderr_str(&wrong_out)
    );
    let _ = server.wait_for_stderr_substr("connection refused", Duration::from_secs(5));
    assert!(
        !server.stderr_snapshot().contains(wrong_token),
        "server logs MUST NOT contain supplied token"
    );

    let ok_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--attach",
            tcp_addr,
            "--attach-token-file",
            token_file.to_str().expect("utf8"),
            "--eval",
            "greeting",
        ])
        .current_dir(dir)
        .env("XDG_RUNTIME_DIR", empty_xdg)
        .env("NO_COLOR", "1")
        .output()
        .expect("run with valid token");
    assert!(
        ok_out.status.success(),
        "authenticated TCP attach failed:\nstdout={}\nstderr={}",
        stdout_str(&ok_out),
        stderr_str(&ok_out)
    );
    assert!(stdout_str(&ok_out).contains("\"hello\" : String"));
}

#[test]
fn without_attach_flag_no_socket_is_opened_in_debug_or_release() {
    let main_src = r#"module App.Main exposing (main)

import Host
import Effect
import Duration

main : Unit ->{Host.Console, Async, Host.Clock} Unit
let main () =
  Host.Console.stdout_line "RUNNING_NO_ATTACH"
  Effect.sleep (Result.with_default Duration.zero (Duration.millis 300))
  Host.Console.stdout_line "DONE_NO_ATTACH"
"#;
    let dir = project(
        "vm_no_attach_socket_check",
        &[("flick.toml", APP), ("src/App/Main.fl", main_src)],
    );

    for profile in ["debug", "release"] {
        let xdg = dir.join(format!("xdg-{profile}"));
        fs::create_dir_all(&xdg).expect("create xdg");

        let mut server = RunningServer::spawn(
            &dir,
            &xdg,
            &["--offline", "run", "--target", "vm", "--profile", profile],
        );
        let _ = server.wait_for_stdout_prefix("RUNNING_NO_ATTACH", Duration::from_secs(180));

        #[cfg(target_os = "linux")]
        {
            let fd_dir = format!("/proc/{}/fd", server.child.id());
            if let Ok(entries) = fs::read_dir(&fd_dir) {
                for entry in entries.flatten() {
                    if let Ok(target) = fs::read_link(entry.path()) {
                        let text = target.to_string_lossy();
                        assert!(
                            !text.starts_with("socket:"),
                            "profile `{profile}` opened an unexpected socket FD `{text}` without `--attach`"
                        );
                    }
                }
            }
        }

        let _ = server.wait_for_stdout_prefix("DONE_NO_ATTACH", Duration::from_secs(60));
        let status = server.child.wait().expect("wait child");
        assert!(status.success(), "profile `{profile}` failed");

        let flick_rt = xdg.join("flick");
        if flick_rt.exists() {
            let entries: Vec<_> = fs::read_dir(&flick_rt)
                .expect("read flick runtime dir")
                .collect();
            assert!(
                entries.is_empty(),
                "expected zero socket/token files without `--attach` ({profile}), found {entries:?}"
            );
        }
        assert!(
            !server.stderr_snapshot().contains("[flick-attach]"),
            "unexpected attach diagnostic without `--attach` ({profile}):\n{}",
            server.stderr_snapshot()
        );
    }
}
