//! End-to-end CLI verification of every step in the HTTP hot-reload handbook
//! guide (`docs/src/content/docs/handbook/hot-reload-http.md`) against
//! `examples/http-hot-reload`.

#[cfg(unix)]
mod helpers;

#[cfg(unix)]
use std::fs;
#[cfg(unix)]
use std::net::TcpStream;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
#[cfg(unix)]
use std::path::Path;
#[cfg(unix)]
use std::time::Duration;

use crate::common::{example, flick_in};
#[cfg(unix)]
use helpers::{LiveProcess, TempDirGuard, http_keepalive};

#[test]
fn the_http_hot_reload_example_checks_and_is_formatted() {
    let dir = example("http-hot-reload", "examples/http-hot-reload-check");
    let check = flick_in(&dir, &["check", "--warnings-as-errors"]);
    assert!(
        check.status.success(),
        "flick check failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );
    let fmt = flick_in(&dir, &["fmt", "--check"]);
    assert!(
        fmt.status.success(),
        "flick fmt --check failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&fmt.stdout),
        String::from_utf8_lossy(&fmt.stderr)
    );
}

#[cfg(unix)]
#[test]
fn http_hot_reload_guide_walkthrough_end_to_end() {
    let dir = example("http-hot-reload", "examples/http-hot-reload-guide");
    let tmp = TempDirGuard::new("guide");
    let sock_path = tmp.path().join("server.sock");
    let sock_str = sock_path.to_string_lossy().into_owned();
    let image_path = tmp.path().join("server-state.fvm");
    let image_str = image_path.to_string_lossy().into_owned();

    // Step 1: Start `examples/http-hot-reload` with `--target vm --attach <sock>` on an ephemeral port.
    let mut server = LiveProcess::spawn(
        &dir,
        &["run", "--target", "vm", "--attach", &sock_str],
        &[("PORT", "0")],
        false,
    );
    let listen_log = server.wait_stderr_since(
        0,
        "[flick-attach] listening on unix://",
        Duration::from_secs(60),
    );
    assert!(
        listen_log.contains(&sock_str),
        "unexpected attach log: {listen_log}"
    );
    let mode = fs::symlink_metadata(&sock_path)
        .expect("socket metadata")
        .permissions()
        .mode()
        & 0o777;
    assert_eq!(mode, 0o600, "Unix attach socket must be 0600");

    let ready_lines =
        server.wait_stdout_since(0, "listening on http://127.0.0.1:", Duration::from_secs(60));
    let ready = ready_lines
        .lines()
        .find(|l| l.starts_with("listening on http://127.0.0.1:"))
        .expect("ready line");
    let http_addr = ready
        .strip_prefix("listening on http://")
        .expect("http addr")
        .trim()
        .to_owned();

    let mut conn = TcpStream::connect(&http_addr).expect("connect HTTP server");
    conn.set_read_timeout(Some(Duration::from_secs(10)))
        .expect("set read timeout");
    let (st0, ct0, body0) = http_keepalive(&mut conn, "GET", "/stats");
    assert!(st0.contains("200"), "GET /stats v1 -> {st0}");
    assert_eq!(ct0, "application/json");
    assert_eq!(body0, r#"{"visits":0,"version":"v1"}"#);

    // Steps 2–5a over ONE persistent attached REPL session and ONE persistent HTTP keep-alive socket.
    let srv_err_mark = server.stderr_len();
    let mut repl = LiveProcess::spawn(
        &dir,
        &["repl", "--attach", &sock_str, "--keep-going"],
        &[],
        true,
    );
    let _ = server.wait_stderr_since(
        srv_err_mark,
        "[flick-attach] client connected",
        Duration::from_secs(60),
    );

    verify_step2_inspect(&mut repl);
    verify_step3_hotswap(&mut repl, &mut conn);
    verify_step4_migrate(&mut repl, &mut conn);
    verify_step5_save_image(&mut repl, &image_path, &image_str);

    let server_stderr = server.stderr_snapshot();
    assert!(
        server_stderr.contains("[flick-attach] hot swap committed: App.Main.handle"),
        "expected hot-swap log on server stderr:\n{server_stderr}"
    );
    assert!(
        !server_stderr.contains("\"warm\""),
        "attach server logs must never leak runtime values:\n{server_stderr}"
    );

    drop(conn);
    server.stop_gracefully();

    verify_step5_warm_restarts(tmp.path(), &image_str);
}

#[cfg(unix)]
fn verify_step2_inspect(repl: &mut LiveProcess) {
    let mark = repl.stdout_len();
    repl.send_line(":t initial_state");
    repl.send_line(":t handle");
    repl.send_line("initial_state");
    repl.send_line(":browse");
    let out = repl.wait_stdout_since(mark, "Globals in App.Main:", Duration::from_secs(30));
    assert!(
        out.contains("{ visits : Int }"),
        "missing `:t initial_state`:\n{out}"
    );
    assert!(
        out.contains("ServerRequest ->{State} ServerResponse"),
        "missing `:t handle`:\n{out}"
    );
    assert!(
        out.contains("{ visits = 0 } : { visits : Int }"),
        "missing live `initial_state` value:\n{out}"
    );
}

#[cfg(unix)]
fn verify_step3_hotswap(repl: &mut LiveProcess, conn: &mut TcpStream) {
    let mark = repl.stdout_len();
    repl.send_line("import Ref");
    repl.send_line("let! state = Ref.make initial_state");
    let _ = repl.wait_stdout_since(mark, "state = ref { visits = 0 }", Duration::from_secs(30));
    repl.send_line(":t state");
    repl.send_line("Ref.get state");
    let _ = repl.wait_stdout_since(
        mark,
        "{ visits = 0 } : { visits : Int }",
        Duration::from_secs(30),
    );
    repl.send_line("format_v2 : State -> String");
    repl.send_line(
        "let format_v2 s = \"{\\\"visits\\\":\" ++ show s.visits ++ \",\\\"version\\\":\\\"v2\\\"}\"",
    );
    repl.send_line("import Http.Method");
    repl.send_line(
        ":redef handle : Http.ServerRequest.ServerRequest ->{Prelude.State} Http.ServerResponse.ServerResponse",
    );
    repl.send_line("let handle request = match (Http.ServerRequest.method request, Http.ServerRequest.url request) with | (Http.Method.GET, \"/health\") -> json_ok \"{\\\"status\\\":\\\"ok\\\"}\" | (Http.Method.POST, \"/visit\") -> json_ok (format_v2 (Ref.update_and_get state ({ ..._1; visits = _1.visits + 1 }))) | (Http.Method.GET, \"/stats\") -> json_ok (format_v2 (Ref.get state)) | _ -> json_not_found ()");
    let _ = repl.wait_stdout_since(mark, "redefined handle", Duration::from_secs(30));

    let (st1, _, body1) = http_keepalive(conn, "GET", "/stats");
    assert!(st1.contains("200"), "GET /stats v2 -> {st1}");
    assert_eq!(body1, r#"{"visits":0,"version":"v2"}"#);

    let (st2, _, body2) = http_keepalive(conn, "POST", "/visit");
    assert!(st2.contains("200"), "POST /visit #1 -> {st2}");
    assert_eq!(body2, r#"{"visits":1,"version":"v2"}"#);

    let (st3, _, body3) = http_keepalive(conn, "POST", "/visit");
    assert!(st3.contains("200"), "POST /visit #2 -> {st3}");
    assert_eq!(body3, r#"{"visits":2,"version":"v2"}"#);

    let (st4, _, body4) = http_keepalive(conn, "GET", "/health");
    assert!(st4.contains("200"), "GET /health -> {st4}");
    assert_eq!(body4, r#"{"status":"ok"}"#);
}

#[cfg(unix)]
fn verify_step4_migrate(repl: &mut LiveProcess, conn: &mut TcpStream) {
    let err_mark = repl.stderr_len();
    repl.send_line(":redef handle : Int -> Int");
    repl.send_line("let handle n = n + 1");
    let _ = repl.wait_stderr_since(err_mark, "refused", Duration::from_secs(30));

    let err_mark = repl.stderr_len();
    repl.send_line(":redef type alias State = { visits : Int; label : String } with fun _ -> todo");
    let _ = repl.wait_stderr_since(err_mark, "rolled back", Duration::from_secs(30));

    let (_, _, body_intact) = http_keepalive(conn, "GET", "/stats");
    assert_eq!(body_intact, r#"{"visits":2,"version":"v2"}"#);

    let mark = repl.stdout_len();
    repl.send_line(":redef type alias State = { visits : Int; label : String } with ({ visits = _.visits; label = \"warm\" })");
    let _ = repl.wait_stdout_since(
        mark,
        "redefined type State (1 cell migrated)",
        Duration::from_secs(30),
    );
    repl.send_line("Ref.get state");
    let _ = repl.wait_stdout_since(mark, "label = \"warm\"", Duration::from_secs(30));
    repl.send_line("format_v3 : State -> String");
    repl.send_line("let format_v3 s = \"{\\\"visits\\\":\" ++ show s.visits ++ \",\\\"label\\\":\\\"\" ++ s.label ++ \"\\\",\\\"version\\\":\\\"v3\\\"}\"");
    repl.send_line(
        ":redef handle : Http.ServerRequest.ServerRequest ->{Prelude.State} Http.ServerResponse.ServerResponse",
    );
    repl.send_line("let handle request = match (Http.ServerRequest.method request, Http.ServerRequest.url request) with | (Http.Method.GET, \"/health\") -> json_ok \"{\\\"status\\\":\\\"ok\\\"}\" | (Http.Method.POST, \"/visit\") -> json_ok (format_v3 (Ref.update_and_get state ({ ..._1; visits = _1.visits + 1 }))) | (Http.Method.GET, \"/stats\") -> json_ok (format_v3 (Ref.get state)) | _ -> json_not_found ()");
    let _ = repl.wait_stdout_since(mark, "redefined handle", Duration::from_secs(30));

    let (st5, _, body5) = http_keepalive(conn, "GET", "/stats");
    assert!(st5.contains("200"), "GET /stats v3 -> {st5}");
    assert_eq!(body5, r#"{"visits":2,"label":"warm","version":"v3"}"#);

    let (st6, _, body6) = http_keepalive(conn, "POST", "/visit");
    assert!(st6.contains("200"), "POST /visit v3 -> {st6}");
    assert_eq!(body6, r#"{"visits":3,"label":"warm","version":"v3"}"#);
}

#[cfg(unix)]
fn verify_step5_save_image(repl: &mut LiveProcess, image_path: &Path, image_str: &str) {
    let mark = repl.stdout_len();
    repl.send_line(&format!(":image save {image_str}"));
    let out = repl.wait_stdout_since(mark, "saved VM image to", Duration::from_secs(30));
    assert!(
        out.contains("initialized globals") && out.contains("Http.Server.listener"),
        "expected initialized globals + skipped Http.Server.listener notice, got:\n{out}"
    );
    repl.send_line(":quit");
    repl.finish_stdin();
    let image_bytes = fs::read(image_path).expect("read saved server-state.fvm");
    assert!(image_bytes.starts_with(b"FLKM"), "expected FLKM header");
}

#[cfg(unix)]
fn verify_step5_warm_restarts(work_dir: &Path, image_str: &str) {
    let tier_args: [&[&str]; 3] = [
        &["run", "--target", "vm", image_str],
        &[
            "run",
            "--target",
            "vm",
            "--vm-tier",
            "engine",
            "--native",
            "off",
            image_str,
        ],
        &["run", "--target", "vm", "--vm-tier", "reference", image_str],
    ];
    for args in tier_args {
        let mut restarted = LiveProcess::spawn(work_dir, args, &[("PORT", "0")], false);
        let ready_out = restarted.wait_stdout_since(
            0,
            "listening on http://127.0.0.1:",
            Duration::from_secs(60),
        );
        let addr = ready_out
            .lines()
            .find(|l| l.starts_with("listening on http://127.0.0.1:"))
            .expect("restarted ready line")
            .strip_prefix("listening on http://")
            .expect("restarted http addr")
            .trim()
            .to_owned();

        let mut conn = TcpStream::connect(&addr).expect("connect restarted warm server");
        conn.set_read_timeout(Some(Duration::from_secs(10)))
            .expect("set read timeout");

        let (st_get, ct_get, body_get) = http_keepalive(&mut conn, "GET", "/stats");
        assert!(st_get.contains("200"), "{args:?} GET /stats -> {st_get}");
        assert_eq!(ct_get, "application/json");
        assert_eq!(
            body_get, r#"{"visits":3,"label":"warm","version":"v3"}"#,
            "{args:?} did not preserve migrated warm state"
        );

        let (st_post, _, body_post) = http_keepalive(&mut conn, "POST", "/visit");
        assert!(st_post.contains("200"), "{args:?} POST /visit -> {st_post}");
        assert_eq!(
            body_post, r#"{"visits":4,"label":"warm","version":"v3"}"#,
            "{args:?} mutated warm Ref cell unexpectedly"
        );

        let (st_health, _, body_health) = http_keepalive(&mut conn, "GET", "/health");
        assert!(
            st_health.contains("200"),
            "{args:?} GET /health -> {st_health}"
        );
        assert_eq!(body_health, r#"{"status":"ok"}"#);

        drop(conn);
        restarted.stop_gracefully();
    }
}
