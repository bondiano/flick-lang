//! End-to-end CLI integration test for `flick repl --connect` streaming, Zed tasks,
//! and SIGINT forwarding (`#1024`).

#[cfg(unix)]
#[test]
#[allow(clippy::too_many_lines)]
fn repl_connect_streams_broadcasts_runs_zed_tasks_and_survives_sigint() {
    use std::fs;
    use std::io::{BufRead, BufReader, Read as _, Write};
    use std::os::unix::net::UnixStream;
    use std::path::PathBuf;
    use std::process::{Child, Command, Stdio};
    use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
    use std::thread;
    use std::time::{Duration, Instant};

    use rustix::process::{Pid, Signal, kill_process};
    use serde_json::json;

    use super::listen::{recv_response_for, unique_tmp, write_rpc};

    struct ZedTestGuard {
        sock_path: PathBuf,
        dirs: Vec<PathBuf>,
        children: Vec<Child>,
    }

    impl Drop for ZedTestGuard {
        fn drop(&mut self) {
            for child in &mut self.children {
                let _ = child.kill();
                let _ = child.wait();
            }
            if let Ok(mut stream) = UnixStream::connect(&self.sock_path) {
                let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                let _ = stream.set_write_timeout(Some(Duration::from_secs(2)));
                let body = json!({"jsonrpc": "2.0", "id": 9999, "method": "shutdown"}).to_string();
                let _ = write!(stream, "Content-Length: {}\r\n\r\n{body}", body.len());
                let _ = stream.flush();
                let mut sink = [0u8; 256];
                while matches!(stream.read(&mut sink), Ok(n) if n > 0) {}
            }
            for dir in &self.dirs {
                let _ = fs::remove_dir_all(dir);
            }
        }
    }

    let tmp_dir = unique_tmp("zed-proj");
    let cache_dir = unique_tmp("zed-cache");
    let sock_path = cache_dir.join("zed-test.sock");
    let mut guard = ZedTestGuard {
        sock_path: sock_path.clone(),
        dirs: vec![tmp_dir.clone(), cache_dir.clone()],
        children: Vec::new(),
    };
    let src_dir = tmp_dir.join("src").join("App");
    fs::create_dir_all(&src_dir).expect("mkdir src/App");
    fs::create_dir_all(&cache_dir).expect("mkdir cache");
    fs::write(
        tmp_dir.join("flick.toml"),
        "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n",
    )
    .expect("write flick.toml");

    let main_fl = src_dir.join("Main.fl");
    // 1-based line numbers:
    // 1: module App.Main exposing (..)
    // 2: (blank)
    // 3: /// Computes double.
    // 4: double : Int -> Int
    // 5: let double x =
    // 6:   x + x
    // 7: (blank)
    // 8: double 21
    // 9: 1 + "oops"
    // 10: loop : Unit -> Unit
    // 11: let rec loop () = loop ()
    // 12: loop ()
    let main_text = "\
module App.Main exposing (..)

/// Computes double.
double : Int -> Int
let double x =
  x + x

double 21
1 + \"oops\"
loop : Unit -> Unit
let rec loop () = loop ()
loop ()
";
    fs::write(&main_fl, main_text).expect("write Main.fl");

    let mixed_fl = src_dir.join("Mixed.fl");
    fs::write(
        &mixed_fl,
        "module App.Mixed exposing (..)\n\nlet base = 100\nbase + 23\n",
    )
    .expect("write Mixed.fl");

    let sock_arg = sock_path.to_str().expect("utf8 sock").to_owned();

    // 1. Open the Zed REPL terminal with `--connect <sock> --start` (auto-starts the server!).
    let mut term = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            tmp_dir.to_str().expect("utf8 root"),
            "repl",
            "--connect",
            &sock_arg,
            "--start",
        ])
        .current_dir(&tmp_dir)
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl --connect --start");

    let mut term_stdin = term.stdin.take().expect("term stdin");
    let term_stdout = term.stdout.take().expect("term stdout");
    let term_stderr = term.stderr.take().expect("term stderr");
    let term_raw_pid = term.id();
    guard.children.push(term);

    // Collect terminal stdout and stderr concurrently on background reader threads.
    let (out_tx, out_rx) = mpsc::channel::<String>();
    let out_reader = thread::spawn(move || {
        let mut reader = BufReader::new(term_stdout);
        let mut all = String::new();
        let mut line = String::new();
        while reader.read_line(&mut line).unwrap_or(0) > 0 {
            let _ = out_tx.send(line.clone());
            all.push_str(&line);
            line.clear();
        }
        all
    });
    let (err_tx, err_rx) = mpsc::channel::<String>();
    let err_reader = thread::spawn(move || {
        let mut reader = BufReader::new(term_stderr);
        let mut all = String::new();
        let mut line = String::new();
        while reader.read_line(&mut line).unwrap_or(0) > 0 {
            let _ = err_tx.send(line.clone());
            all.push_str(&line);
            line.clear();
        }
        all
    });

    // Wait for the connected banner on terminal stderr.
    let connected_line = err_rx
        .recv_timeout(Duration::from_secs(90))
        .expect("expected connected banner on terminal stderr");
    assert!(
        connected_line.contains("[vm] connected"),
        "unexpected banner: {connected_line}"
    );

    // Helper to wait for a matching line on a channel.
    let wait_for = |rx: &Receiver<String>, needle: &str| -> String {
        let mut seen = Vec::new();
        let deadline = Instant::now() + Duration::from_secs(90);
        while Instant::now() < deadline {
            match rx.recv_timeout(Duration::from_millis(200)) {
                Ok(line) => {
                    let matched = line.contains(needle);
                    seen.push(line);
                    if matched {
                        return seen.join("");
                    }
                }
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => break,
            }
        }
        panic!("timed out waiting for `{needle}`; saw:\n{}", seen.join(""));
    };

    // 2. `--status` reports backend & protocol.
    let status_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            tmp_dir.to_str().expect("utf8 root"),
            "repl",
            "--connect",
            &sock_arg,
            "--status",
        ])
        .current_dir(&tmp_dir)
        .env("PATH", "")
        .output()
        .expect("run --status");
    assert!(status_out.status.success());
    let status_stdout = String::from_utf8_lossy(&status_out.stdout);
    assert!(
        status_stdout.contains("backend: vm") && status_stdout.contains("flick-repl/0.1"),
        "unexpected --status output: {status_stdout}"
    );

    // 3. Zed task: Send Phrase on line 5 (`double : Int -> Int\nlet double x =\n  x + x`).
    let send_let = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            tmp_dir.to_str().expect("utf8 root"),
            "repl",
            "--connect",
            &sock_arg,
            "--file",
            main_fl.to_str().expect("utf8 file"),
            "--line",
            "5",
        ])
        .current_dir(&tmp_dir)
        .env("PATH", "")
        .output()
        .expect("send phrase let");
    assert!(
        send_let.status.success(),
        "send let failed: {}",
        String::from_utf8_lossy(&send_let.stderr)
    );

    // 4. Zed task: Send Phrase on line 8 (`double 21`) -> terminal prints `=> 42 : Int`.
    let send_expr = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            tmp_dir.to_str().expect("utf8 root"),
            "repl",
            "--connect",
            &sock_arg,
            "--file",
            main_fl.to_str().expect("utf8 file"),
            "--line",
            "8",
        ])
        .current_dir(&tmp_dir)
        .env("PATH", "")
        .output()
        .expect("send phrase expr");
    assert!(send_expr.status.success());
    assert_eq!(
        String::from_utf8_lossy(&send_expr.stdout).trim(),
        "42 : Int"
    );
    wait_for(&out_rx, "=> 42 : Int");

    // 5. Zed task: Send Phrase on line 9 (`1 + "oops"`) -> terminal receives `Main.fl:9:...` diagnostic.
    let send_err = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            tmp_dir.to_str().expect("utf8 root"),
            "repl",
            "--connect",
            &sock_arg,
            "--file",
            main_fl.to_str().expect("utf8 file"),
            "--line",
            "9",
        ])
        .current_dir(&tmp_dir)
        .env("PATH", "")
        .output()
        .expect("send phrase err");
    assert!(!send_err.status.success());
    let err_stderr = String::from_utf8_lossy(&send_err.stderr);
    assert!(
        err_stderr.contains("Main.fl:9:"),
        "expected file:9 diagnostic, got: {err_stderr}"
    );
    wait_for(&err_rx, "Main.fl:9:");

    // 6. Zed task: Send File (`--eval-file`) on file with both `let` AND bare expression!
    let eval_file_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            tmp_dir.to_str().expect("utf8 root"),
            "repl",
            "--connect",
            &sock_arg,
            "--eval-file",
            mixed_fl.to_str().expect("utf8 mixed"),
        ])
        .current_dir(&tmp_dir)
        .env("PATH", "")
        .output()
        .expect("run --eval-file");
    assert!(
        eval_file_out.status.success(),
        "--eval-file failed: {}",
        String::from_utf8_lossy(&eval_file_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&eval_file_out.stdout).trim(),
        "123 : Int"
    );
    wait_for(&out_rx, "=> 123 : Int");

    // 7. Define `loop ()`, start `loop ()` via task, then stop it with `--interrupt` task!
    let def_loop = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            tmp_dir.to_str().expect("utf8 root"),
            "repl",
            "--connect",
            &sock_arg,
            "--file",
            main_fl.to_str().expect("utf8 file"),
            "--line",
            "11",
        ])
        .current_dir(&tmp_dir)
        .env("PATH", "")
        .output()
        .expect("define loop");
    assert!(def_loop.status.success());

    // Drain queued stderr messages so we observe the fresh `[vm] busy`.
    while err_rx.try_recv().is_ok() {}

    let loop_child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            tmp_dir.to_str().expect("utf8 root"),
            "repl",
            "--connect",
            &sock_arg,
            "--file",
            main_fl.to_str().expect("utf8 file"),
            "--line",
            "12",
        ])
        .current_dir(&tmp_dir)
        .env("PATH", "")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn loop ()");

    wait_for(&err_rx, "[vm] busy");
    thread::sleep(Duration::from_millis(25));

    let int_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            tmp_dir.to_str().expect("utf8 root"),
            "repl",
            "--connect",
            &sock_arg,
            "--interrupt",
        ])
        .current_dir(&tmp_dir)
        .env("PATH", "")
        .output()
        .expect("run --interrupt");
    assert!(int_out.status.success());

    let loop_res = loop_child.wait_with_output().expect("wait loop child");
    assert!(!loop_res.status.success());
    assert!(
        String::from_utf8_lossy(&loop_res.stderr).contains("interrupted"),
        "expected interrupted error: {}",
        String::from_utf8_lossy(&loop_res.stderr)
    );
    wait_for(&err_rx, "[vm] interrupted");

    // 8. Interactive `--connect` terminal runs `loop ()`, receives SIGINT (Ctrl-C):
    // must interrupt `loop ()` WITHOUT killing the terminal, then evaluate `base + 1`.
    while err_rx.try_recv().is_ok() {}
    writeln!(term_stdin, "loop ()").expect("write loop () to terminal");
    term_stdin.flush().expect("flush terminal stdin");
    wait_for(&err_rx, "[vm] busy");
    thread::sleep(Duration::from_millis(25));

    let term_pid = Pid::from_raw(i32::try_from(term_raw_pid).expect("pid")).expect("nonzero pid");
    kill_process(term_pid, Signal::INT).expect("send SIGINT to connected terminal");
    wait_for(&err_rx, "[vm] interrupted");

    // Terminal is still alive and evaluates a follow-up phrase!
    writeln!(term_stdin, "base + 1").expect("write follow-up expr");
    term_stdin.flush().expect("flush follow-up");
    wait_for(&out_rx, "=> 101 : Int");

    // 9. Zed task: `--restart` restores declarations and broadcasts `[vm] restarted`.
    let restart_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            tmp_dir.to_str().expect("utf8 root"),
            "repl",
            "--connect",
            &sock_arg,
            "--restart",
        ])
        .current_dir(&tmp_dir)
        .env("PATH", "")
        .output()
        .expect("run --restart");
    assert!(
        restart_out.status.success(),
        "--restart failed: {}",
        String::from_utf8_lossy(&restart_out.stderr)
    );
    wait_for(&err_rx, "[vm] restarted");

    let after_restart = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            tmp_dir.to_str().expect("utf8 root"),
            "repl",
            "--connect",
            &sock_arg,
            "--eval",
            "double 21",
        ])
        .current_dir(&tmp_dir)
        .env("PATH", "")
        .output()
        .expect("eval after restart");
    assert!(after_restart.status.success());
    assert_eq!(
        String::from_utf8_lossy(&after_restart.stdout).trim(),
        "42 : Int"
    );
    wait_for(&out_rx, "=> 42 : Int");

    // 10. Close terminal cleanly and shut down the auto-started background server.
    drop(term_stdin);
    let mut term = guard.children.pop().expect("tracked term child");
    let term_status = term.wait().expect("wait terminal");
    assert!(
        term_status.success(),
        "terminal should exit cleanly on EOF, got {term_status:?}"
    );
    let _ = out_reader.join().expect("join out reader");
    let _ = err_reader.join().expect("join err reader");

    let mut admin_w = UnixStream::connect(&sock_path).expect("connect admin socket");
    let mut admin_r = BufReader::new(admin_w.try_clone().expect("clone admin"));
    write_rpc(
        &mut admin_w,
        &json!({"jsonrpc": "2.0", "id": 99, "method": "shutdown"}),
    );
    let (shut_resp, _) = recv_response_for(&mut admin_r, 99);
    assert_eq!(shut_resp["result"]["shutdown"].as_bool(), Some(true));
    // Wait briefly until background server removes socket.
    let mut sink = [0u8; 16];
    let _ = admin_r.read(&mut sink);
    drop(guard);
}

#[cfg(unix)]
#[test]
fn repl_connect_start_fails_fast_with_child_stderr_when_server_exits() {
    use std::fs;
    use std::process::Command;
    use std::time::{Duration, Instant};

    use super::listen::unique_tmp;

    let tmp_dir = unique_tmp("autostart-fail");
    fs::create_dir_all(&tmp_dir).expect("mkdir tmp");
    let sock_path = tmp_dir.join("missing.sock");

    let start = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--connect",
            sock_path.to_str().expect("utf8 sock"),
            "--start",
            "--target",
            "bogus_target",
            "--status",
        ])
        .env("PATH", "")
        .output()
        .expect("run flick repl --connect --start --target bogus_target");
    let elapsed = start.elapsed();

    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "expected failure for bogus target, got success"
    );
    assert!(
        elapsed < Duration::from_secs(15),
        "auto-start failure should return immediately instead of polling 60s (took {elapsed:?}):\n{stderr}"
    );
    assert!(
        stderr.contains("bogus_target"),
        "expected child stderr mentioning bogus_target, got:\n{stderr}"
    );
    let _ = fs::remove_dir_all(&tmp_dir);
}

#[cfg(unix)]
#[test]
fn repl_connect_start_status_succeeds_and_leaves_server_running() {
    use std::fs;
    use std::io::{BufReader, Read as _, Write as _};
    use std::os::unix::net::UnixStream;
    use std::path::PathBuf;
    use std::process::Command;
    use std::time::Duration;

    use serde_json::json;

    use super::listen::{recv_response_for, unique_tmp, write_rpc};

    struct CleanupGuard {
        sock_path: PathBuf,
        tmp_dir: PathBuf,
    }

    impl Drop for CleanupGuard {
        fn drop(&mut self) {
            if let Ok(mut stream) = UnixStream::connect(&self.sock_path) {
                let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                let _ = stream.set_write_timeout(Some(Duration::from_secs(2)));
                let body = json!({"jsonrpc": "2.0", "id": 9999, "method": "shutdown"}).to_string();
                let _ = write!(stream, "Content-Length: {}\r\n\r\n{body}", body.len());
                let _ = stream.flush();
                let mut sink = [0u8; 64];
                while matches!(stream.read(&mut sink), Ok(n) if n > 0) {}
            }
            let _ = fs::remove_dir_all(&self.tmp_dir);
        }
    }

    let tmp_dir = unique_tmp("autostart-ok");
    fs::create_dir_all(&tmp_dir).expect("mkdir tmp");
    let sock_path = tmp_dir.join("ok.sock");
    let sock_arg = sock_path.to_str().expect("utf8 sock").to_owned();
    let _guard = CleanupGuard {
        sock_path: sock_path.clone(),
        tmp_dir: tmp_dir.clone(),
    };

    let status_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--connect", &sock_arg, "--start", "--status"])
        .env("PATH", "")
        .output()
        .expect("run flick repl --connect --start --status");
    assert!(
        status_out.status.success(),
        "--connect --start --status failed: {}",
        String::from_utf8_lossy(&status_out.stderr)
    );
    let status_stdout = String::from_utf8_lossy(&status_out.stdout);
    assert!(
        status_stdout.contains("backend: vm"),
        "expected backend: vm in status output:\n{status_stdout}"
    );

    // Follow-up eval WITHOUT `--start` proves the auto-started server stayed running detached.
    let eval_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--connect", &sock_arg, "--eval", "1 + 2"])
        .env("PATH", "")
        .output()
        .expect("run follow-up eval");
    assert!(
        eval_out.status.success(),
        "follow-up --eval failed: {}",
        String::from_utf8_lossy(&eval_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&eval_out.stdout).trim(), "3 : Int");

    // Clean shutdown.
    let mut admin_w = UnixStream::connect(&sock_path).expect("connect admin");
    let mut admin_r = BufReader::new(admin_w.try_clone().expect("clone admin"));
    write_rpc(
        &mut admin_w,
        &json!({"jsonrpc": "2.0", "id": 1, "method": "shutdown"}),
    );
    let (shut_resp, _) = recv_response_for(&mut admin_r, 1);
    assert_eq!(shut_resp["result"]["shutdown"].as_bool(), Some(true));
    let mut sink = [0u8; 16];
    let _ = admin_r.read(&mut sink);
}

#[cfg(unix)]
#[test]
#[allow(clippy::too_many_lines)]
fn repl_connect_eval_and_stream_support_colon_commands() {
    use std::fs;
    use std::io::{Read as _, Write as _};
    use std::os::unix::net::UnixStream;
    use std::path::PathBuf;
    use std::process::{Command, Stdio};
    use std::time::Duration;

    use serde_json::json;

    use super::listen::unique_tmp;

    struct CleanupGuard {
        sock_path: PathBuf,
        tmp_dir: PathBuf,
    }

    impl Drop for CleanupGuard {
        fn drop(&mut self) {
            if let Ok(mut stream) = UnixStream::connect(&self.sock_path) {
                let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                let _ = stream.set_write_timeout(Some(Duration::from_secs(2)));
                let body = json!({"jsonrpc": "2.0", "id": 9999, "method": "shutdown"}).to_string();
                let _ = write!(stream, "Content-Length: {}\r\n\r\n{body}", body.len());
                let _ = stream.flush();
                let mut sink = [0u8; 64];
                while matches!(stream.read(&mut sink), Ok(n) if n > 0) {}
            }
            let _ = fs::remove_dir_all(&self.tmp_dir);
        }
    }

    let tmp_dir = unique_tmp("connect-colon");
    fs::create_dir_all(&tmp_dir).expect("mkdir tmp");
    let sock_path = tmp_dir.join("colon.sock");
    let sock_arg = sock_path.to_str().expect("utf8 sock").to_owned();
    let _guard = CleanupGuard {
        sock_path,
        tmp_dir: tmp_dir.clone(),
    };

    let run_eval = |args: &[&str]| {
        let mut full = vec!["repl", "--connect", &sock_arg];
        full.extend_from_slice(args);
        Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(&full)
            .env("PATH", "")
            .output()
            .expect("run flick repl --connect")
    };

    // Auto-start server and define a binding.
    let init = run_eval(&["--start", "--eval", "let answer = 41"]);
    assert!(
        init.status.success(),
        "init failed: {}",
        String::from_utf8_lossy(&init.stderr)
    );

    // :ls and :env list visible scope.
    for cmd in [":ls", ":env"] {
        let out = run_eval(&["--eval", cmd]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{cmd} failed: {stderr}");
        assert!(stdout.contains("answer"), "{cmd} missing answer:\n{stdout}");
    }

    // :help / :h / :? print REPL help.
    for cmd in [":help", ":h", ":?"] {
        let out = run_eval(&["--eval", cmd]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success(),
            "{cmd} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            stdout.contains(":ls") && stdout.contains(":backend"),
            "{cmd} missing help text:\n{stdout}"
        );
    }

    // Bare :backend prints backend list; :backend vm switches cleanly.
    let backends = run_eval(&["--eval", ":backend"]);
    assert!(
        backends.status.success(),
        "bare :backend failed: {}",
        String::from_utf8_lossy(&backends.stderr)
    );
    assert!(
        String::from_utf8_lossy(&backends.stdout).contains("vm"),
        "expected vm in :backend output:\n{}",
        String::from_utf8_lossy(&backends.stdout)
    );

    let switch_vm = run_eval(&["--eval", ":backend vm"]);
    assert!(
        switch_vm.status.success(),
        ":backend vm failed: {}",
        String::from_utf8_lossy(&switch_vm.stderr)
    );

    // :redef updates live binding cleanly.
    let redef = run_eval(&["--eval", ":redef let answer = 99", "--eval", "answer + 1"]);
    assert!(
        redef.status.success(),
        ":redef failed: {}",
        String::from_utf8_lossy(&redef.stderr)
    );
    assert!(
        String::from_utf8_lossy(&redef.stdout).contains("100 : Int"),
        "expected 100 : Int after :redef:\n{}",
        String::from_utf8_lossy(&redef.stdout)
    );

    // :jobs and :reload do not hit the Flick parser.
    let jobs = run_eval(&["--eval", ":jobs"]);
    assert!(
        jobs.status.success(),
        ":jobs failed: {}",
        String::from_utf8_lossy(&jobs.stderr)
    );
    assert!(
        String::from_utf8_lossy(&jobs.stdout).contains("no background jobs"),
        "unexpected :jobs output:\n{}",
        String::from_utf8_lossy(&jobs.stdout)
    );

    let reload = run_eval(&["--eval", ":reload"]);
    let reload_stderr = String::from_utf8_lossy(&reload.stderr);
    assert!(
        !reload_stderr.contains("expected an expression, found ':'"),
        ":reload sent ':' to Flick parser:\n{reload_stderr}"
    );

    // Local-only commands report a clear error instead of hitting the Flick parser.
    let tui = run_eval(&["--eval", ":tui"]);
    assert!(!tui.status.success(), ":tui should fail over --connect");
    let tui_stderr = String::from_utf8_lossy(&tui.stderr);
    assert!(
        tui_stderr.contains("local interactive terminal"),
        "unexpected :tui error:\n{tui_stderr}"
    );
    assert!(
        !tui_stderr.contains("expected an expression, found ':'"),
        ":tui hit Flick parser:\n{tui_stderr}"
    );

    for prefix in ["1 + \"bad\"\n", "let broken =\n  1 + \"bad\"\n\n"] {
        let input = format!("{prefix}answer + 24\n");
        for keep_going in [false, true] {
            let mut args = vec!["--connect", sock_arg.as_str()];
            if keep_going {
                args.push("--keep-going");
            }
            let result = super::run_repl_piped_args(&args, &input);
            assert_eq!(result.status.code(), Some(1), "{input} {result:?}");
            assert_eq!(
                super::stdout(&result).contains("123 : Int"),
                keep_going,
                "{result:?}"
            );
        }
    }

    // Interactive stream also supports :ls, :help, bare :backend, :jobs.
    let mut stream = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--connect", &sock_arg])
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn stream");
    {
        let mut stdin = stream.stdin.take().expect("stdin");
        writeln!(stdin, ":ls\n:help\n:backend\n:jobs\n:quit").expect("write stream commands");
    }
    let stream_out = stream.wait_with_output().expect("wait stream");
    let stream_stdout = String::from_utf8_lossy(&stream_out.stdout);
    let stream_stderr = String::from_utf8_lossy(&stream_out.stderr);
    assert!(
        stream_out.status.success(),
        "interactive stream failed:\nstdout:\n{stream_stdout}\nstderr:\n{stream_stderr}"
    );
    assert!(
        stream_stdout.contains("answer")
            && stream_stdout.contains(":backend")
            && stream_stdout.contains("vm")
            && stream_stdout.contains("no background jobs"),
        "stream missing expected command outputs:\n{stream_stdout}"
    );
}
