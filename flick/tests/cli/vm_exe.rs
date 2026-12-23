//! CLI integration tests for standalone `flick-vm` image execution and
//! `flick build --target vm --exe` Quickbin executables.

#![cfg(feature = "vm")]

mod policy;

use std::io::{BufRead as _, BufReader, ErrorKind, Read as _, Write as _};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};
use std::{env, fs, thread};

use crate::common::{APP, project};

pub(super) fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

pub(super) fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

pub(super) fn exe_name(entry: &str) -> String {
    format!("flick-{entry}{}", env::consts::EXE_SUFFIX)
}

/// Ensures `flick-vm` is built beside `CARGO_BIN_EXE_flick` so sibling lookup works
/// both under `just` recipes and direct `cargo test -p flick --test cli` runs.
pub(super) fn ensure_flick_vm_bin() -> &'static Path {
    static VM_BIN: OnceLock<PathBuf> = OnceLock::new();
    VM_BIN.get_or_init(|| {
        let flick = Path::new(env!("CARGO_BIN_EXE_flick"));
        let bin_dir = flick.parent().expect("flick binary directory");
        let candidate = bin_dir.join(format!("flick-vm{}", env::consts::EXE_SUFFIX));
        // nextest runs each test in a separate process. A Cargo invocation
        // here would recompile the downloaded VM on every CI runner.
        if env::var("FLICK_TEST_PREBUILT_VM").as_deref() != Ok("1") {
            build_flick_vm(bin_dir);
        }
        assert!(
            candidate.is_file(),
            "expected flick-vm binary at {}",
            candidate.display()
        );
        candidate
    })
}

fn build_flick_vm(bin_dir: &Path) {
    let cargo = env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned());
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../Cargo.toml");
    let mut cmd = Command::new(cargo);
    cmd.args(["build", "--manifest-path"])
        .arg(&manifest)
        .args(["-p", "flick-vm", "--bin", "flick-vm"]);
    match bin_dir.file_name().and_then(|n| n.to_str()) {
        Some("release") => {
            cmd.arg("--release");
        }
        Some("e2e") => {
            cmd.args(["--profile", "e2e"]);
        }
        _ => {}
    }
    let status = cmd.status().expect("build flick-vm binary");
    assert!(status.success(), "cargo build -p flick-vm failed");
}

pub(super) fn flick_no_path(dir: &Path, args: &[&str]) -> Output {
    let _ = ensure_flick_vm_bin();
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("PATH", "")
        .env_remove("FLICK_VM_BIN")
        .env_remove("NO_COLOR")
        .output()
        .expect("run flick without PATH")
}

pub(super) fn run_clean_env(
    bin: &Path,
    cwd: &Path,
    args: &[&str],
    extra_env: &[(&str, &str)],
) -> Output {
    for attempt in 0..40 {
        let mut cmd = Command::new(bin);
        cmd.args(args).current_dir(cwd).env_clear().env("PATH", "");
        for &(k, v) in extra_env {
            cmd.env(k, v);
        }
        match cmd.output() {
            Ok(out) => return out,
            Err(err) if err.kind() == ErrorKind::ExecutableFileBusy && attempt < 39 => {
                thread::sleep(Duration::from_millis(5));
            }
            Err(err) => panic!("spawn {} failed: {err}", bin.display()),
        }
    }
    unreachable!("retry loop returns or panics")
}

pub(super) fn copy_dir_filtered(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("create target dir");
    for entry in fs::read_dir(from).expect("read source dir") {
        let entry = entry.expect("dir entry");
        let name = entry.file_name();
        if ["dist", ".flick", "node_modules"].contains(&name.to_string_lossy().as_ref()) {
            continue;
        }
        let dst = to.join(&name);
        if entry.file_type().expect("file type").is_dir() {
            copy_dir_filtered(&entry.path(), &dst);
        } else {
            fs::copy(entry.path(), dst).expect("copy file");
        }
    }
}

pub(super) fn empty_dir(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create empty dir");
    dir
}

pub(super) fn copy_executable(src: &Path, dst: &Path) {
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent).expect("create executable parent dir");
    }
    let tmp = dst.with_extension("staging");
    fs::copy(src, &tmp).expect("stage executable copy");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&tmp, fs::Permissions::from_mode(0o755)).expect("chmod 0755");
    }
    fs::rename(&tmp, dst).expect("publish executable copy");
}

pub(super) fn write_executable(dst: &Path, bytes: &[u8]) {
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent).expect("create executable parent dir");
    }
    let tmp = dst.with_extension("staging");
    fs::write(&tmp, bytes).expect("stage executable write");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&tmp, fs::Permissions::from_mode(0o755)).expect("chmod 0755");
    }
    fs::rename(&tmp, dst).expect("publish executable write");
}

fn verify_bootstrap_hello_exe(isolated: &Path) {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let bootstrap_hello = fs::read_to_string(repo.join("tests/run/bootstrap/hello.fl"))
        .expect("read bootstrap hello.fl");
    let expected_hello = fs::read_to_string(repo.join("tests/run/bootstrap/hello.stdout"))
        .expect("read bootstrap hello.stdout");

    let hello_dir = project("vm_exe_bootstrap_hello", &[("hello.fl", &bootstrap_hello)]);
    for profile in ["debug", "release"] {
        let out_sub = format!("out-{profile}");
        let build = flick_no_path(
            &hello_dir,
            &[
                "build",
                "--target",
                "vm",
                "--exe",
                "--profile",
                profile,
                "--out-dir",
                &out_sub,
                "hello.fl",
            ],
        );
        assert!(build.status.success(), "{profile}:\n{}", stderr(&build));
        let built_exe = hello_dir.join(&out_sub).join(exe_name("main"));
        let shipped = isolated.join(format!("hello-{profile}{}", env::consts::EXE_SUFFIX));
        copy_executable(&built_exe, &shipped);
        let run_out = run_clean_env(&shipped, isolated, &[], &[]);
        assert!(run_out.status.success(), "{profile}:\n{}", stderr(&run_out));
        assert_eq!(stdout(&run_out), expected_hello, "{profile}");
    }
}

#[test]
fn hello_standalone_exe_and_flick_vm_run_match_flick_run_with_empty_path() {
    let isolated = empty_dir("vm_exe_bootstrap_isolated");
    verify_bootstrap_hello_exe(&isolated);

    // Verify CLI arguments, environment variables, stderr, and non-zero exit code parity
    // across `flick run --target vm`, `flick-vm run app.fvm`, and `--exe`.
    let app_src = "\
module App.Main exposing (main)

import Host
import Platform
import App

main : Unit ->{Host.Console, Host.Arguments, Host.Environment; AppError} Unit
let main () =
  let args = Platform.args ()
  let greet = Option.with_default \"none\" (Platform.env \"GREETING\")
  Platform.stdout_line (greet ++ \":\" ++ show args)
  if List.any (== \"--fail\") args then
    App.fail \"requested failure\"
  else ()
";
    let app_dir = project(
        "vm_exe_args_env_parity",
        &[("flick.toml", APP), ("src/App/Main.fl", app_src)],
    );
    assert!(
        flick_no_path(&app_dir, &["build", "--target", "vm", "--out-dir", "img"])
            .status
            .success()
    );
    assert!(
        flick_no_path(
            &app_dir,
            &["build", "--target", "vm", "--exe", "--out-dir", "bin"]
        )
        .status
        .success()
    );

    let vm_bin = ensure_flick_vm_bin();
    let fvm_path = app_dir.join("img/main.fvm");
    let shipped_exe = isolated.join(exe_name("parity"));
    copy_executable(&app_dir.join("bin").join(exe_name("main")), &shipped_exe);

    let env_vars = [
        ("GREETING", "hi"),
        ("FLICK_STD_PATH", env!("FLICK_STD_PATH")),
    ];
    let flick_ok = run_clean_env(
        Path::new(env!("CARGO_BIN_EXE_flick")),
        &app_dir,
        &["run", "--target", "vm", "--", "one", "two"],
        &env_vars,
    );
    let vm_ok = run_clean_env(
        vm_bin,
        &isolated,
        &["run", &fvm_path.to_string_lossy(), "--", "one", "two"],
        &[("GREETING", "hi")],
    );
    let exe_ok = run_clean_env(
        &shipped_exe,
        &isolated,
        &["one", "two"],
        &[("GREETING", "hi")],
    );
    assert!(flick_ok.status.success(), "{}", stderr(&flick_ok));
    assert_eq!(stdout(&vm_ok), stdout(&flick_ok));
    assert_eq!(stdout(&exe_ok), stdout(&flick_ok));
    assert_eq!(stdout(&exe_ok), "hi:[\"one\", \"two\"]\n");

    let flick_fail = run_clean_env(
        Path::new(env!("CARGO_BIN_EXE_flick")),
        &app_dir,
        &["run", "--target", "vm", "--", "--fail"],
        &env_vars,
    );
    let vm_fail = run_clean_env(
        vm_bin,
        &isolated,
        &["run", &fvm_path.to_string_lossy(), "--", "--fail"],
        &[("GREETING", "hi")],
    );
    let exe_fail = run_clean_env(&shipped_exe, &isolated, &["--fail"], &[("GREETING", "hi")]);
    assert_eq!(flick_fail.status.code(), Some(1));
    assert_eq!(vm_fail.status.code(), flick_fail.status.code());
    assert_eq!(exe_fail.status.code(), flick_fail.status.code());
    assert!(
        stderr(&exe_fail).contains("requested failure"),
        "{}",
        stderr(&exe_fail)
    );
}

fn wait_for_listen_url(child: &mut Child) -> String {
    let stdout = child.stdout.take().expect("child stdout");
    let mut reader = BufReader::new(stdout);
    let mut line = String::new();
    let bytes = reader.read_line(&mut line).expect("read listening line");
    assert!(bytes > 0, "server exited before printing listening address");
    let trimmed = line.trim();
    let addr = trimmed
        .strip_prefix("listening on http://")
        .unwrap_or_else(|| panic!("unexpected server banner: {trimmed}"));
    addr.to_owned()
}

fn http_get_raw(host_port: &str, path: &str) -> (u16, String) {
    let deadline = Instant::now() + Duration::from_secs(5);
    let mut stream = loop {
        match TcpStream::connect(host_port) {
            Ok(s) => break s,
            Err(err) if Instant::now() < deadline => {
                let _ = err;
                thread::sleep(Duration::from_millis(10));
            }
            Err(err) => panic!("connect to {host_port} failed: {err}"),
        }
    };
    stream
        .set_read_timeout(Some(Duration::from_secs(5)))
        .expect("read timeout");
    write!(
        stream,
        "GET {path} HTTP/1.1\r\nHost: {host_port}\r\nConnection: close\r\n\r\n"
    )
    .expect("write HTTP GET");
    stream.flush().expect("flush HTTP GET");
    let mut raw = String::new();
    stream.read_to_string(&mut raw).expect("read HTTP response");
    let (head, body) = raw
        .split_once("\r\n\r\n")
        .unwrap_or_else(|| panic!("malformed HTTP response:\n{raw}"));
    let status_line = head.lines().next().expect("status line");
    let code: u16 = status_line
        .split_whitespace()
        .nth(1)
        .expect("HTTP status code")
        .parse()
        .expect("numeric status code");
    (code, body.to_owned())
}

#[test]
fn load_json_standalone_exe_serves_http_with_empty_path_and_matches_flick_run() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let json_dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("vm_exe_load_json");
    let _ = fs::remove_dir_all(&json_dir);
    copy_dir_filtered(&repo.join("tools/load/json"), &json_dir);

    let build = flick_no_path(
        &json_dir,
        &[
            "build",
            "--target",
            "vm",
            "--exe",
            "--profile",
            "release",
            "--out-dir",
            "dist-vm",
        ],
    );
    assert!(
        build.status.success(),
        "Load.Json build --target vm --exe failed:\n{}",
        stderr(&build)
    );

    let isolated = empty_dir("vm_exe_load_json_isolated");
    let server_exe = isolated.join(exe_name("server"));
    copy_executable(
        &json_dir.join("dist-vm").join(exe_name("server")),
        &server_exe,
    );

    let mut exe_child = Command::new(&server_exe)
        .current_dir(&isolated)
        .env_clear()
        .env("PATH", "")
        .env("PORT", "0")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn standalone Load.Json executable");
    let exe_addr = wait_for_listen_url(&mut exe_child);
    let (status_200, exe_body) = http_get_raw(&exe_addr, "/item/42");
    let (status_404, _) = http_get_raw(&exe_addr, "/missing");
    let _ = exe_child.kill();
    let _ = exe_child.wait();

    assert_eq!(status_200, 200);
    assert_eq!(status_404, 404);
    let parsed: serde_json::Value = serde_json::from_str(&exe_body).expect("valid JSON body");
    assert_eq!(parsed["id"], "42");
    assert_eq!(parsed["label"], "item 42");
    assert_eq!(parsed["price"], 25);

    // Compare against `flick run --target vm` with `PATH=""`.
    let mut run_child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["run", "--target", "vm", "--profile", "release"])
        .current_dir(&json_dir)
        .env_clear()
        .env("PATH", "")
        .env("PORT", "0")
        .env("FLICK_STD_PATH", env!("FLICK_STD_PATH"))
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick run --target vm on Load.Json");
    let run_addr = wait_for_listen_url(&mut run_child);
    let (run_status, run_body) = http_get_raw(&run_addr, "/item/42");
    let _ = run_child.kill();
    let _ = run_child.wait();

    assert_eq!(run_status, 200);
    assert_eq!(exe_body, run_body);
}
