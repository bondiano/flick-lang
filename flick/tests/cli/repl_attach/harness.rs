//! Process-spawning and HTTP/1.1 keep-alive test helpers for `repl_attach`.

use std::env;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{self, Child, Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

static XDG_SEQ: AtomicU64 = AtomicU64::new(1);

pub(super) struct ShortTempDir(PathBuf);

impl ShortTempDir {
    #[cfg(unix)]
    pub(super) fn new(tag: &str) -> Self {
        let n = XDG_SEQ.fetch_add(1, Ordering::Relaxed);
        let p = env::temp_dir().join(format!("flk-{tag}-{}-{n}", process::id()));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("create short temp dir");
        Self(p)
    }

    #[cfg(unix)]
    pub(super) fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ShortTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(super) fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

pub(super) fn stderr_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

#[cfg(unix)]
pub(super) fn link_repo_node_modules(dir: &Path) {
    use std::os::unix::fs::symlink;

    if !dir
        .ancestors()
        .any(|p| p.join("node_modules/@flick-lang/runtime").exists())
    {
        let repo_nm = Path::new(env!("CARGO_MANIFEST_DIR")).join("../node_modules");
        symlink(
            fs::canonicalize(&repo_nm).expect("repo node_modules"),
            dir.join("node_modules"),
        )
        .expect("link node_modules");
    }
}

pub(super) struct RunningServer {
    pub(super) child: Child,
    stdout_lines: Arc<Mutex<Vec<String>>>,
    stderr_lines: Arc<Mutex<Vec<String>>>,
    out_thread: Option<JoinHandle<()>>,
    err_thread: Option<JoinHandle<()>>,
}

impl RunningServer {
    pub(super) fn spawn(dir: &Path, xdg_runtime: &Path, args: &[&str]) -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(args)
            .current_dir(dir)
            .env("XDG_RUNTIME_DIR", xdg_runtime)
            .env("NO_COLOR", "1")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn flick server");

        let out_pipe = child.stdout.take().expect("child stdout");
        let err_pipe = child.stderr.take().expect("child stderr");
        let stdout_lines = Arc::new(Mutex::new(Vec::new()));
        let stderr_lines = Arc::new(Mutex::new(Vec::new()));

        let out_clone = Arc::clone(&stdout_lines);
        let out_thread = thread::spawn(move || {
            let reader = BufReader::new(out_pipe);
            for line in reader.lines().map_while(Result::ok) {
                out_clone.lock().expect("stdout lock").push(line);
            }
        });

        let err_clone = Arc::clone(&stderr_lines);
        let err_thread = thread::spawn(move || {
            let reader = BufReader::new(err_pipe);
            for line in reader.lines().map_while(Result::ok) {
                err_clone.lock().expect("stderr lock").push(line);
            }
        });

        Self {
            child,
            stdout_lines,
            stderr_lines,
            out_thread: Some(out_thread),
            err_thread: Some(err_thread),
        }
    }

    pub(super) fn wait_for_stdout_prefix(&mut self, prefix: &str, timeout: Duration) -> String {
        let deadline = Instant::now() + timeout;
        loop {
            if let Some(line) = self
                .stdout_lines
                .lock()
                .expect("stdout lock")
                .iter()
                .find(|l| l.starts_with(prefix))
                .cloned()
            {
                return line;
            }
            if let Ok(Some(status)) = self.child.try_wait() {
                panic!(
                    "server exited early ({status}) waiting for `{prefix}`:\nstdout:\n{}\nstderr:\n{}",
                    self.stdout_snapshot(),
                    self.stderr_snapshot()
                );
            }
            assert!(
                Instant::now() < deadline,
                "timed out waiting for stdout `{prefix}`:\nstdout:\n{}\nstderr:\n{}",
                self.stdout_snapshot(),
                self.stderr_snapshot()
            );
            thread::sleep(Duration::from_millis(20));
        }
    }

    pub(super) fn wait_for_stderr_substr(&mut self, needle: &str, timeout: Duration) -> String {
        let deadline = Instant::now() + timeout;
        loop {
            if let Some(line) = self
                .stderr_lines
                .lock()
                .expect("stderr lock")
                .iter()
                .find(|l| l.contains(needle))
                .cloned()
            {
                return line;
            }
            if let Ok(Some(status)) = self.child.try_wait() {
                panic!(
                    "server exited early ({status}) waiting for stderr `{needle}`:\nstdout:\n{}\nstderr:\n{}",
                    self.stdout_snapshot(),
                    self.stderr_snapshot()
                );
            }
            assert!(
                Instant::now() < deadline,
                "timed out waiting for stderr `{needle}`:\nstdout:\n{}\nstderr:\n{}",
                self.stdout_snapshot(),
                self.stderr_snapshot()
            );
            thread::sleep(Duration::from_millis(20));
        }
    }

    pub(super) fn stdout_snapshot(&self) -> String {
        self.stdout_lines.lock().expect("stdout lock").join("\n")
    }

    pub(super) fn stderr_snapshot(&self) -> String {
        self.stderr_lines.lock().expect("stderr lock").join("\n")
    }

    pub(super) fn stop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        if let Some(h) = self.out_thread.take() {
            let _ = h.join();
        }
        if let Some(h) = self.err_thread.take() {
            let _ = h.join();
        }
    }
}

impl Drop for RunningServer {
    fn drop(&mut self) {
        self.stop();
    }
}

/// Sends one HTTP/1.1 `Connection: keep-alive` GET request on an already-open `TcpStream`
/// and reads the exact status line + `Content-Length` body without closing the socket.
#[cfg(unix)]
pub(super) fn http_get_keepalive(conn: &mut TcpStream, path: &str) -> (String, String) {
    let req = format!("GET {path} HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: keep-alive\r\n\r\n");
    conn.write_all(req.as_bytes()).expect("write HTTP request");
    conn.flush().expect("flush HTTP request");

    let mut header_bytes = Vec::new();
    let mut byte = [0_u8; 1];
    while !header_bytes.ends_with(b"\r\n\r\n") {
        let n = conn.read(&mut byte).expect("read HTTP header byte");
        assert!(n > 0, "HTTP keep-alive connection closed unexpectedly");
        header_bytes.push(byte[0]);
    }
    let header_text = String::from_utf8_lossy(&header_bytes).into_owned();
    let mut lines = header_text.split("\r\n");
    let status_line = lines.next().unwrap_or("").to_owned();
    let mut content_len: usize = 0;
    for line in lines {
        if let Some((k, v)) = line.split_once(':')
            && k.trim().eq_ignore_ascii_case("content-length")
        {
            content_len = v.trim().parse().expect("valid Content-Length");
        }
    }
    let mut body = vec![0_u8; content_len];
    conn.read_exact(&mut body).expect("read HTTP body");
    (status_line, String::from_utf8_lossy(&body).into_owned())
}
