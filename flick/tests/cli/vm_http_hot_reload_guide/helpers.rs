use std::env;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{self, Child, ChildStdin, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

pub(super) struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub(super) fn new(tag: &str) -> Self {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let p = env::temp_dir().join(format!("flk-{tag}-{}-{n}", process::id()));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("create temp dir");
        Self(p)
    }

    pub(super) fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(super) struct LiveProcess {
    child: Child,
    stdin: Option<ChildStdin>,
    stdout_lines: Arc<Mutex<Vec<String>>>,
    stderr_lines: Arc<Mutex<Vec<String>>>,
    out_thread: Option<JoinHandle<()>>,
    err_thread: Option<JoinHandle<()>>,
}

impl LiveProcess {
    pub(super) fn spawn(
        dir: &Path,
        args: &[&str],
        env_vars: &[(&str, &str)],
        pipe_stdin: bool,
    ) -> Self {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
        cmd.args(args)
            .current_dir(dir)
            .env("NO_COLOR", "1")
            .stdin(if pipe_stdin {
                Stdio::piped()
            } else {
                Stdio::null()
            })
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        for &(k, v) in env_vars {
            cmd.env(k, v);
        }
        let mut child = cmd.spawn().expect("spawn flick process");
        let stdin = child.stdin.take();
        let out_pipe = child.stdout.take().expect("stdout pipe");
        let err_pipe = child.stderr.take().expect("stderr pipe");
        let stdout_lines = Arc::new(Mutex::new(Vec::new()));
        let stderr_lines = Arc::new(Mutex::new(Vec::new()));

        let out_clone = Arc::clone(&stdout_lines);
        let out_thread = thread::spawn(move || {
            for line in BufReader::new(out_pipe).lines().map_while(Result::ok) {
                out_clone.lock().expect("stdout lock").push(line);
            }
        });
        let err_clone = Arc::clone(&stderr_lines);
        let err_thread = thread::spawn(move || {
            for line in BufReader::new(err_pipe).lines().map_while(Result::ok) {
                err_clone.lock().expect("stderr lock").push(line);
            }
        });
        Self {
            child,
            stdin,
            stdout_lines,
            stderr_lines,
            out_thread: Some(out_thread),
            err_thread: Some(err_thread),
        }
    }

    pub(super) fn send_line(&mut self, line: &str) {
        let stdin = self.stdin.as_mut().expect("piped stdin");
        writeln!(stdin, "{line}").expect("write repl line");
        stdin.flush().expect("flush repl line");
    }

    pub(super) fn stdout_len(&self) -> usize {
        self.stdout_lines.lock().expect("stdout lock").len()
    }

    pub(super) fn stderr_len(&self) -> usize {
        self.stderr_lines.lock().expect("stderr lock").len()
    }

    pub(super) fn wait_stdout_since(
        &mut self,
        start: usize,
        needle: &str,
        timeout: Duration,
    ) -> String {
        let deadline = Instant::now() + timeout;
        loop {
            {
                let lines = self.stdout_lines.lock().expect("stdout lock");
                if lines.len() > start && lines[start..].iter().any(|l| l.contains(needle)) {
                    return lines[start..].join("\n");
                }
            }
            if let Ok(Some(status)) = self.child.try_wait() {
                panic!(
                    "process exited early ({status}) waiting for stdout `{needle}`:\nstdout:\n{}\nstderr:\n{}",
                    self.stdout_snapshot(),
                    self.stderr_snapshot()
                );
            }
            assert!(
                Instant::now() < deadline,
                "timed out waiting for stdout `{needle}`:\nstdout:\n{}\nstderr:\n{}",
                self.stdout_snapshot(),
                self.stderr_snapshot()
            );
            thread::sleep(Duration::from_millis(20));
        }
    }

    pub(super) fn wait_stderr_since(
        &mut self,
        start: usize,
        needle: &str,
        timeout: Duration,
    ) -> String {
        let deadline = Instant::now() + timeout;
        loop {
            {
                let lines = self.stderr_lines.lock().expect("stderr lock");
                if lines.len() > start && lines[start..].iter().any(|l| l.contains(needle)) {
                    return lines[start..].join("\n");
                }
            }
            if let Ok(Some(status)) = self.child.try_wait() {
                panic!(
                    "process exited early ({status}) waiting for stderr `{needle}`:\nstdout:\n{}\nstderr:\n{}",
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

    pub(super) fn finish_stdin(&mut self) {
        drop(self.stdin.take());
        let deadline = Instant::now() + Duration::from_secs(10);
        while Instant::now() < deadline {
            if let Ok(Some(_)) = self.child.try_wait() {
                break;
            }
            thread::sleep(Duration::from_millis(20));
        }
        self.stop_gracefully();
    }

    pub(super) fn stop_gracefully(&mut self) {
        drop(self.stdin.take());
        #[cfg(unix)]
        if self.child.try_wait().ok().flatten().is_none() {
            let _ = Command::new("kill")
                .args(["-TERM", &self.child.id().to_string()])
                .status();
            let deadline = Instant::now() + Duration::from_secs(5);
            while Instant::now() < deadline {
                if let Ok(Some(_)) = self.child.try_wait() {
                    break;
                }
                thread::sleep(Duration::from_millis(20));
            }
        }
        if self.child.try_wait().ok().flatten().is_none() {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
        if let Some(h) = self.out_thread.take() {
            let _ = h.join();
        }
        if let Some(h) = self.err_thread.take() {
            let _ = h.join();
        }
    }
}

impl Drop for LiveProcess {
    fn drop(&mut self) {
        self.stop_gracefully();
    }
}

pub(super) fn http_keepalive(
    conn: &mut TcpStream,
    method: &str,
    path: &str,
) -> (String, String, String) {
    let req = format!(
        "{method} {path} HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: keep-alive\r\nContent-Length: 0\r\n\r\n"
    );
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
    let mut content_type = String::new();
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().expect("valid Content-Length");
            } else if k.trim().eq_ignore_ascii_case("content-type") {
                v.trim().clone_into(&mut content_type);
            }
        }
    }
    let mut body = vec![0_u8; content_len];
    conn.read_exact(&mut body).expect("read HTTP body");
    (
        status_line,
        content_type,
        String::from_utf8_lossy(&body).into_owned(),
    )
}
