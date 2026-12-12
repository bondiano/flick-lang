//! A VM program serving HTTP on a thread of the test, and a raw loopback
//! client for it.

#![allow(dead_code, reason = "each test binary uses a part")]

use std::io::{self, BufRead as _, BufReader, Read as _, Write as _};
use std::net::{SocketAddr, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, Sender};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine;
use flick_vm::reference::{Heap, HostMode, ProgramOutcome};
use flick_vm::stdlib::{ConsoleSink, http_counters, with_host_interrupt};

pub const WAIT: Duration = Duration::from_secs(30);
pub const IO: Duration = Duration::from_secs(5);

/// One server at a time: the counters of the process are shared.
pub fn serial() -> MutexGuard<'static, ()> {
    static LOCK: Mutex<()> = Mutex::new(());
    LOCK.lock().unwrap_or_else(PoisonError::into_inner)
}

struct MemHost<'a>(&'a [(&'a str, &'a str)]);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        self.0
            .iter()
            .find(|(path, _)| p == Path::new(path))
            .map(|(_, source)| source.as_bytes().to_vec())
            .ok_or_else(|| io::ErrorKind::NotFound.into())
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std", "http"])
    }
}

/// The program of the modules `files`, lowered for the `main` of each of
/// `entries`.
pub fn lower(files: &[(&str, &str)], entries: &[&str]) -> Program {
    let mut sources = SourceMap::default();
    let roots: Vec<PathBuf> = files.iter().map(|(path, _)| PathBuf::from(path)).collect();
    let (diags, comp) = project::compile(&MemHost(files), &mut sources, None, &roots);
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let modules: Vec<_> = comp
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .chain(build::builtin_modules().iter().cloned())
        .collect();
    let decls: Vec<_> = comp
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .chain(build::builtin_declarations().iter().map(AsRef::as_ref))
        .collect();
    let names: Vec<Name> = entries
        .iter()
        .map(|e| entry(e))
        .chain([Name::new("Host", "live")])
        .collect();
    let roots: Vec<&Name> = names.iter().collect();
    perceus::lower_roots_with_declarations(modules.iter(), decls, &roots).expect("lower")
}

/// `Module.name`, or the `main` of `Module`.
fn entry(entry: &str) -> Name {
    match entry.rsplit_once('.') {
        Some((module, name)) if name.starts_with(|c: char| c.is_lowercase()) => {
            Name::new(module, name)
        }
        _ => Name::new(entry, "main"),
    }
}

#[derive(Debug)]
struct Lines {
    pending: String,
    tx: Sender<String>,
}

impl ConsoleSink for Lines {
    fn write_stdout(&mut self, text: &str) {
        self.pending.push_str(text);
        while let Some(at) = self.pending.find('\n') {
            let line: String = self.pending.drain(..=at).collect();
            let _ = self.tx.send(line.trim_end().to_owned());
        }
    }

    fn write_stderr(&mut self, text: &str) {
        eprint!("{text}");
    }
}

/// A VM running `entry` of `program` on the Engine on a thread of its own.
pub struct Server {
    pub interrupt: Arc<AtomicBool>,
    lines: Receiver<String>,
    thread: Option<JoinHandle<Result<(), String>>>,
}

impl Server {
    pub fn start(program: Program, name: &str) -> Self {
        let interrupt = Arc::new(AtomicBool::new(false));
        let flag = Arc::clone(&interrupt);
        let entry = entry(name);
        let (tx, lines) = mpsc::channel();
        let thread = thread::spawn(move || {
            let mut heap = Heap::new();
            let mut sink = Lines {
                pending: String::new(),
                tx,
            };
            let root = Name::new("Host", "live");
            let report = with_host_interrupt(flag, || {
                engine::execute_rooted_main_program_outcome_with_sink(
                    &mut heap,
                    &program,
                    &entry,
                    &root,
                    u64::MAX,
                    HostMode::LiveOs,
                    Vec::new(),
                    &mut sink,
                )
            })
            .map_err(|err| format!("prepare: {err}"))?;
            match report.outcome {
                ProgramOutcome::Returned(v) | ProgramOutcome::Raised(v) => {
                    heap.drop_value(v).map_err(|e| e.to_string())?;
                }
                ProgramOutcome::Failed(cause) => {
                    heap.drop_cause(cause).map_err(|e| e.to_string())?;
                }
                ProgramOutcome::Fault(err) => return Err(format!("fault: {err}")),
            }
            heap.finish()
                .map(|_| ())
                .map_err(|leak| format!("leak: {leak}"))
        });
        Self {
            interrupt,
            lines,
            thread: Some(thread),
        }
    }

    pub fn line(&self) -> String {
        self.lines
            .recv_timeout(WAIT)
            .expect("a line of the program")
    }

    /// The address the program announces in a `listening on` line.
    pub fn address(&self) -> SocketAddr {
        let line = self.line();
        line.strip_prefix("listening on http://")
            .unwrap_or_else(|| panic!("not an announcement: {line:?}"))
            .parse()
            .expect("an address")
    }

    /// Interrupts the program as a host would and waits for it to end with
    /// an empty heap.
    pub fn interrupt(self) {
        self.interrupt.store(true, Ordering::Release);
        self.join();
    }

    /// Waits for the program to end with an empty heap.
    pub fn join(mut self) {
        let thread = self.thread.take().expect("running");
        thread.join().expect("the VM thread").expect("a clean end");
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        if let Some(thread) = self.thread.take() {
            self.interrupt.store(true, Ordering::Release);
            let _ = thread.join();
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct Reply {
    pub status: u16,
    pub head: String,
    pub body: String,
}

impl Reply {
    pub fn header(&self, name: &str) -> Option<&str> {
        self.head
            .lines()
            .filter_map(|line| line.split_once(':'))
            .find(|(key, _)| key.eq_ignore_ascii_case(name))
            .map(|(_, value)| value.trim())
    }
}

pub fn connect(address: SocketAddr) -> BufReader<TcpStream> {
    let stream = TcpStream::connect_timeout(&address, IO).expect("connect");
    stream.set_read_timeout(Some(IO)).expect("read timeout");
    BufReader::new(stream)
}

pub fn send(conn: &mut BufReader<TcpStream>, wire: &str) {
    conn.get_mut().write_all(wire.as_bytes()).expect("send");
}

/// A request `method path` with `headers` (each ending in CRLF) and `body`.
pub fn request(method: &str, path: &str, headers: &str, body: &str) -> String {
    format!(
        "{method} {path} HTTP/1.1\r\nhost: test\r\n{headers}content-length: {}\r\n\r\n{body}",
        body.len()
    )
}

/// Reads one response; `None` when the connection ended first.
pub fn read_reply(conn: &mut BufReader<TcpStream>, head_only: bool) -> Option<Reply> {
    let mut head = String::new();
    loop {
        let mut line = String::new();
        match conn.read_line(&mut line) {
            Ok(0) | Err(_) => return None,
            Ok(_) if line == "\r\n" => break,
            Ok(_) => head.push_str(&line),
        }
    }
    let status = head.split_whitespace().nth(1)?.parse().ok()?;
    let mut reply = Reply {
        status,
        head,
        body: String::new(),
    };
    let len: usize = reply
        .header("content-length")
        .map_or(0, |v| v.parse().expect("a length"));
    if !head_only && len > 0 {
        let mut body = vec![0; len];
        conn.read_exact(&mut body).expect("a body");
        reply.body = String::from_utf8(body).expect("UTF-8");
    }
    Some(reply)
}

/// A request on a connection of its own.
pub fn exchange(address: SocketAddr, wire: &str) -> Reply {
    let mut conn = connect(address);
    send(&mut conn, wire);
    read_reply(&mut conn, wire.starts_with("HEAD")).expect("a reply")
}

/// Whether the peer closed the connection without another response.
pub fn closed(conn: &mut BufReader<TcpStream>) -> bool {
    let mut byte = [0; 1];
    match conn.read(&mut byte) {
        Ok(0) => true,
        Err(err) => err.kind() == io::ErrorKind::ConnectionReset,
        Ok(_) => false,
    }
}

/// The listener of `address` is gone. Some hosts (WSL) let a connect to a
/// closed loopback port hang instead of refusing it; it never connects.
pub fn assert_refused(address: SocketAddr) {
    let err = TcpStream::connect_timeout(&address, Duration::from_secs(2))
        .expect_err("the listener is closed");
    assert!(
        matches!(
            err.kind(),
            io::ErrorKind::ConnectionRefused | io::ErrorKind::TimedOut
        ),
        "{err}"
    );
}

/// Waits for every acceptor and worker thread to end.
pub fn assert_no_threads() {
    for _ in 0..200 {
        if http_counters().live_threads == 0 {
            break;
        }
        thread::sleep(Duration::from_millis(10));
    }
    let counters = http_counters();
    assert_eq!(counters.live_threads, 0, "{counters:?}");
    assert_eq!(counters.leaked_worker_heaps, 0, "{counters:?}");
}
