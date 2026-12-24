//! Transports for `flick repl --listen`: `stdio`, `0600` Unix domain socket,
//! and localhost TCP with `0600` random bearer-token discovery file (`#1023`).

use std::fmt::Write as _;
use std::io::{self, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
#[cfg(unix)]
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use std::{fs, process, thread};

use serde_json::{Value, json};
use sha2::{Digest, Sha256};
#[cfg(unix)]
use signal_hook::{
    consts::{SIGINT, SIGTERM},
    flag,
};

use super::PROTOCOL_VERSION;
use super::hub::SessionHub;
use crate::lsp::protocol;
use crate::repl::engine::ReplEngine;

const ERR_UNAUTHORIZED: i64 = -32001;
const ACCEPT_POLL_MS: u64 = 20;
static TOKEN_SEQ: AtomicU64 = AtomicU64::new(1);
static CONN_THREAD_SEQ: AtomicU64 = AtomicU64::new(1);

/// Serves Content-Length JSON-RPC directly over stdin/stdout.
pub fn serve_stdio<E>(engine: E, watch_roots: Option<Vec<PathBuf>>) -> io::Result<()>
where
    E: ReplEngine + Send + 'static,
{
    let hub = SessionHub::start(engine, watch_roots);
    let (client_tx, client_rx) = mpsc::channel::<Value>();
    let client_id = hub.register_client(client_tx.clone());

    let writer = thread::Builder::new()
        .name("flick-repl-stdio-out".to_owned())
        .spawn(move || {
            let mut stdout = io::stdout().lock();
            while let Ok(msg) = client_rx.recv() {
                if protocol::write(&mut stdout, &msg).is_err() {
                    break;
                }
            }
        })?;

    let mut stdin = BufReader::new(io::stdin().lock());
    loop {
        match protocol::read(&mut stdin) {
            Ok(Some(msg)) => {
                if hub.handle_message(Some(client_id), &msg, &client_tx) {
                    break;
                }
            }
            Ok(None) => break,
            Err(err) => {
                let _ = client_tx.send(protocol::error(
                    &Value::Null,
                    -32700,
                    &format!("parse error: {err}"),
                ));
                break;
            }
        }
    }

    hub.shutdown_sync();
    hub.unregister_client(client_id);
    drop(client_tx);
    let _ = writer.join();
    Ok(())
}

/// Serves one shared project session over a `0600` Unix domain socket.
///
/// If a live server is already listening on `sock_path`, attaches by bridging
/// stdin/stdout JSON-RPC to the running server instead of starting a second one.
#[cfg(unix)]
pub fn serve_unix<E>(
    engine: E,
    sock_path: &Path,
    watch_roots: Option<Vec<PathBuf>>,
) -> io::Result<()>
where
    E: ReplEngine + Send + 'static,
{
    if let Ok(existing) = UnixStream::connect(sock_path) {
        return bridge_stdio_to_stream(existing);
    }
    ensure_owner_dir(sock_path)?;
    if sock_path.exists() {
        let _ = fs::remove_file(sock_path);
    }

    let listener = UnixListener::bind(sock_path)?;
    fs::set_permissions(sock_path, fs::Permissions::from_mode(0o600))?;
    listener.set_nonblocking(true)?;

    let ready = json!({
        "protocol": PROTOCOL_VERSION,
        "transport": "unix",
        "path": sock_path.display().to_string(),
    });
    let mut stdout = io::stdout().lock();
    writeln!(stdout, "{ready}")?;
    stdout.flush()?;
    drop(stdout);

    let hub = SessionHub::start(engine, watch_roots);
    let stop = Arc::new(AtomicBool::new(false));
    let _ = flag::register(SIGINT, Arc::clone(&stop));
    let _ = flag::register(SIGTERM, Arc::clone(&stop));

    while !stop.load(Ordering::Acquire) {
        match listener.accept() {
            Ok((stream, _)) => {
                if let Err(err) = spawn_stream_client(&hub, stream, None, Arc::clone(&stop)) {
                    eprintln!("repl client error: {err}");
                }
            }
            Err(err) if err.kind() == io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_millis(ACCEPT_POLL_MS));
            }
            Err(err) => {
                eprintln!("repl accept error: {err}");
                break;
            }
        }
    }

    hub.shutdown_sync();
    let _ = fs::remove_file(sock_path);
    Ok(())
}

/// Serves one shared project session over localhost TCP authenticated by a random
/// bearer token stored in `discovery_path` with `0600` permissions.
pub fn serve_tcp<E>(
    engine: E,
    bind_addr: &str,
    discovery_path: &Path,
    watch_roots: Option<Vec<PathBuf>>,
) -> io::Result<()>
where
    E: ReplEngine + Send + 'static,
{
    if let Ok(raw) = fs::read_to_string(discovery_path)
        && let Ok(val) = serde_json::from_str::<Value>(&raw)
        && let Some(addr) = val.get("addr").and_then(Value::as_str)
        && let Ok(existing) = TcpStream::connect(addr)
    {
        return bridge_stdio_to_stream(existing);
    }

    ensure_owner_dir(discovery_path)?;
    let listener = TcpListener::bind(bind_addr)?;
    let local_addr = listener.local_addr()?;
    listener.set_nonblocking(true)?;

    let token = generate_bearer_token();
    let discovery = json!({
        "protocol": PROTOCOL_VERSION,
        "transport": "tcp",
        "addr": local_addr.to_string(),
        "token": token,
    });
    write_owner_only_file(discovery_path, discovery.to_string().as_bytes())?;

    let ready = json!({
        "protocol": PROTOCOL_VERSION,
        "transport": "tcp",
        "addr": local_addr.to_string(),
        "discovery": discovery_path.display().to_string(),
    });
    let mut stdout = io::stdout().lock();
    writeln!(stdout, "{ready}")?;
    stdout.flush()?;
    drop(stdout);

    let hub = SessionHub::start(engine, watch_roots);
    let stop = Arc::new(AtomicBool::new(false));
    #[cfg(unix)]
    {
        let _ = flag::register(SIGINT, Arc::clone(&stop));
        let _ = flag::register(SIGTERM, Arc::clone(&stop));
    }

    let expected = Arc::new(token);
    while !stop.load(Ordering::Acquire) {
        match listener.accept() {
            Ok((stream, _)) => {
                let token = Some(Arc::clone(&expected));
                if let Err(err) = spawn_stream_client(&hub, stream, token, Arc::clone(&stop)) {
                    eprintln!("repl tcp client error: {err}");
                }
            }
            Err(err) if err.kind() == io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_millis(ACCEPT_POLL_MS));
            }
            Err(err) => {
                eprintln!("repl tcp accept error: {err}");
                break;
            }
        }
    }

    hub.shutdown_sync();
    let _ = fs::remove_file(discovery_path);
    Ok(())
}

trait BidirStream: Read + Write + Send + 'static {
    fn split_clone(&self) -> io::Result<Self>
    where
        Self: Sized;
    fn make_blocking(&self) -> io::Result<()>;
}

#[cfg(unix)]
impl BidirStream for UnixStream {
    fn split_clone(&self) -> io::Result<Self> {
        self.try_clone()
    }
    fn make_blocking(&self) -> io::Result<()> {
        self.set_nonblocking(false)
    }
}

impl BidirStream for TcpStream {
    fn split_clone(&self) -> io::Result<Self> {
        self.try_clone()
    }
    fn make_blocking(&self) -> io::Result<()> {
        self.set_nonblocking(false)
    }
}

#[cfg(test)]
pub(super) fn spawn_tcp_client_for_test(
    hub: &Arc<SessionHub>,
    stream: TcpStream,
    required_token: Option<Arc<String>>,
) -> io::Result<()> {
    spawn_stream_client(hub, stream, required_token, Arc::default())
}

/// Sets `stop` when the client ends the session, after its answers are written:
/// the process may exit as soon as `stop` is set.
fn spawn_stream_client<S: BidirStream>(
    hub: &Arc<SessionHub>,
    stream: S,
    required_token: Option<Arc<String>>,
    stop: Arc<AtomicBool>,
) -> io::Result<()> {
    stream.make_blocking()?;
    let mut writer_stream = stream.split_clone()?;
    let (client_tx, client_rx) = mpsc::channel::<Value>();
    let conn_id = CONN_THREAD_SEQ.fetch_add(1, Ordering::Relaxed);
    let initial_client_id = if required_token.is_none() {
        Some(hub.register_client(client_tx.clone()))
    } else {
        None
    };

    let writer = match thread::Builder::new()
        .name(format!("flick-repl-out-{conn_id}"))
        .spawn(move || {
            while let Ok(msg) = client_rx.recv() {
                if protocol::write(&mut writer_stream, &msg).is_err() {
                    break;
                }
            }
        }) {
        Ok(writer) => writer,
        Err(err) => {
            if let Some(id) = initial_client_id {
                hub.unregister_client(id);
            }
            return Err(err);
        }
    };

    let reader_hub = Arc::clone(hub);
    if let Err(err) = thread::Builder::new()
        .name(format!("flick-repl-in-{conn_id}"))
        .spawn(move || {
            let mut reader = BufReader::new(stream);
            let mut authed = required_token.is_none();
            let mut client_id = initial_client_id;
            let mut ends_session = false;
            while let Ok(Some(msg)) = protocol::read(&mut reader) {
                if !authed {
                    let supplied = msg
                        .get("token")
                        .and_then(Value::as_str)
                        .or_else(|| msg.pointer("/params/token").and_then(Value::as_str));
                    let expected = required_token.as_deref().map_or("", String::as_str);
                    if !supplied
                        .is_some_and(|s| constant_time_eq(s.as_bytes(), expected.as_bytes()))
                    {
                        let id = msg.get("id").cloned().unwrap_or(Value::Null);
                        let _ = client_tx.send(protocol::error(
                            &id,
                            ERR_UNAUTHORIZED,
                            "unauthorized: missing or invalid REPL bearer token",
                        ));
                        continue;
                    }
                    authed = true;
                    client_id = Some(reader_hub.register_client(client_tx.clone()));
                    if msg.get("method").and_then(Value::as_str) == Some("auth") {
                        if let Some(id) = msg.get("id") {
                            let _ = client_tx
                                .send(protocol::response(id, &json!({ "authenticated": true })));
                        }
                        continue;
                    }
                }
                if reader_hub.handle_message(client_id, &msg, &client_tx) {
                    ends_session = true;
                    break;
                }
            }
            if let Some(id) = client_id {
                reader_hub.unregister_client(id);
            }
            if ends_session {
                drop(client_tx);
                let _ = writer.join();
                stop.store(true, Ordering::Release);
            }
        })
    {
        if let Some(id) = initial_client_id {
            hub.unregister_client(id);
        }
        return Err(err);
    }

    Ok(())
}

/// Bridges stdin/stdout Content-Length JSON-RPC to an already-running server stream.
fn bridge_stdio_to_stream<S: BidirStream>(stream: S) -> io::Result<()> {
    stream.make_blocking()?;
    let mut to_server = stream.split_clone()?;
    let reader_handle = thread::Builder::new()
        .name("flick-repl-bridge-in".to_owned())
        .spawn(move || {
            let mut from_server = BufReader::new(stream);
            let mut stdout = io::stdout().lock();
            while let Ok(Some(msg)) = protocol::read(&mut from_server) {
                if protocol::write(&mut stdout, &msg).is_err() {
                    break;
                }
            }
        })?;

    let mut stdin = BufReader::new(io::stdin().lock());
    while let Ok(Some(msg)) = protocol::read(&mut stdin) {
        if protocol::write(&mut to_server, &msg).is_err() {
            break;
        }
    }
    drop(to_server);
    let _ = reader_handle.join();
    Ok(())
}

fn ensure_owner_dir(path: &Path) -> io::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
        #[cfg(unix)]
        {
            let _ = fs::set_permissions(parent, fs::Permissions::from_mode(0o700));
        }
    }
    Ok(())
}

fn write_owner_only_file(path: &Path, bytes: &[u8]) -> io::Result<()> {
    fs::write(path, bytes)?;
    #[cfg(unix)]
    {
        fs::set_permissions(path, fs::Permissions::from_mode(0o600))?;
    }
    Ok(())
}

/// Generates a 256-bit random hex bearer token for localhost TCP sessions.
pub fn generate_bearer_token() -> String {
    let mut raw = [0u8; 32];
    #[cfg(unix)]
    let filled = fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut raw))
        .is_ok();
    #[cfg(not(unix))]
    let filled = false;

    if !filled {
        let mut hasher = Sha256::new();
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        hasher.update(nanos.to_le_bytes());
        hasher.update(process::id().to_le_bytes());
        hasher.update(TOKEN_SEQ.fetch_add(1, Ordering::Relaxed).to_le_bytes());
        raw.copy_from_slice(&hasher.finalize());
    }
    let mut hex = String::with_capacity(64);
    for b in raw {
        let _ = write!(hex, "{b:02x}");
    }
    hex
}

pub(crate) fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

#[cfg(test)]
mod tests {
    use std::io::Cursor;
    use std::sync::Mutex;

    use flick_core::repl::PrintOptions;

    use super::*;
    use crate::repl::backend_switch::{SwitchingReplEngine, resolve_cli_backend};

    /// A client with its requests ready, to which every write is slow.
    struct SlowClient {
        requests: Cursor<Vec<u8>>,
        received: Arc<Mutex<Vec<u8>>>,
    }

    impl Read for SlowClient {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            self.requests.read(buf)
        }
    }

    impl Write for SlowClient {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            thread::sleep(Duration::from_millis(100));
            self.received.lock().expect("received").extend(buf);
            Ok(buf.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    impl BidirStream for SlowClient {
        fn split_clone(&self) -> io::Result<Self> {
            Ok(Self {
                requests: Cursor::default(),
                received: Arc::clone(&self.received),
            })
        }
        fn make_blocking(&self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn a_shutdown_is_answered_before_the_server_stops() {
        let engine =
            SwitchingReplEngine::new_vm(PrintOptions::plain(), Box::new(resolve_cli_backend));
        let hub = SessionHub::start(engine, None);
        let mut requests = Vec::new();
        let request = json!({"jsonrpc": "2.0", "id": 7, "method": "shutdown"});
        protocol::write(&mut requests, &request).expect("write request");
        let received = Arc::new(Mutex::new(Vec::new()));
        let client = SlowClient {
            requests: Cursor::new(requests),
            received: Arc::clone(&received),
        };
        let stop = Arc::new(AtomicBool::new(false));

        spawn_stream_client(&hub, client, None, Arc::clone(&stop)).expect("spawn client");
        while !stop.load(Ordering::Acquire) {
            thread::sleep(Duration::from_millis(1));
        }

        let answers = received.lock().expect("received").clone();
        let answer = protocol::read(&mut Cursor::new(answers)).expect("whole answer");
        assert_eq!(answer.expect("an answer")["id"], 7);
    }
}
