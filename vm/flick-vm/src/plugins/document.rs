//! Native document transport for desktop components. Only the host chooses
//! the installed renderer. The VM owns its lifetime even if Wasm traps.
//! A single blocking I/O worker serves the one in-flight request. The VM
//! parks on a regular wake key, so waiting for input never spends VM fuel.

use std::env;
use std::io::{self, ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::{Arc, mpsc};
use std::thread;
use std::time::Duration;

use super::PluginHostBridge;
use super::wasmtime_host::wit::flick::vm_plugin::host_document;
use super::wasmtime_imports::PluginStoreState;

const MAX_BATCH: usize = 1 << 20;
const MAX_INPUT: usize = 16 << 10;
type Reply = io::Result<Vec<u8>>;

pub(super) struct Documents {
    generation: i32,
    active: Option<Document>,
    closed_waiter: Option<i32>,
}

impl Documents {
    pub(super) const fn new() -> Self {
        Self {
            generation: 0,
            active: None,
            closed_waiter: None,
        }
    }

    fn get(&mut self, owner: i32) -> Result<&mut Document, String> {
        self.active
            .as_mut()
            .filter(|_| self.generation == owner)
            .ok_or_else(|| "stale desktop attachment".into())
    }

    pub(super) fn shutdown(&mut self) {
        self.active = None;
        self.closed_waiter = None;
    }
}

impl host_document::Host for PluginStoreState {
    fn open(&mut self, title: String) -> Result<i32, String> {
        let bridge = self.bridge.clone().ok_or("no active VM session")?;
        if !bridge.allows_native_documents() {
            return Err("desktop documents require a live OS host with window, input, graphics and process grants".into());
        }
        if self.documents.active.is_some() {
            return Err("desktop attachment already active".into());
        }
        if title.len() > 512 || title.chars().any(char::is_control) {
            return Err("invalid desktop title".into());
        }
        let owner = self
            .documents
            .generation
            .checked_add(1)
            .ok_or("attachment ID exhausted")?;
        let document = Document::open(&renderer()?, owner, &title, bridge)?;
        self.documents.generation = owner;
        self.documents.active = Some(document);
        Ok(owner)
    }

    fn commit(&mut self, owner: i32, batch: Vec<u8>) -> Result<u64, String> {
        if batch.is_empty() || batch.len() > MAX_BATCH {
            return Err("invalid desktop batch length".into());
        }
        self.documents.get(owner)?.submit(batch)
    }

    fn receive(&mut self, owner: i32) -> Result<u64, String> {
        self.documents.get(owner)?.submit(Vec::new())
    }

    fn poll(&mut self, owner: i32) -> Result<Option<Vec<u8>>, String> {
        // A second fiber can close a document while its owner is parked.
        // Deliver that close exactly once, even if a new window has opened.
        if self.documents.closed_waiter == Some(owner) {
            self.documents.closed_waiter = None;
            return Ok(Some(Vec::new()));
        }
        self.documents.get(owner)?.poll()
    }

    fn close(&mut self, owner: i32) -> bool {
        let Ok(document) = self.documents.get(owner) else {
            return false;
        };
        if document.waiting {
            self.documents.closed_waiter = Some(owner);
        }
        self.documents.active = None;
        true
    }
}

fn renderer() -> Result<PathBuf, String> {
    if let Some(path) = env::var_os("FLICK_DESKTOP_BIN") {
        let path = PathBuf::from(path);
        if !path.is_absolute() {
            return Err("FLICK_DESKTOP_BIN must be an absolute path".into());
        }
        return Ok(path);
    }
    env::current_exe()
        .map(|exe| exe.with_file_name(format!("flick-zgui{}", env::consts::EXE_SUFFIX)))
        .map_err(|error| error.to_string())
}

struct Document {
    child: Child,
    worker: Option<thread::JoinHandle<()>>,
    requests: Option<mpsc::SyncSender<Vec<u8>>>,
    replies: mpsc::Receiver<Reply>,
    waiting: bool,
    bridge: Arc<dyn PluginHostBridge>,
    key: u64,
}

impl Document {
    fn open(
        path: &Path,
        owner: i32,
        title: &str,
        bridge: Arc<dyn PluginHostBridge>,
    ) -> Result<Self, String> {
        let mut child = Command::new(path)
            .arg("--document-v1")
            .arg(owner.to_string())
            .arg(title)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| {
                format!(
                    "cannot start desktop renderer {}: {e}. Install flick-zgui beside Flick or set FLICK_DESKTOP_BIN",
                    path.display()
                )
            })?;
        let mut input = child.stdin.take().expect("piped renderer stdin");
        let mut output = child.stdout.take().expect("piped renderer stdout");
        let (requests, rx) = mpsc::sync_channel::<Vec<u8>>(1);
        let (tx, replies) = mpsc::sync_channel(1);
        let key = bridge.alloc_task_key();
        let wake = Arc::clone(&bridge);
        let worker = thread::Builder::new()
            .name("flick-document".into())
            .spawn(move || {
                for request in rx {
                    let reply = exchange(&mut input, &mut output, &request);
                    let closed = !matches!(&reply, Ok(bytes) if !bytes.is_empty());
                    if tx.send(reply).is_err() {
                        break;
                    }
                    wake.wake_task_key(key);
                    if closed {
                        break;
                    }
                }
            })
            .map_err(|error| {
                let _ = child.kill();
                let _ = child.wait();
                error.to_string()
            })?;
        Ok(Self {
            child,
            worker: Some(worker),
            requests: Some(requests),
            replies,
            waiting: false,
            bridge,
            key,
        })
    }

    fn submit(&mut self, request: Vec<u8>) -> Result<u64, String> {
        if self.waiting {
            return Err("desktop request already in flight".into());
        }
        self.requests
            .as_ref()
            .ok_or("closed desktop document")?
            .try_send(request)
            .map_err(|_| "desktop renderer disconnected")?;
        self.waiting = true;
        Ok(self.key)
    }

    // Only on shutdown or a disconnect, never while waiting for input.
    fn wait_for_exit(&mut self) -> Option<ExitStatus> {
        for _ in 0..50 {
            if let Some(status) = self.child.try_wait().ok()? {
                return Some(status);
            }
            thread::sleep(Duration::from_millis(10));
        }
        None
    }

    fn poll(&mut self) -> Result<Option<Vec<u8>>, String> {
        if !self.waiting {
            return Err("no pending desktop request".into());
        }
        match self.replies.try_recv() {
            Ok(reply) => {
                self.waiting = false;
                match reply {
                    Ok(bytes) => Ok(Some(bytes)),
                    // The user can close between two requests. Accept a broken
                    // pipe only when the renderer itself exited successfully.
                    Err(error)
                        if matches!(
                            error.kind(),
                            ErrorKind::BrokenPipe | ErrorKind::ConnectionReset
                        ) && self.wait_for_exit().is_some_and(|s| s.success()) =>
                    {
                        Ok(Some(Vec::new()))
                    }
                    Err(error) => Err(format!("desktop renderer: {error}")),
                }
            }
            Err(mpsc::TryRecvError::Empty) => Ok(None),
            Err(mpsc::TryRecvError::Disconnected) => Err("desktop renderer disconnected".into()),
        }
    }
}

impl Drop for Document {
    fn drop(&mut self) {
        self.requests.take();
        // Let the renderer finish a normal close. An outstanding read or
        // blocked write must also terminate when the guest is cancelled.
        if self.waiting || self.wait_for_exit().is_none() {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
        if let Some(worker) = self.worker.take() {
            let _ = worker.join();
        }
        self.bridge.wake_task_key(self.key);
    }
}

fn exchange(input: &mut impl Write, output: &mut impl Read, request: &[u8]) -> Reply {
    let len = u32::try_from(request.len()).map_err(io::Error::other)?;
    input.write_all(&len.to_le_bytes())?;
    input.write_all(request)?;
    input.flush()?;
    let mut prefix = [0; 4];
    if output.read(&mut prefix[..1])? == 0 {
        return Err(ErrorKind::BrokenPipe.into());
    }
    output.read_exact(&mut prefix[1..])?;
    let size = u32::from_le_bytes(prefix) as usize;
    if size > MAX_INPUT {
        return Err(io::Error::other("oversized desktop reply"));
    }
    let mut reply = vec![0; size];
    output.read_exact(&mut reply)?;
    if let Some(message) = reply.strip_prefix(b"-") {
        return Err(io::Error::other(
            String::from_utf8_lossy(message).into_owned(),
        ));
    }
    let valid = if request.is_empty() {
        reply.starts_with(b"v1\t")
    } else {
        reply == b"+"
    };
    if !reply.is_empty() && !valid {
        return Err(io::Error::other("unexpected desktop reply"));
    }
    Ok(reply)
}

#[cfg(test)]
mod tests {
    use flick_vm_core::sandbox::CapabilitySet;
    use flick_vm_stdlib::host::{HostMode, HostServices};
    use flick_wasmtime_host::memory_limits;

    use super::exchange;
    use super::{PluginStoreState, host_document::Host};

    #[test]
    fn deterministic_and_restricted_runs_refuse_documents_before_launch() {
        let services = HostServices::pure();
        let bridge = services.plugin_bridge();
        let mut store = PluginStoreState::new(memory_limits(1 << 20));
        store.bridge = Some(bridge.clone());
        for (mode, grants) in [
            (HostMode::Deterministic, CapabilitySet::all()),
            (HostMode::LiveOs, CapabilitySet::pure()),
        ] {
            bridge.sync_clock(mode, 0);
            bridge.set_document_grants(grants);
            let error = store.open("test".into()).expect_err("no live document");
            assert!(error.contains("live OS host"), "{error}");
            assert!(store.documents.active.is_none());
        }
    }

    fn reply(bytes: &[u8]) -> Vec<u8> {
        [
            u32::try_from(bytes.len())
                .expect("test packet fits")
                .to_le_bytes()
                .as_slice(),
            bytes,
        ]
        .concat()
    }

    #[test]
    fn commits_and_input_are_distinct_bounded_requests() {
        let mut sent = Vec::new();
        assert_eq!(
            exchange(&mut sent, &mut reply(b"+").as_slice(), b"abc").expect("valid reply"),
            b"+"
        );
        assert_eq!(sent, b"\x03\x00\x00\x00abc");
        let event = b"v1\t3\t7\tinput\tA\tB";
        assert_eq!(
            exchange(&mut sent, &mut reply(event).as_slice(), b"").expect("valid reply"),
            event
        );
        assert!(
            exchange(&mut sent, &mut reply(b"").as_slice(), b"")
                .expect("closed")
                .is_empty()
        );
        for packet in [
            reply(b"+"),
            reply(b"-invalid batch"),
            vec![1, 0, 0, 0],
            vec![255; 4],
        ] {
            assert!(exchange(&mut sent, &mut packet.as_slice(), b"").is_err());
        }
    }
}
