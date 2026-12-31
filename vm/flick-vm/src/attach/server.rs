//! Socket listener and endpoint management for [`AttachServer`].

use std::fs;
use std::io::{self, Write};
use std::net::{SocketAddr, TcpListener};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver};
use std::sync::{Arc, Mutex, PoisonError};
use std::thread::JoinHandle;
use std::time::Duration;

use flick_core::repl::framing::write_json_frame;
use serde_json::{Value, json};

use super::AttachError;
#[cfg(any(target_os = "linux", target_os = "android"))]
use super::auth::current_euid;
use super::auth::{AuthToken, CleanupGuard, allocate_auto_token_path};
#[cfg(unix)]
use super::auth::{allocate_auto_unix_path, bind_owner_only_unix};
use super::config::{AttachAddress, AttachConfig, AttachDiagnosticEvent, AttachDiagnosticSink};
#[cfg(unix)]
use super::server_conn::spawn_unix_accept_loop;
use super::server_conn::{Connections, ProcessInterrupt, asked_to_end, spawn_tcp_accept_loop};

/// Concrete bound endpoint of a running [`AttachServer`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundAttachEndpoint {
    Unix {
        path: PathBuf,
    },
    Tcp {
        addr: SocketAddr,
        token_file: PathBuf,
    },
}

impl BoundAttachEndpoint {
    /// Returns a human-readable URI for the bound endpoint.
    #[must_use]
    pub fn display_uri(&self) -> String {
        match self {
            Self::Unix { path } => format!("unix://{}", path.display()),
            Self::Tcp { addr, .. } => format!("tcp://{addr}"),
        }
    }

    /// Returns the filesystem socket path when bound to a Unix domain socket.
    #[must_use]
    pub fn unix_path(&self) -> Option<&Path> {
        match self {
            Self::Unix { path } => Some(path),
            Self::Tcp { .. } => None,
        }
    }

    /// Returns `(addr, token_file)` when bound to TCP.
    #[must_use]
    pub fn tcp_info(&self) -> Option<(SocketAddr, &Path)> {
        match self {
            Self::Tcp { addr, token_file } => Some((*addr, token_file)),
            Self::Unix { .. } => None,
        }
    }
}

pub(super) type SharedFrameWriter = Arc<Mutex<Box<dyn Write + Send>>>;

/// The work a connection queues when its client has left. No client can ask
/// for it: the connection lets only the methods of the protocol through.
pub(super) const CLIENT_LEFT: &str = "$clientLeft";

pub(super) struct QueuedAttachWork {
    pub(super) id: Value,
    pub(super) method: String,
    pub(super) params: Value,
    pub(super) writer: SharedFrameWriter,
    /// The client takes no replies any more.
    pub(super) gone: Arc<AtomicBool>,
}

impl QueuedAttachWork {
    /// Whether it is worth its time: a client that is gone may have left a
    /// long queue.
    fn wanted(&self) -> bool {
        self.method == CLIENT_LEFT || !self.gone.load(Ordering::Acquire)
    }

    pub(super) fn reply_ok(&self, result: &Value) {
        let msg = json!({
            "jsonrpc": "2.0",
            "id": self.id,
            "result": result,
        });
        if let Ok(mut guard) = self.writer.lock() {
            let _ = write_json_frame(&mut *guard, &msg);
        }
    }

    pub(super) fn reply_err(&self, code: i64, message: &str) {
        let msg = json!({
            "jsonrpc": "2.0",
            "id": self.id,
            "error": {
                "code": code,
                "message": message,
            },
        });
        if let Ok(mut guard) = self.writer.lock() {
            let _ = write_json_frame(&mut *guard, &msg);
        }
    }
}

/// Background authenticated REPL attach listener feeding safe-point work to a VM thread.
pub struct AttachServer {
    endpoint: BoundAttachEndpoint,
    config: AttachConfig,
    work_rx: Receiver<QueuedAttachWork>,
    eval_interrupt: Arc<AtomicBool>,
    process_interrupt: ProcessInterrupt,
    control: Arc<AtomicBool>,
    shutdown: Arc<AtomicBool>,
    listener_thread: Option<JoinHandle<()>>,
    _cleanup: CleanupGuard,
}

impl AttachServer {
    /// Binds the configured socket, writes any required owner-only token file,
    /// and starts the background authentication and framing listener.
    ///
    /// # Errors
    ///
    /// Returns [`AttachError`] if socket binding, permission hardening, or OS
    /// token generation fails.
    pub fn bind(config: AttachConfig) -> Result<Self, AttachError> {
        Self::bind_with_token(config, AuthToken::generate)
    }

    pub(super) fn bind_with_token(
        config: AttachConfig,
        generate: fn() -> io::Result<AuthToken>,
    ) -> Result<Self, AttachError> {
        crate::ensure_host_installed();
        let (work_tx, work_rx) = mpsc::channel();
        let eval_interrupt = Arc::new(AtomicBool::new(false));
        let process_interrupt = ProcessInterrupt::default();
        let shutdown = Arc::new(AtomicBool::new(false));
        let control = Arc::new(AtomicBool::new(config.control));
        let connections = Connections {
            work_tx,
            eval_interrupt: Arc::clone(&eval_interrupt),
            process_interrupt: Arc::clone(&process_interrupt),
            shutdown: Arc::clone(&shutdown),
            diagnostics: Arc::clone(&config.diagnostics),
            active: Arc::default(),
        };

        match &config.address {
            #[cfg(unix)]
            AttachAddress::UnixAuto | AttachAddress::UnixPath(_) => {
                let path = match &config.address {
                    AttachAddress::UnixAuto => allocate_auto_unix_path()?,
                    AttachAddress::UnixPath(p) => p.clone(),
                    AttachAddress::Tcp { .. } => unreachable!(),
                };
                let listener = bind_owner_only_unix(&path)?;
                listener.set_nonblocking(true)?;
                let cleanup = CleanupGuard::new(vec![path.clone()]);
                config
                    .diagnostics
                    .on_event(&AttachDiagnosticEvent::ListeningUnix { path: path.clone() });
                let endpoint = BoundAttachEndpoint::Unix { path };
                let handle = spawn_unix_accept_loop(
                    listener,
                    #[cfg(any(target_os = "linux", target_os = "android"))]
                    config.allowed_uid.unwrap_or_else(current_euid),
                    connections,
                )?;
                Ok(Self {
                    endpoint,
                    config,
                    work_rx,
                    eval_interrupt,
                    process_interrupt,
                    control,
                    shutdown,
                    listener_thread: Some(handle),
                    _cleanup: cleanup,
                })
            }
            #[cfg(not(unix))]
            AttachAddress::UnixAuto | AttachAddress::UnixPath(_) => {
                Err(AttachError::InvalidAddress(
                    "Unix attach sockets are only supported on Unix platforms".to_owned(),
                ))
            }
            AttachAddress::Tcp { addr, token_file } => {
                let token = generate()?;
                let token_path = match token_file {
                    Some(p) => p.clone(),
                    None => allocate_auto_token_path()?,
                };
                let listener = TcpListener::bind(addr.as_str())?;
                let local_addr = listener.local_addr()?;
                listener.set_nonblocking(true)?;
                if let Err(err) = token.write_owner_only(&token_path) {
                    drop(listener);
                    let _ = fs::remove_file(&token_path);
                    return Err(AttachError::Io(err));
                }
                let cleanup = CleanupGuard::new(vec![token_path.clone()]);
                config
                    .diagnostics
                    .on_event(&AttachDiagnosticEvent::ListeningTcp {
                        addr: local_addr,
                        token_file: token_path.clone(),
                    });
                let endpoint = BoundAttachEndpoint::Tcp {
                    addr: local_addr,
                    token_file: token_path,
                };
                let handle = spawn_tcp_accept_loop(listener, token, connections)?;
                Ok(Self {
                    endpoint,
                    config,
                    work_rx,
                    eval_interrupt,
                    process_interrupt,
                    control,
                    shutdown,
                    listener_thread: Some(handle),
                    _cleanup: cleanup,
                })
            }
        }
    }

    /// Returns the bound socket endpoint metadata.
    #[must_use]
    pub const fn endpoint(&self) -> &BoundAttachEndpoint {
        &self.endpoint
    }

    /// Returns the [`AttachConfig`] governing this server.
    #[must_use]
    pub const fn config(&self) -> &AttachConfig {
        &self.config
    }

    /// Whether a client may control `main`. Any thread of the host may change
    /// it: `false` also ends the control a client has, and `main` runs on.
    #[must_use]
    pub fn control_switch(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.control)
    }

    pub(super) fn control_allowed(&self) -> bool {
        self.control.load(Ordering::Acquire)
    }

    /// The process that runs `main` tells with `flag` that it is asked to end.
    pub(super) fn heed_process_interrupt(&self, flag: Option<Arc<AtomicBool>>) {
        *(self.process_interrupt.lock()).unwrap_or_else(PoisonError::into_inner) = flag;
    }

    pub(super) fn asked_to_end(&self) -> bool {
        asked_to_end(&self.process_interrupt)
    }

    pub(super) fn eval_interrupt(&self) -> &Arc<AtomicBool> {
        &self.eval_interrupt
    }

    pub(super) fn diagnostics(&self) -> &dyn AttachDiagnosticSink {
        self.config.diagnostics.as_ref()
    }

    pub(super) fn try_recv_work(&self) -> Option<QueuedAttachWork> {
        self.work_rx.try_iter().find(QueuedAttachWork::wanted)
    }

    pub(super) fn recv_work_timeout(&self, timeout: Duration) -> Option<QueuedAttachWork> {
        let work = self.work_rx.recv_timeout(timeout).ok();
        work.filter(QueuedAttachWork::wanted)
    }
}

impl Drop for AttachServer {
    fn drop(&mut self) {
        self.shutdown.store(true, Ordering::Release);
        self.eval_interrupt.store(true, Ordering::Release);
        if let Some(handle) = self.listener_thread.take() {
            let _ = handle.join();
        }
    }
}
