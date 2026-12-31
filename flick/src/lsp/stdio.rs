//! Stdio transport and event loop for `flick lsp --stdio`.
//!
//! Combines protocol input messages and analysis-worker completion wakeups on
//! one channel so finished analyses publish and release held requests without
//! polling delay.

use std::io::{self, BufReader};
use std::process::{self, ExitCode};
use std::sync::{Arc, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::Value;
use tracing::{debug, error, info, info_span};

use crate::builtins;

use super::{Server, deferred, logging, protocol};

enum Event {
    Input(io::Result<Option<Value>>),
    Wake,
}

/// Starts the log of a server and checks the built-in packages; false when
/// they do not check, which the log explains.
pub fn start() -> bool {
    logging::init();
    // the server cannot check a file without them; the editor shows the log
    if let Err(diagnostic) = builtins::validate_fallback() {
        error!(code = %diagnostic.code, "{}", diagnostic.message);
        return false;
    }
    info!(
        version = env!("CARGO_PKG_VERSION"),
        pid = process::id(),
        "language server started"
    );
    true
}

#[allow(clippy::too_many_lines)]
pub fn serve() -> ExitCode {
    if !start() {
        return ExitCode::FAILURE;
    }
    let (tx, events) = mpsc::channel::<Event>();
    let wake_tx = tx.clone();
    let wake = Arc::new(move || {
        let _ = wake_tx.send(Event::Wake);
    });
    let mut server = Server::with_wake(Box::new(io::stdout()), Some(wake));
    spawn_reader(tx);
    let mut shut_down = false;
    loop {
        // publish what the worker finished and answer what waited for it
        server.guarded(Server::poll);
        let message = match events.recv_timeout(Duration::from_millis(10)) {
            Ok(Event::Input(Ok(Some(message)))) => message,
            Ok(Event::Input(Ok(None))) | Err(mpsc::RecvTimeoutError::Disconnected) => {
                server.guarded(Server::settle);
                info!(
                    shutdown = shut_down,
                    reason = "eof",
                    "language server stopped"
                );
                return ExitCode::from(u8::from(!shut_down));
            }
            Ok(Event::Input(Err(err))) => {
                error!(error = %err, "cannot read protocol message");
                return ExitCode::FAILURE;
            }
            // worker finished or periodic poll for proof search / crashed worker
            Ok(Event::Wake) | Err(mpsc::RecvTimeoutError::Timeout) => continue,
        };
        let method = message["method"].as_str().unwrap_or("");
        let params = &message["params"];
        let _span = info_span!(
            "lsp.message",
            method,
            id = %message["id"],
            uri = params["textDocument"]["uri"].as_str(),
            line = params["position"]["line"].as_u64(),
            character = params["position"]["character"].as_u64(),
        )
        .entered();
        let started = Instant::now();
        debug!("message received");
        match (method, message.get("id")) {
            ("exit", _) => {
                info!(
                    shutdown = shut_down,
                    reason = "exit",
                    "language server stopped"
                );
                return ExitCode::from(u8::from(!shut_down));
            }
            ("shutdown", Some(id)) => {
                info!("shutdown requested");
                shut_down = true;
                server.cancel_hover(None);
                server.cancel_proof_search(None);
                server.send(&protocol::response(id, &Value::Null));
            }
            // what the client answers a request of the server's
            ("", Some(_)) => debug!("response received"),
            ("$/cancelRequest", None) => server.cancel_request(params),
            ("flick/machines", Some(id)) if !shut_down => server.start_machines(id, params, None),
            ("flick/simulate", Some(id)) if !shut_down => server.start_simulation(id, params),
            ("flick/searchProof", Some(id)) if !shut_down => {
                if server
                    .guarded(|s| s.start_proof_search(id, params))
                    .is_none()
                {
                    server.send(&protocol::error(
                        id,
                        deferred::INTERNAL_ERROR,
                        "proof search failed",
                    ));
                }
            }
            ("textDocument/hover", Some(id)) if !shut_down => {
                if server.should_defer(method, params) {
                    server.defer(id.clone(), method, params.clone());
                } else if server.guarded(|s| s.start_hover(id, params)).is_none() {
                    server.send(&protocol::error(
                        id,
                        deferred::INTERNAL_ERROR,
                        "hover failed",
                    ));
                }
            }
            (_, Some(id)) => {
                // a request reads the analysis of its document: holding it
                // until the background analysis lands keeps the loop free
                // and lets the client cancel it meanwhile
                if server.should_defer(method, params) {
                    server.defer(id.clone(), method, params.clone());
                } else {
                    server.answer(id, method, params);
                }
            }
            (_, None) => {
                server.guarded(|s| s.notify(method, params));
            }
        }
        debug!(elapsed = ?started.elapsed(), "message handled");
    }
}

/// Starts the stdin protocol reader thread so waiting for the editor's next
/// message never delays publishing a finished analysis.
fn spawn_reader(tx: mpsc::Sender<Event>) {
    thread::Builder::new()
        .name("flick-lsp-input".to_owned())
        .spawn(move || {
            let mut reader = BufReader::new(io::stdin().lock());
            loop {
                let message = protocol::read(&mut reader);
                let last = !matches!(message, Ok(Some(_)));
                if tx.send(Event::Input(message)).is_err() || last {
                    return;
                }
            }
        })
        .expect("the protocol reader starts");
}
