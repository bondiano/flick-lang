//! A remote content store for the tests: an HTTP server that keeps objects
//! as files under a root, at `/<namespace>/<their place in a store>`, and
//! logs each request under its namespace. Requests elsewhere, such as the
//! probe of a forwarder of local ports, get a 404 and are not logged.

use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::mem;
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::sync::{Arc, Mutex, PoisonError};
use std::thread;
use std::time::Duration;

/// How the server answers requests under its namespace.
#[derive(Clone)]
pub(super) enum Answer {
    /// From and into the files under its root.
    Files,
    /// These bytes to a read of an object whose name starts with the text.
    Replace(String, Vec<u8>),
    /// This status to everything.
    Status(u16),
    /// Nothing at all, for longer than a client waits.
    Hang,
}

/// A request under the namespace: method, path and body bytes each way.
#[derive(Clone, Debug)]
pub(super) struct Request {
    pub(super) method: String,
    pub(super) path: String,
    pub(super) sent: usize,
    pub(super) received: usize,
}

pub(super) struct Server {
    pub(super) endpoint: String,
    answer: Arc<Mutex<Answer>>,
    log: Arc<Mutex<Vec<Request>>>,
}

impl Server {
    /// Serves the store at `root` under `/<namespace>/`, to requests that
    /// carry `token`, if any, as a bearer token.
    pub(super) fn start(root: &Path, namespace: &str, token: Option<&str>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").expect("a port");
        let port = listener.local_addr().expect("an address").port();
        let server = Self {
            endpoint: format!("http://127.0.0.1:{port}"),
            answer: Arc::new(Mutex::new(Answer::Files)),
            log: Arc::default(),
        };
        let (answer, log) = (Arc::clone(&server.answer), Arc::clone(&server.log));
        let (root, prefix) = (root.to_owned(), format!("/{namespace}/"));
        let token = token.map(|token| format!("Bearer {token}"));
        thread::spawn(move || {
            for stream in listener.incoming().map_while(Result::ok) {
                let answer = answer
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .clone();
                let request = handle(stream, &root, &prefix, token.as_deref(), &answer);
                if let Some(request) = request {
                    log.lock()
                        .unwrap_or_else(PoisonError::into_inner)
                        .push(request);
                }
            }
        });
        server
    }

    pub(super) fn answer(&self, answer: Answer) {
        *self.answer.lock().unwrap_or_else(PoisonError::into_inner) = answer;
    }

    /// The requests so far, and forgets them.
    pub(super) fn take(&self) -> Vec<Request> {
        mem::take(&mut *self.log.lock().unwrap_or_else(PoisonError::into_inner))
    }
}

fn handle(
    mut stream: TcpStream,
    root: &Path,
    prefix: &str,
    token: Option<&str>,
    answer: &Answer,
) -> Option<Request> {
    let mut reader = BufReader::new(stream.try_clone().ok()?);
    let mut line = String::new();
    reader.read_line(&mut line).ok()?;
    let mut parts = line.split_whitespace();
    let (method, path) = (parts.next()?.to_owned(), parts.next()?.to_owned());
    let (mut length, mut authorized) = (0, token.is_none());
    loop {
        let mut header = String::new();
        if reader.read_line(&mut header).ok()? <= 2 {
            break;
        }
        let (name, value) = header.split_once(':')?;
        match name.to_ascii_lowercase().as_str() {
            "content-length" => length = value.trim().parse().ok()?,
            "authorization" => authorized |= token == Some(value.trim()),
            _ => {}
        }
    }
    let mut body = vec![0; length];
    reader.read_exact(&mut body).ok()?;
    let Some(place) = path.strip_prefix(prefix) else {
        respond(&mut stream, 404, &[], false);
        return None;
    };
    let file = root.join(place);
    let (status, bytes) = match answer {
        _ if !authorized => (401, Vec::new()),
        Answer::Hang => {
            thread::sleep(Duration::from_secs(30));
            return None;
        }
        Answer::Status(status) => (*status, Vec::new()),
        Answer::Replace(name, bytes) if method == "GET" && is_named(&file, name) => {
            (200, bytes.clone())
        }
        _ if method == "PUT" => {
            fs::create_dir_all(file.parent()?).ok()?;
            fs::write(&file, &body).ok()?;
            (201, Vec::new())
        }
        _ => fs::read(&file).map_or((404, Vec::new()), |bytes| (200, bytes)),
    };
    let sent = if method == "HEAD" { 0 } else { bytes.len() };
    respond(&mut stream, status, &bytes, method != "HEAD");
    let received = body.len();
    Some(Request {
        method,
        path,
        sent,
        received,
    })
}

fn is_named(file: &Path, name: &str) -> bool {
    file.file_name()
        .is_some_and(|file| file.to_string_lossy().starts_with(name))
}

fn respond(stream: &mut TcpStream, status: u16, body: &[u8], with_body: bool) {
    let head = format!(
        "HTTP/1.1 {status} X\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body.len()
    );
    let _ = stream.write_all(head.as_bytes());
    if with_body {
        let _ = stream.write_all(body);
    }
}
