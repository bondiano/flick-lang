//! The VM's HTTP server against JS and Go over loopback: `Load.Json` and
//! the POST and scope fixture of `vm/tests/http` answer alike on all three,
//! and a scope that returns or fails closes its listener on all three.

#![cfg(feature = "vm")]

use std::io::{BufRead as _, BufReader, ErrorKind, Read as _, Write as _};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, Stdio};
use std::time::Duration;
use std::{env, fs, thread};

use super::vm_exe::copy_dir_filtered;

const IO: Duration = Duration::from_secs(10);

/// A response as the targets must agree on it; framing headers aside.
#[derive(Debug, PartialEq, Eq)]
pub struct Answer {
    status: u16,
    content_type: Option<String>,
    marker: Option<String>,
    pub body: String,
}

pub fn ask(address: &str, method: &str, path: &str, headers: &str, body: &str) -> Answer {
    let mut stream = TcpStream::connect(address).expect("connect");
    stream.set_read_timeout(Some(IO)).expect("read timeout");
    write!(
        stream,
        "{method} {path} HTTP/1.1\r\nhost: {address}\r\nconnection: close\r\n{headers}content-length: {}\r\n\r\n{body}",
        body.len()
    )
    .expect("send");
    let mut raw = Vec::new();
    let read = stream.read_to_end(&mut raw);
    let raw = String::from_utf8_lossy(&raw).into_owned();
    // A peer may reset the socket after its reply; what arrived counts.
    if let Err(error) = read
        && !matches!(
            error.kind(),
            ErrorKind::ConnectionReset | ErrorKind::ConnectionAborted
        )
    {
        panic!("{address} does not close the connection: {error}, after {raw:?}");
    }
    let (head, rest) = raw
        .split_once("\r\n\r\n")
        .unwrap_or_else(|| panic!("{raw:?}"));
    let header = |name: &str| {
        head.lines()
            .filter_map(|line| line.split_once(':'))
            .find(|(key, _)| key.eq_ignore_ascii_case(name))
            .map(|(_, value)| value.trim().to_owned())
    };
    let chunked = header("transfer-encoding").is_some_and(|v| v.eq_ignore_ascii_case("chunked"));
    Answer {
        status: head
            .split_whitespace()
            .nth(1)
            .expect("status")
            .parse()
            .expect("status"),
        content_type: header("content-type"),
        marker: header("x-flick-vm"),
        body: if chunked {
            unchunk(rest)
        } else {
            rest.to_owned()
        },
    }
}

fn unchunk(mut rest: &str) -> String {
    let mut body = String::new();
    while let Some((size, after)) = rest.split_once("\r\n") {
        let size = usize::from_str_radix(size.trim(), 16).expect("chunk size");
        if size == 0 {
            break;
        }
        body.push_str(&after[..size]);
        rest = &after[size + 2..];
    }
    body
}

fn flick(dir: &Path, args: &[&str]) {
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run flick");
    assert!(
        out.status.success(),
        "flick {args:?}:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// `project` copied and built for JS, Go and the VM.
fn built(project: &str) -> PathBuf {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("vm_http_{}", project.replace('/', "_")));
    let _ = fs::remove_dir_all(&dir);
    copy_dir_filtered(&repo.join(project), &dir);
    flick(&dir, &["build", "--out-dir", "dist/js"]);
    flick(&dir, &["build", "--target", "go", "--out-dir", "dist/go"]);
    flick(&dir, &["build", "--target", "vm", "--out-dir", "dist/vm"]);
    dir
}

/// The command of `entry` built for `target`.
pub fn command(dir: &Path, target: &str, entry: &str) -> Command {
    let mut cmd = match target {
        "js" => {
            let mut cmd = Command::new("node");
            cmd.arg(dir.join(format!("dist/js/flick-{entry}.js")));
            cmd
        }
        "go" => Command::new(dir.join(format!("dist/go/flick-{entry}{}", env::consts::EXE_SUFFIX))),
        _ => {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
            cmd.args(["run", "--target", "vm"])
                .arg(dir.join(format!("dist/vm/{entry}.fvm")));
            cmd
        }
    };
    cmd.current_dir(dir)
        .env("PORT", "0")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit());
    cmd
}

struct Running {
    child: Child,
    lines: BufReader<ChildStdout>,
    address: String,
}

impl Running {
    fn start(dir: &Path, target: &str, entry: &str) -> Self {
        let mut child = command(dir, target, entry).spawn().expect("start a server");
        let mut lines = BufReader::new(child.stdout.take().expect("stdout"));
        let line = Self::read(&mut lines);
        let address = line
            .strip_prefix("listening on http://")
            .unwrap_or_else(|| panic!("{target} {entry}: {line:?}"))
            .to_owned();
        Self {
            child,
            lines,
            address,
        }
    }

    fn read(lines: &mut BufReader<ChildStdout>) -> String {
        let mut line = String::new();
        lines.read_line(&mut line).expect("a line");
        line.trim_end().to_owned()
    }

    fn line(&mut self) -> String {
        Self::read(&mut self.lines)
    }

    fn stop(mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The listener at `address` accepts no connection; some hosts (WSL) let a
/// connect to a closed loopback port hang instead of refusing it.
fn closed(address: &str) -> bool {
    let addr = address.parse().expect("an address");
    match TcpStream::connect_timeout(&addr, Duration::from_secs(2)) {
        Ok(_) => false,
        Err(err) => matches!(
            err.kind(),
            ErrorKind::ConnectionRefused | ErrorKind::TimedOut
        ),
    }
}

fn fixture_answers(address: &str) -> Vec<Answer> {
    vec![
        ask(
            address,
            "GET",
            "/inspect/7?search=a+b%21&search=z",
            "x-request-id: req-1\r\n",
            "",
        ),
        ask(
            address,
            "POST",
            "/item",
            "",
            r#"{"label": "new", "size": 2}"#,
        ),
        ask(address, "POST", "/item", "", r#"{"label": "new"}"#),
        ask(address, "POST", "/item", "", r#"{"label": "#),
        ask(address, "POST", "/form", "", "message=hello+there%21&x=1"),
        ask(address, "GET", "/boom", "", ""),
        ask(address, "GET", "/missing", "", ""),
        ask(address, "POST", "/close", "", ""),
    ]
}

#[test]
#[ignore = "needs Node and Go; run `just e2e-tests`"]
fn vm_http_servers_answer_like_js_and_go() {
    let json = built("tools/load/json");
    let fixture = built("vm/tests/http");
    let mut load_json = Vec::new();
    let mut posts = Vec::new();
    let mut scopes = Vec::new();
    for target in ["vm", "js", "go"] {
        let server = Running::start(&json, target, "server");
        let answers: Vec<Answer> = ["/item/42", "/item/x", "/missing"]
            .iter()
            .map(|path| ask(&server.address, "GET", path, "", ""))
            .collect();
        server.stop();
        load_json.push(answers);

        let mut server = Running::start(&fixture, target, "server");
        posts.push(fixture_answers(&server.address));
        let status = server.child.wait().expect("the server ends after `/close`");
        assert!(status.success(), "{target}: {status}");

        for (entry, said) in [
            ("close-ok", "returned from scope"),
            ("close-error", "caught scope failure"),
        ] {
            let mut server = Running::start(&fixture, target, entry);
            let close = ask(&server.address, "POST", "/close", "", "");
            let line = server.line();
            // The program runs on; its listener is gone already.
            thread::sleep(Duration::from_millis(200));
            assert!(
                closed(&server.address),
                "{target} {entry}: the listener is open"
            );
            assert!(
                server.child.try_wait().expect("status").is_none(),
                "{target} {entry} ended"
            );
            scopes.push((target, close, line == said));
            server.stop();
        }
    }
    assert_eq!(load_json[0], load_json[1], "Load.Json: vm and js");
    assert_eq!(load_json[0], load_json[2], "Load.Json: vm and go");
    assert_eq!(load_json[0][0].status, 200);
    assert_eq!(posts[0], posts[1], "the POST fixture: vm and js");
    assert_eq!(posts[0], posts[2], "the POST fixture: vm and go");
    assert_eq!(
        (posts[0][1].status, posts[0][1].body.as_str()),
        (201, r#"{"label":"new","size":3}"#)
    );
    for (target, close, said) in scopes {
        assert_eq!(close.body, "scope released", "{target}");
        assert!(said, "{target}");
    }
}
