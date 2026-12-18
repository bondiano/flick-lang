use std::collections::BTreeMap;
use std::fs;
use std::io::{BufReader, ErrorKind};
use std::net::TcpStream;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
#[cfg(any(target_os = "linux", target_os = "android"))]
use std::os::unix::net::UnixStream;
use std::path::PathBuf;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use flick_core::ir::Lit;
use flick_core::ir::memory::{
    Block, Exit, Function, Global, HostPrimitive, Instruction, Intrinsic, Name, Operation, Program,
};
use flick_core::repl::framing::{read_json_frame, write_json_frame};
use serde_json::{Value, json};

use super::*;

#[derive(Default)]
pub(super) struct RecordingSink {
    events: Mutex<Vec<AttachDiagnosticEvent>>,
}

impl RecordingSink {
    pub(super) fn snapshot(&self) -> Vec<AttachDiagnosticEvent> {
        self.events.lock().expect("events lock").clone()
    }

    pub(super) fn rendered_lines(&self) -> Vec<String> {
        self.snapshot().into_iter().map(|e| e.to_string()).collect()
    }
}

impl AttachDiagnosticSink for RecordingSink {
    fn on_event(&self, event: &AttachDiagnosticEvent) {
        self.events.lock().expect("events lock").push(event.clone());
    }
}

pub(super) fn make_int_program(module: &str, name: &str, n: i32) -> Program {
    let mut functions = BTreeMap::new();
    functions.insert(
        0,
        Function {
            params: Vec::new(),
            body: Block {
                instructions: vec![Instruction::Let {
                    binding: 0,
                    value: Operation::Literal(Lit::Int(n)),
                }],
                exit: Exit::Return(0),
            },
        },
    );
    Program {
        functions,
        globals: vec![Global {
            name: Name::new(module, name),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    }
}

pub(super) fn make_infinite_loop_program(module: &str, name: &str) -> Program {
    let mut functions = BTreeMap::new();
    functions.insert(
        0,
        Function {
            params: Vec::new(),
            body: Block {
                instructions: vec![Instruction::Let {
                    binding: 0,
                    value: Operation::Loop {
                        id: "spin".to_owned(),
                        code: 1,
                        args: Vec::new(),
                    },
                }],
                exit: Exit::Return(0),
            },
        },
    );
    functions.insert(
        1,
        Function {
            params: Vec::new(),
            body: Block {
                instructions: vec![Instruction::Let {
                    binding: 0,
                    value: Operation::LoopExit {
                        id: "spin".to_owned(),
                        value: None,
                    },
                }],
                exit: Exit::Return(0),
            },
        },
    );
    Program {
        functions,
        globals: vec![Global {
            name: Name::new(module, name),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    }
}

pub(super) fn make_env_program(module: &str, name: &str) -> Program {
    let mut functions = BTreeMap::new();
    functions.insert(
        0,
        Function {
            params: Vec::new(),
            body: Block {
                instructions: vec![
                    Instruction::Let {
                        binding: 0,
                        value: Operation::Literal(Lit::Unit),
                    },
                    Instruction::Let {
                        binding: 1,
                        value: Operation::Intrinsic {
                            kind: Intrinsic::Host(HostPrimitive::Vars),
                            args: vec![0],
                        },
                    },
                ],
                exit: Exit::Return(1),
            },
        },
    );
    Program {
        functions,
        globals: vec![Global {
            name: Name::new(module, name),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    }
}

#[test]
fn tcp_bind_fails_closed_without_os_entropy() {
    let path = auth::allocate_auto_token_path().expect("unique token path");
    let sink = Arc::new(RecordingSink::default());
    let config = AttachConfig::tcp("127.0.0.1:0", Some(path.clone()))
        .with_diagnostics(Arc::clone(&sink) as Arc<dyn AttachDiagnosticSink>);
    #[cfg(unix)]
    let result = AttachServer::bind_with_token(config, || Err(ErrorKind::Unsupported.into()));
    #[cfg(not(unix))]
    let result = AttachServer::bind(config);
    assert!(matches!(result, Err(AttachError::Io(e)) if e.kind() == ErrorKind::Unsupported));
    assert!(!path.exists());
    assert!(sink.snapshot().is_empty());
}

pub(super) fn bind_loopback(config: AttachConfig) -> AttachServer {
    #[cfg(unix)]
    let result = AttachServer::bind(config);
    #[cfg(not(unix))]
    let result = {
        use crate::sandbox::CapabilitySet;
        // Exercise real framing, authentication and evaluation even where
        // production token creation is unsupported. Only allow pure loopback.
        assert!(
            matches!(config.address(), AttachAddress::Tcp { addr, token_file: None } if addr == "127.0.0.1:0")
        );
        let mut config = config;
        config.sandbox.capabilities = CapabilitySet::pure();
        AttachServer::bind_with_token(config, || Ok(auth::AuthToken::loopback_fixture()))
    };
    result.expect("bind loopback TCP attach server")
}

#[test]
fn tcp_auth_refuses_missing_or_wrong_token_without_leaking_secret_in_logs() {
    let sink = Arc::new(RecordingSink::default());
    let config = AttachConfig::tcp("127.0.0.1:0", None)
        .with_diagnostics(Arc::clone(&sink) as Arc<dyn AttachDiagnosticSink>);
    let server = bind_loopback(config);
    let (addr, token_path) = server.endpoint().tcp_info().expect("tcp endpoint");
    let token_path_buf = token_path.to_path_buf();

    #[cfg(unix)]
    {
        let mode = fs::metadata(&token_path_buf)
            .expect("token metadata")
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode, 0o600, "token file must be owner-only 0600");
    }

    let secret = fs::read_to_string(&token_path_buf)
        .expect("read token file")
        .trim()
        .to_owned();
    assert_eq!(secret.len(), 64, "expected 256-bit hex token");

    {
        let mut stream = TcpStream::connect(addr).expect("connect without token");
        write_json_frame(
            &mut stream,
            &json!({"jsonrpc": "2.0", "id": 1, "method": "describe", "params": {}}),
        )
        .expect("write unauthenticated frame");
        let mut reader = BufReader::new(stream);
        let reply: Value = read_json_frame(&mut reader)
            .expect("read refusal")
            .expect("refusal frame");
        assert!(
            reply.get("error").is_some(),
            "expected JSON-RPC error: {reply}"
        );
    }

    let forged = "deadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef";
    {
        let mut stream = TcpStream::connect(addr).expect("connect wrong token");
        write_json_frame(
            &mut stream,
            &json!({"jsonrpc": "2.0", "id": 2, "method": "auth", "params": {"token": forged}}),
        )
        .expect("write wrong auth");
        let mut reader = BufReader::new(stream);
        let reply: Value = read_json_frame(&mut reader)
            .expect("read wrong-token refusal")
            .expect("refusal frame");
        assert!(
            reply.get("error").is_some(),
            "expected JSON-RPC error: {reply}"
        );
    }

    let deadline = Instant::now() + Duration::from_secs(2);
    while Instant::now() < deadline {
        let count = sink
            .snapshot()
            .iter()
            .filter(|e| matches!(e, AttachDiagnosticEvent::ConnectionRefused { .. }))
            .count();
        if count >= 2 {
            break;
        }
        thread::sleep(Duration::from_millis(10));
    }

    let logs = sink.rendered_lines().join("\n");
    assert!(
        logs.contains("connection refused"),
        "expected refusal in diagnostic logs:\n{logs}"
    );
    assert!(
        !logs.contains(&secret),
        "diagnostic logs MUST NOT contain server token"
    );
    assert!(
        !logs.contains(forged),
        "diagnostic logs MUST NOT contain supplied token"
    );

    drop(server);
    assert!(
        !token_path_buf.exists(),
        "token file must be removed when server drops"
    );
}

#[cfg(unix)]
#[test]
fn unix_socket_enforces_0600_mode_and_peer_uid_check() {
    let sink = Arc::new(RecordingSink::default());
    let wrong_uid = auth::current_euid().wrapping_add(1);
    let config = AttachConfig::unix_default()
        .with_allowed_uid(wrong_uid)
        .with_diagnostics(Arc::clone(&sink) as Arc<dyn AttachDiagnosticSink>);
    let server = AttachServer::bind(config).expect("bind Unix attach server");
    let sock_path = server
        .endpoint()
        .unix_path()
        .expect("unix socket path")
        .to_path_buf();

    let mode = fs::symlink_metadata(&sock_path)
        .expect("socket metadata")
        .permissions()
        .mode()
        & 0o777;
    assert_eq!(mode, 0o600, "Unix attach socket must be 0600");

    #[cfg(any(target_os = "linux", target_os = "android"))]
    {
        let mut stream = UnixStream::connect(&sock_path).expect("connect unix socket");
        let _ = write_json_frame(
            &mut stream,
            &json!({"jsonrpc": "2.0", "id": 1, "method": "describe", "params": {}}),
        );
        let mut reader = BufReader::new(stream);
        let reply: Value = read_json_frame(&mut reader)
            .expect("read uid refusal")
            .expect("refusal frame");
        assert!(
            reply.get("error").is_some(),
            "mismatched peer UID must be refused: {reply}"
        );
        let logs = sink.rendered_lines().join("\n");
        assert!(
            logs.contains("unauthorized unix peer uid"),
            "expected peer UID refusal log, got:\n{logs}"
        );
    }

    drop(server);
    assert!(
        !sock_path.exists(),
        "Unix socket file must be unlinked when server drops"
    );
}

#[test]
fn attach_address_parse_accepts_tcp_colon_and_tcp_slash_slash() {
    let tok = Some(PathBuf::from("/tmp/attach.token"));
    assert_eq!(
        AttachAddress::parse("tcp:127.0.0.1:9000", tok.clone()).expect("tcp:"),
        AttachAddress::Tcp {
            addr: "127.0.0.1:9000".to_owned(),
            token_file: tok.clone(),
        }
    );
    assert_eq!(
        AttachAddress::parse("tcp://127.0.0.1:9000", tok.clone()).expect("tcp://"),
        AttachAddress::Tcp {
            addr: "127.0.0.1:9000".to_owned(),
            token_file: tok,
        }
    );
    assert_eq!(
        AttachAddress::parse("127.0.0.1:9000", None).expect("bare host:port"),
        AttachAddress::Tcp {
            addr: "127.0.0.1:9000".to_owned(),
            token_file: None,
        }
    );
    assert!(matches!(
        AttachAddress::parse("tcp:", None),
        Err(AttachError::InvalidAddress(_))
    ));
    assert!(matches!(
        AttachAddress::parse("tcp://", None),
        Err(AttachError::InvalidAddress(_))
    ));
    assert!(matches!(
        AttachAddress::parse("tcp:localhost", None),
        Err(AttachError::InvalidAddress(_))
    ));
    #[cfg(unix)]
    {
        assert_eq!(
            AttachAddress::parse("auto", None).expect("auto"),
            AttachAddress::UnixAuto
        );
        assert_eq!(
            AttachAddress::parse("unix:///tmp/demo.sock", None).expect("unix://"),
            AttachAddress::UnixPath(PathBuf::from("/tmp/demo.sock"))
        );
        assert_eq!(
            AttachAddress::parse("/tmp/demo.sock", None).expect("unix path"),
            AttachAddress::UnixPath(PathBuf::from("/tmp/demo.sock"))
        );
    }
}
