use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::{Arc, Mutex};
use std::thread;

use sha2::{Digest, Sha256};

use super::*;

const FLICK_USER_AGENT: &str = concat!("flick/", env!("CARGO_PKG_VERSION"));

struct Replica {
    endpoint: String,
    requests: Arc<Mutex<Vec<String>>>,
    server: Option<thread::JoinHandle<()>>,
}

impl Replica {
    fn new(catalog: Vec<u8>, object: String, payload: Vec<u8>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").expect("loopback server");
        let endpoint = listener.local_addr().expect("server address").to_string();
        let requests = Arc::new(Mutex::new(Vec::new()));
        let log = Arc::clone(&requests);
        let server = thread::spawn(move || {
            for mut stream in listener.incoming().map_while(Result::ok) {
                stream
                    .set_read_timeout(Some(Duration::from_secs(2)))
                    .expect("timeout");
                let mut reader = BufReader::new(&stream);
                let mut line = String::new();
                if reader.read_line(&mut line).is_err() {
                    continue;
                }
                let path = line
                    .split_whitespace()
                    .nth(1)
                    .unwrap_or_default()
                    .to_owned();
                if path == "/stop" {
                    break;
                }
                let mut from_flick = false;
                loop {
                    line.clear();
                    if !reader.read_line(&mut line).is_ok_and(|size| size > 2) {
                        break;
                    }
                    if let Some((name, value)) = line.split_once(':')
                        && name.eq_ignore_ascii_case("user-agent")
                    {
                        from_flick = value.trim() == FLICK_USER_AGENT;
                    }
                }
                // Only flick's requests count: an editor may probe a port that starts listening.
                if from_flick {
                    log.lock().expect("request log").push(path.clone());
                }
                let (status, body) = if path == "/catalog.json" {
                    ("200 OK", catalog.as_slice())
                } else if path == format!("/objects/{object}") {
                    ("200 OK", payload.as_slice())
                } else {
                    ("404 Not Found", &[][..])
                };
                let _ = write!(
                    stream,
                    "HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                    body.len()
                )
                .and_then(|()| stream.write_all(body));
            }
        });
        Self {
            endpoint,
            requests,
            server: Some(server),
        }
    }
}

impl Drop for Replica {
    fn drop(&mut self) {
        if let Ok(mut stream) = TcpStream::connect(&self.endpoint) {
            let _ = stream.write_all(b"GET /stop HTTP/1.0\r\n\r\n");
        }
        if let Some(server) = self.server.take() {
            server.join().expect("server thread");
        }
    }
}

/// Asks the replica for `/` as an editor's port probe would, and waits for the answer.
fn probe(endpoint: &str) {
    let mut stream = TcpStream::connect(endpoint).expect("probe");
    stream
        .write_all(b"GET / HTTP/1.1\r\nHost: localhost\r\nUser-Agent: port-probe\r\n\r\n")
        .expect("probe request");
    stream.read_to_end(&mut Vec::new()).expect("probe answer");
}

fn pinned_replica(writer: &Path, binary: &Path) -> (Replica, String, String) {
    let package_dir = writer.join("cache/flick");
    let maps = files(&package_dir.join("packages"));
    assert_eq!(maps.len(), 1);
    let mapping: Value = serde_json::from_slice(&maps[0].1).expect("package mapping");
    let object = mapping["object"]
        .as_str()
        .expect("object digest")
        .to_owned();
    let payload =
        fs::read(package_dir.join("package-objects").join(&object)).expect("package object");
    let mut compiler = Sha256::new();
    io::copy(
        &mut fs::File::open(binary).expect("compiler"),
        &mut compiler,
    )
    .expect("hash compiler");
    let catalog = json!({
        "protocol": "flick-checked-package-catalog-v1", "namespace": "integration",
        "builder": "ci", "compiler_sha256": format!("{:x}", compiler.finalize()),
        "entries": [{"action": mapping["action"], "object": object}]
    });
    let encoded = serde_json::to_vec(&catalog).expect("catalog");
    let pin = format!("{:x}", Sha256::digest(&encoded));
    let replica = Replica::new(encoded, object.clone(), payload);
    (replica, pin, object)
}

#[test]
fn checked_package_replica_requires_a_pinned_compatible_action() {
    let (writer, _) = fetched("package-replica-builder");
    let (reader, geo) = fetched("package-replica-reader");
    let build = ["build", "--silent"];
    assert_eq!(flick(&writer, "cache", &build), Some(0));
    let expected = fs::read(writer.join("app/dist/Geo/Shift.js")).expect("clean object output");
    let binary = Path::new(env!("CARGO_BIN_EXE_flick"));
    let (replica, pin, object) = pinned_replica(&writer, binary);
    let policy = reader.join("policy.json");
    let pin_policy = |namespace: &str, builder: &str, digest: &str| {
        let config = json!({"endpoint": format!("http://{}", replica.endpoint), "namespace": namespace,
            "builder": builder, "catalog_sha256": digest});
        fs::write(&policy, serde_json::to_vec(&config).expect("policy")).expect("pinned policy");
    };
    let run = |args: &[&str]| {
        Command::new(binary)
            .args(args)
            .current_dir(reader.join("app"))
            .env("FLICK_STORE", reader.join("store"))
            .env("XDG_CACHE_HOME", reader.join("cache"))
            .env("FLICK_PACKAGE_CACHE_POLICY", &policy)
            .output()
            .expect("Flick")
    };
    let local_sources = geo.parent().expect("package src");
    let saved_sources = reader.join("saved-src");
    fs::rename(local_sources, &saved_sources).expect("offline source package");
    pin_policy("integration", "ci", &pin);
    probe(&replica.endpoint);
    let permitted = run(&build);
    assert!(permitted.status.success(), "{permitted:?}");
    let out = reader.join("app/dist/Geo/Shift.js");
    assert_eq!(fs::read(&out).expect("remote result"), expected);
    assert_eq!(
        *replica.requests.lock().expect("replica request log"),
        ["/catalog.json".to_owned(), format!("/objects/{object}")]
    );

    fs::remove_dir_all(reader.join("app/.flick/cache")).expect("force package lookup");
    fs::remove_dir_all(reader.join("app/dist")).expect("force output materialization");
    assert!(
        run(&["--offline", "build"]).status.success(),
        "promoted object works offline"
    );
    assert_eq!(fs::read(&out).expect("offline result"), expected);
    assert_eq!(
        replica.requests.lock().expect("replica request log").len(),
        2
    );

    for (namespace, builder, digest) in [
        ("elsewhere", "ci", pin.clone()),
        ("integration", "different-builder", pin.clone()),
        ("integration", "ci", "0".repeat(64)),
    ] {
        pin_policy(namespace, builder, &digest);
        let rejected = run(&["check"]);
        assert!(
            !rejected.status.success(),
            "untrusted mapping reached checker: {rejected:?}"
        );
        assert_eq!(
            replica
                .requests
                .lock()
                .expect("replica request log")
                .last()
                .expect("catalog request"),
            "/catalog.json"
        );
    }
    fs::rename(saved_sources, local_sources).expect("restore trusted inputs");
    let recovered = run(&build);
    assert!(recovered.status.success(), "{recovered:?}");
    assert_eq!(fs::read(&out).expect("trusted local rebuild"), expected);

    pin_policy("integration", "ci", &pin);
    let lock = reader.join("app/flick.lock");
    let changed = HASH.replace('4', "5");
    fs::write(
        &lock,
        fs::read_to_string(&lock)
            .expect("A lock")
            .replace(HASH, &changed),
    )
    .expect("B lock");
    let package = reader.join("store").join(&changed);
    fs::rename(reader.join("store").join(HASH), &package).expect("B source package");
    fs::write(
        package.join("lib/src/Geo/Shift.fl"),
        SHIFT.replace("1.0", "7.0"),
    )
    .expect("changed source");
    let branch = run(&build);
    assert!(branch.status.success(), "{branch:?}");
    assert_ne!(
        fs::read(&out).expect("B output"),
        expected,
        "changed read cannot reuse A's action"
    );
}
