//! Integration tests for the bounded local compiler session (`#2553`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use std::{env, fs, process, thread};

use super::{SessionResponse, client, server};

fn wait_for_socket(socket: &Path) {
    let deadline = Instant::now() + Duration::from_secs(10);
    while Instant::now() < deadline {
        if client::status(socket).is_ok() {
            return;
        }
        thread::sleep(Duration::from_millis(15));
    }
    panic!("session socket {} did not become ready", socket.display());
}

#[test]
fn session_reuses_cache_isolates_editor_overlays_and_stops_cleanly() {
    let root = env::temp_dir().join(format!("flick-session-test-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(root.join("src/App")).expect("src dir");
    fs::write(
        root.join("flick.toml"),
        "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n",
    )
    .expect("manifest");
    let helper = root.join("src/App/Helper.fl");
    let main = root.join("src/App/Main.fl");
    fs::write(
        &helper,
        "module App.Helper exposing (calc)\ncalc : Int -> Int\nlet calc x = x + 1\n",
    )
    .expect("helper");
    fs::write(
        &main,
        "module App.Main exposing (main)\nimport App.Helper\nmain : Unit -> Unit\nlet main () = ignore (App.Helper.calc 41)\n",
    )
    .expect("main");

    let socket = root.join("session.sock");
    let sock_for_server = socket.clone();
    let handle = thread::spawn(move || server::serve(&sock_for_server, 30, 4));
    wait_for_socket(&socket);

    // 1. Clean disk check succeeds via warm session.
    let ok = client::run_with_overlays(
        &socket,
        root.clone(),
        vec!["flick".into(), "check".into()],
        BTreeMap::new(),
    )
    .expect("disk check 1");
    assert!(
        matches!(
            ok,
            SessionResponse::Completed {
                exit_code: 0,
                served_by_session: true,
                ..
            }
        ),
        "expected clean disk check, got {ok:?}"
    );

    // 2. Unsaved broken editor overlay reports type error without touching disk or disk cache!
    let mut overlays = BTreeMap::new();
    overlays.insert(
        PathBuf::from("src/App/Helper.fl"),
        "module App.Helper exposing (calc)\ncalc : Int -> Int\nlet calc x = \"broken\"\n".into(),
    );
    let broken = client::run_with_overlays(
        &socket,
        root.clone(),
        vec!["flick".into(), "check".into()],
        overlays,
    )
    .expect("overlay check");
    assert!(
        matches!(broken, SessionResponse::Completed { exit_code, .. } if exit_code != 0),
        "expected overlay error, got {broken:?}"
    );

    // 3. Subsequent disk check still passes cleanly (editor overlay never leaked into disk cache!).
    let ok2 = client::run_with_overlays(
        &socket,
        root.clone(),
        vec!["flick".into(), "check".into()],
        BTreeMap::new(),
    )
    .expect("disk check 2");
    assert!(
        matches!(
            ok2,
            SessionResponse::Completed {
                exit_code: 0,
                served_by_session: true,
                ..
            }
        ),
        "disk check after overlay must stay clean, got {ok2:?}"
    );

    // 4. Status reflects bounded state and request count.
    let status = client::status(&socket).expect("status");
    assert_eq!(status.requests_served, 3);
    assert_eq!(status.cached_projects, 1);
    assert_eq!(status.max_projects, 4);

    // 5. Graceful shutdown removes socket and exits cleanly.
    client::stop(&socket).expect("stop");
    let _ = handle.join();
    assert!(!socket.exists(), "socket should be removed on shutdown");

    // 6. Missing session falls back to `None` cleanly.
    assert!(client::try_execute(&socket, &[]).is_none());

    let _ = fs::remove_dir_all(&root);
}
