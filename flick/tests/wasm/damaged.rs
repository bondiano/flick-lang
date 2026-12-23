//! A saved result of a plugin whose bytes changed but still decode, one cut
//! short and one saved under another call's key: the plugin is called again.

use std::fs;
use std::path::PathBuf;

use super::{MAIN, app, flick, trace};

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn a_damaged_plugin_result_is_made_again() {
    let root = app("plugins-damaged", MAIN);
    let build = || {
        // the build and module caches would answer before the plugin's
        let _ = fs::remove_dir_all(root.join("app/.flick"));
        let _ = fs::remove_dir_all(root.join("app/dist"));
        let _ = fs::remove_dir_all(root.join("cache/flick/modules"));
        let _ = fs::remove_file(root.join("trace"));
        let out = flick(&root, &["build", "--timings"]);
        let log = String::from_utf8(out.stderr).expect("utf-8 stderr");
        assert!(out.status.success(), "{log}");
        let js = fs::read_to_string(root.join("app/dist/App/Main.js")).expect("built JS");
        (js, trace(&root).len(), log)
    };
    let (clean, calls, _) = build();
    assert!(calls > 0);
    let (warm, calls, log) = build();
    assert_eq!((&warm, calls), (&clean, 0), "{log}");

    let mut entries: Vec<PathBuf> = fs::read_dir(root.join("cache/flick/plugins"))
        .expect("saved results")
        .map(|entry| entry.expect("an entry").path())
        .collect();
    entries.sort();
    let whole: Vec<Vec<u8>> = (entries.iter())
        .map(|path| fs::read(path).expect("saved"))
        .collect();
    // `blocks`, how many blocks the plugin saw, in the saved expansion
    let count = b"\"Number\":1.0";
    let mut changed = whole.clone();
    let digit = (changed.iter_mut())
        .find_map(|bytes| {
            let at = bytes.windows(count.len()).position(|w| w == count)?;
            bytes.get_mut(at + count.len() - 3)
        })
        .expect("the saved expansion");
    *digit = b'9';
    let cut = (whole.iter())
        .map(|bytes| bytes[..bytes.len() - 1].to_vec())
        .collect();
    let mut misfiled = whole.clone();
    misfiled.rotate_left(1);
    for (what, damaged) in [
        ("changed", changed),
        ("cut short", cut),
        ("misfiled", misfiled),
    ] {
        for (path, bytes) in entries.iter().zip(&damaged) {
            fs::write(path, bytes).expect("a damaged entry");
        }
        let (js, calls, log) = build();
        assert_eq!(js, clean, "{what}: {log}");
        assert!(calls > 0, "{what}: {log}");
        for (n, path) in entries.iter().enumerate() {
            let name = path.file_name().expect("a name").to_string_lossy();
            let rejected = format!(
                "Rejected as damaged: plugin-result-v1 {name}: its checksum does not match"
            );
            let is_damaged = damaged[n] != whole[n];
            assert_eq!(
                log.contains(&rejected),
                is_damaged,
                "{what}: {rejected}\n{log}"
            );
            assert_eq!(
                fs::read(path).expect("saved"),
                whole[n],
                "{what}: saved anew"
            );
        }
    }
}
