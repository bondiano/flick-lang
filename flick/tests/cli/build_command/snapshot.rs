use std::fs::{self, File};
use std::io::{BufRead, BufReader, Read};
use std::process::{Command, Stdio};

use sha2::{Digest, Sha256};

use super::{APP, MAIN, project};

#[test]
fn a_paused_build_cannot_publish_after_its_inputs_change() {
    let dir = project(
        "build_snapshot",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN)],
    );
    let cache = dir.with_extension("snapshot-cache");
    let source = dir.join("src/App/Main.fl");
    let dist = dir.join("dist");
    let output = dist.join("App/Main.js");
    let build = || {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
        cmd.arg("build")
            .current_dir(&dir)
            .env("XDG_CACHE_HOME", &cache)
            .env("NO_COLOR", "1");
        cmd
    };
    let run = || {
        let out = build().output().expect("build");
        assert!(out.status.success(), "{out:?}");
    };
    run();
    let original = fs::read(&output).expect("published A");
    let lock_name = format!(
        "{:x}.lock",
        Sha256::digest(
            fs::canonicalize(&dist)
                .expect("dist")
                .as_os_str()
                .as_encoded_bytes()
        )
    );
    let lock = File::options()
        .write(true)
        .open(cache.join("flick/publish").join(lock_name))
        .expect("publication lock");
    for cached in [false, true] {
        let pending = MAIN.replace("hi", if cached { "cached" } else { "fresh" });
        fs::write(&source, &pending).expect("B");
        if cached {
            run();
            fs::write(&source, MAIN).expect("A");
            run();
            fs::write(&source, &pending).expect("B");
        }
        lock.lock().expect("hold publication");
        let mut old = build()
            .stderr(Stdio::piped())
            .spawn()
            .expect("paused build");
        let mut log = BufReader::new(old.stderr.take().expect("stderr"));
        let mut text = String::new();
        loop {
            let from = text.len();
            assert!(
                log.read_line(&mut text).expect("build progress") > 0,
                "{text}"
            );
            if text[from..].contains("Writing artifacts") {
                break;
            }
        }
        assert_eq!(
            text.contains("Restoring cached artifacts"),
            cached,
            "{text}"
        );
        fs::write(&source, MAIN.replace("hi", "current")).expect("C while publication is paused");
        lock.unlock().expect("release publication");
        log.read_to_string(&mut text)
            .expect("remaining diagnostics");
        assert!(
            !old.wait().expect("paused build").success(),
            "stale snapshot published: {text}"
        );
        assert!(text.contains("inputs changed"), "{text}");
        assert_eq!(fs::read(&output).expect("retained output"), original);
        run();
        assert!(fs::read_to_string(&output).expect("C").contains("current"));
        fs::write(&source, MAIN).expect("A");
        run();
    }
}
