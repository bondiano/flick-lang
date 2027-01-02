use std::fs;
use std::path::Path;

use serde_json::Value;
use sha2::{Digest, Sha256};

use super::{APP, MAIN, flick_in, project};
use crate::common::files_under;

/// What a run of the JavaScript program in `dir` logs as its identity: the
/// paths and digests of its modules and of the manifest of its build.
fn identity(dir: &Path) -> String {
    let digest = |bytes: &[u8]| format!("{:x}", Sha256::digest(bytes));
    let mut files: Vec<_> = (files_under(dir).iter())
        .map(|file| {
            let path = file.strip_prefix(dir).expect("a built file");
            path.to_str().expect("a UTF-8 path").replace('\\', "/")
        })
        .filter(|path| path.ends_with(".js") || path == ".flick-backend.cbor")
        .collect();
    files.sort();
    let all: String = (files.iter())
        .map(|path| {
            let bytes = fs::read(dir.join(path)).expect("a built file");
            format!("{path}\0{}", digest(&bytes))
        })
        .collect();
    digest(all.as_bytes())
}

#[test]
fn a_fresh_build_reports_the_run_of_the_files_it_writes() {
    let dir = project(
        "build_memory_identity",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN)],
    );
    flick_in(&dir, &["build", "--target", "js"]);
    let artifact = identity(&dir.join("dist"));
    let log =
        format!(r#"{{"schema":1,"target":"js","artifact":"{artifact}","peaks":{{"buffers":7}}}}"#);
    fs::write(dir.join("run.json"), log).expect("the log of a run");
    // another manifest, so nothing of the first build is restored
    let measured = format!("{APP}\n[target.js.memory]\nversion = 1\nmeasured = \"run.json\"\n");
    fs::write(dir.join("flick.toml"), measured).expect("a manifest");
    for build in ["fresh", "restored"] {
        let out = flick_in(&dir, &["build", "--target", "js", "--memory-report=json"]);
        let report: Value = serde_json::from_slice(&out.stdout).expect("a report is JSON");
        let figures = &report["programs"][0]["figures"];
        let peak = (figures.as_array().into_iter().flatten())
            .find(|figure| figure["name"] == "buffers at most");
        assert_eq!(
            peak.map(|it| &it["bytes"]),
            Some(&Value::from(7)),
            "{build}: {report}"
        );
    }
}
