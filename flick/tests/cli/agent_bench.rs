//! `tools/agent-bench`: the same edits with more and more help from Flick end
//! right, in as many turns as its README says.

use std::path::Path;
use std::process::Command;

#[test]
fn the_benchmark_of_agents_ends_right_in_every_mode() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = Command::new("node")
        .args(["--test", "tools/agent-bench/index.test.mjs"])
        .current_dir(root)
        .env("FLICK_BIN", env!("CARGO_BIN_EXE_flick"))
        .output()
        .expect("node");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );
}
