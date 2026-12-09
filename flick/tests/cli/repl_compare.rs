//! CLI integration tests for `flick repl` `:compare` (`#1018`).
//!
//! Verifies end-to-end through the real `flick` binary:
//! 1. `:compare` with plain-data `let!` (reading a file once) passes the value
//!    as a literal without re-running the earlier `let!` effect, prints aligned
//!    rows across backends (`vm`, `js`, and `go` with separate replay build time),
//!    and exits 0 when backends agree.
//! 2. `:compare` refuses expressions depending on a non-data `let!` (such as a
//!    `Ref` or closure) naming the binding, type, and phrase.
//! 3. `:compare --pure` refuses effectful expressions before execution.
//! 4. Disagreement across backends highlights `DIFF` in the comparison table
//!    and exits non-zero in `--eval` mode.

use std::env;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn unique_temp_dir(label: &str) -> PathBuf {
    let id = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-cli-compare-{label}-{}-{id}", process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_repl_eval(evals: &[&str], extra_path: Option<&Path>) -> Output {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
    cmd.arg("repl");
    for phrase in evals {
        cmd.arg("--eval").arg(phrase);
    }
    cmd.current_dir(&repo);
    if let Some(prefix) = extra_path {
        let base_path = env::var_os("PATH").unwrap_or_default();
        let mut paths = vec![prefix.to_path_buf()];
        paths.extend(env::split_paths(&base_path));
        let joined = env::join_paths(paths).expect("join PATH");
        cmd.env("PATH", joined);
    }
    cmd.output().expect("run flick repl")
}

#[test]
#[ignore = "needs Node, the installed runtime, and Go"]
fn repl_compare_reuses_plain_data_let_bang_without_rerunning_effect_and_shows_replay_build_time() {
    let let_bang = "let! text = task { Platform.stdout_line \"read-once\"; \"hello compare\" }";
    let out = run_repl_eval(
        &[
            "import Platform",
            let_bang,
            ":compare --backends vm,js,go String.length text",
        ],
        None,
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);

    assert!(
        out.status.success(),
        "expected :compare agreement to exit 0\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert_eq!(
        stdout.matches("read-once").count(),
        1,
        "let! effect must execute exactly once, not once per compared backend:\n{stdout}"
    );
    assert!(
        stdout.contains("BACKEND"),
        "expected table header:\n{stdout}"
    );
    assert!(stdout.contains("vm"), "expected vm row:\n{stdout}");
    assert!(stdout.contains("js"), "expected js row:\n{stdout}");
    assert!(stdout.contains("go"), "expected go row:\n{stdout}");
    assert!(
        stdout.contains("13 : Int"),
        "expected formatted length `13 : Int`:\n{stdout}"
    );
    assert!(
        stdout.contains("(build "),
        "expected separate replay build time on go row:\n{stdout}"
    );
    assert!(
        !stdout.contains("DIFF"),
        "agreeing backends must not show DIFF:\n{stdout}"
    );
}

#[test]
fn repl_compare_refuses_non_data_let_bang_naming_binding_type_and_phrase() {
    let out = run_repl_eval(
        &[
            "import Ref",
            "let! cell = Ref.make 42",
            ":compare --backends vm,js Ref.get cell",
        ],
        None,
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);

    assert_eq!(
        out.status.code(),
        Some(1),
        "non-data let! refusal must exit 1\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stderr.contains("cannot compare: cell (Ref Int) from phrase 2 is a mutable Ref"),
        "expected exact non-data refusal naming binding, type, phrase, and reason:\n{stderr}"
    );
}

#[test]
fn repl_compare_pure_refuses_effectful_expression_before_execution() {
    let out = run_repl_eval(
        &[
            "import Platform",
            ":compare --pure --backends vm,js Platform.stdout_line \"must-not-print\"",
        ],
        None,
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);

    assert_eq!(
        out.status.code(),
        Some(1),
        "--pure refusal must exit 1\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stderr.contains("cannot compare with `--pure`"),
        "expected --pure refusal in stderr:\n{stderr}"
    );
    assert!(
        !stdout.contains("must-not-print"),
        "effectful expression must not run when refused by --pure:\n{stdout}"
    );
}

#[cfg(unix)]
const CBOR_MISMATCH_SHIM: &str = r#"
const encUint = (major, n) => {
  if (n < 24) return Buffer.from([(major << 5) | n]);
  if (n < 256) return Buffer.from([(major << 5) | 24, n]);
  const b = Buffer.alloc(3);
  b[0] = (major << 5) | 25;
  b.writeUInt16BE(n, 1);
  return b;
};
const enc = (v) => {
  if (typeof v === "number") return encUint(0, v);
  if (typeof v === "string") {
    const s = Buffer.from(v, "utf8");
    return Buffer.concat([encUint(3, s.length), s]);
  }
  const entries = Object.entries(v);
  const parts = [encUint(5, entries.length)];
  for (const [k, val] of entries) {
    parts.push(enc(k), enc(val));
  }
  return Buffer.concat(parts);
};
const send = (obj) => {
  const body = enc(obj);
  const hdr = Buffer.alloc(4);
  hdr.writeUInt32BE(body.length, 0);
  process.stdout.write(Buffer.concat([hdr, body]));
};
let buf = Buffer.alloc(0);
process.stdin.on("data", (chunk) => {
  buf = Buffer.concat([buf, chunk]);
  while (buf.length >= 4) {
    const len = buf.readUInt32BE(0);
    if (buf.length < 4 + len) break;
    const frame = buf.subarray(4, 4 + len);
    buf = buf.subarray(4 + len);
    const text = frame.toString("latin1");
    if (text.includes("hello")) {
      send({ op: "ready", protocol_version: 1, capability: "live" });
    } else if (text.includes("load")) {
      send({ op: "loaded", phrase_id: 1 });
    } else if (text.includes("eval")) {
      send({
        op: "result",
        phrase_id: 1,
        outcome: { status: "value", value: { kind: "number", text: "999" } },
        stdout: "",
        stderr: "",
        elapsed_ms: 1,
      });
    } else if (text.includes("shutdown")) {
      process.exit(0);
    }
  }
});
"#;

#[cfg(unix)]
#[test]
fn repl_compare_highlights_mismatch_and_exits_nonzero_in_eval_mode() {
    let real_node = env::split_paths(&env::var_os("PATH").unwrap_or_default())
        .map(|dir| dir.join("node"))
        .find(|p| p.is_file())
        .expect("node on PATH");
    let shim_dir = unique_temp_dir("mismatch-shim");
    let cbor_js = shim_dir.join("cbor_shim.mjs");
    let node_shim = shim_dir.join("node");
    fs::write(&cbor_js, CBOR_MISMATCH_SHIM).expect("write cbor mismatch shim");
    let wrapper = format!(
        "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then exec \"{}\" --version; fi\nexec \"{}\" \"{}\"\n",
        real_node.display(),
        real_node.display(),
        cbor_js.display()
    );
    fs::write(&node_shim, wrapper).expect("write node mismatch shim");
    let mut perms = fs::metadata(&node_shim).expect("stat shim").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&node_shim, perms).expect("chmod shim");

    let out = run_repl_eval(&[":compare --backends vm,js 40 + 2"], Some(&shim_dir));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let _ = fs::remove_dir_all(&shim_dir);

    assert_eq!(
        out.status.code(),
        Some(1),
        "disagreeing backends must exit non-zero in --eval mode\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("42 : Int"),
        "expected vm value 42 : Int:\n{stdout}"
    );
    assert!(
        stdout.contains("999 : Int"),
        "expected js shim value 999 : Int:\n{stdout}"
    );
    assert!(
        stdout.contains("DIFF"),
        "expected DIFF marker on mismatch row:\n{stdout}"
    );
    assert!(
        stdout.contains("difference detected across backends"),
        "expected diff summary line:\n{stdout}"
    );
    assert!(
        stderr.contains("backends disagreed"),
        "expected stderr disagreement notice:\n{stderr}"
    );
}
