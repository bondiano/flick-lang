//! Source-only, content-pinned and prebuilt publications run through the normal CLI.

use flick_wit::builtin;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use flick_core::project::{lock::Lock, store};
use flick_core::source::FileId;
use sha2::{Digest, Sha256};

use super::project;

const LIB: &str = "schema-version = 1\n[package]\nname = \"hello\"\nversion = \"1.0.0\"\nplugin = \"hello.wasm\"\n[project]\nkind = \"lib\"\n";
const SOURCE: &str = r#"module Hello.Guest exposing (expand, metadata)

import Bytes
import Plugin.Bindings as B
import Plugin.Quote as Q
import Plugin.Source as S

metadata : Unit -> B.PluginMetadata
let metadata () = {
  heads = [{ head = "hello"; module_ = "Hello"; bare = false; declarations = []; named = false; top = false; bracket_args = false }]
  derives = []
  watch = []
  own_codes = []
  attributes = []
  projections = []
}

expand : B.Block -> Bytes.Bytes -> Result (List B.Diagnostic) B.Arena
let expand block _ = Ok (Q.finish (Q.text (S.whole block) "first" Q.empty))
"#;

fn source_project(name: &str, overrides: &[&str], implementation: &str) -> PathBuf {
    let (resolve, world) = builtin::world("plugin").expect("plugin WIT");
    let hooks = overrides
        .iter()
        .map(|name| (*name).to_owned())
        .collect::<Vec<_>>();
    let entry = flick_wit::plugin_entry(&resolve, world, "Guest", "Hello.Guest", &hooks)
        .expect("plugin entry");
    let sdk = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../packages/plugin-sdk")
        .canonicalize()
        .expect("SDK checkout");
    let author = format!(
        "schema-version = 1\n[package]\nname = \"hello\"\nversion = \"1.0.0\"\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"wasm/component\"\n[target.wasm]\nworld = \"plugin\"\n[dependencies]\nplugin-sdk = {{ path = '{}' }}\nstd = \"{}\"\n",
        sdk.display(),
        env!("CARGO_PKG_VERSION")
    );
    let library = LIB.replace("[project]", "plugin-source = \"author\"\n[project]");
    project(
        name,
        &[
            (
                "app/flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n[dependencies]\nhello = { path = \"../library\" }\n",
            ),
            (
                "app/src/App.fl",
                "module App exposing (greeting)\n\nimport Hello exposing (plugin hello)\n\ngreeting : String\nlet greeting = hello { }\n",
            ),
            ("library/flick.toml", &library),
            (
                "library/src/Hello.fl",
                "module Hello exposing (version)\n\nversion : Int\nlet version = 1\n",
            ),
            ("library/author/flick.toml", &author),
            ("library/author/src/Guest.fl", &entry),
            ("library/author/src/Hello/Guest.fl", implementation),
        ],
    )
}

fn run(root: &Path, project: &str, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .current_dir(root.join(project))
        .env("FLICK_STORE", root.join("store"))
        .env("XDG_CACHE_HOME", root.join("cache"))
        .env(
            "FLICK_STD_PATH",
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std"),
        )
        .args(["--offline"])
        .args(args)
        .output()
        .expect("flick")
}

fn success(out: &Output) {
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn refuses(out: &Output, message: &str) {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && stderr.contains(message),
        "expected {message:?}: {stderr}"
    );
}

fn assert_greeting(root: &Path, expected: &str) {
    let expanded = run(root, "app", &["expand"]);
    success(&expanded);
    let text = String::from_utf8(expanded.stdout).expect("UTF-8 expansion");
    let (_, generated) = text.split_once(": plugin `hello`\n").expect("hello block");
    assert_eq!(generated.trim(), format!("\"{expected}\""));
}

fn cached(root: &Path) -> PathBuf {
    let lock = fs::read_to_string(root.join("app/flick.lock")).expect("installed lock");
    let lock = Lock::parse(&lock, FileId::default()).expect("valid lock");
    let [plugin] = lock.plugins.as_slice() else {
        panic!("one plugin")
    };
    store::plugin_component(&root.join("store"), &plugin.checksum).expect("pinned digest")
}

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn source_and_prebuilt_plugins_work_locked_offline_and_validate_the_bytes_used() {
    let root = source_project("authored-install", &["metadata", "expand"], SOURCE);
    let lib = root.join("library");
    let author = lib.join("author");
    let published = lib.join("hello.wasm");
    success(&run(&root, "app", &["install"]));
    assert!(
        !author.join(".flick").exists(),
        "package sources stay immutable"
    );
    let old = cached(&root);
    let original = fs::read(&old).expect("first component");
    assert!(!published.exists());
    success(&run(&root, "app", &["install", "--locked"]));
    success(&run(&root, "app", &["check"]));
    assert_greeting(&root, "first");

    let source = author.join("src/Hello/Guest.fl");
    fs::write(&source, SOURCE.replace("\"first\"", "\"second\""))
        .expect("change the source greeting");
    refuses(
        &run(&root, "app", &["install", "--locked"]),
        "digest mismatch",
    );
    assert_eq!(cached(&root), old);
    success(&run(&root, "app", &["install"]));
    let current = cached(&root);
    assert_ne!(old, current);
    assert_eq!(
        fs::read(&old).expect("read original cached guest"),
        original
    );
    let bytes = fs::read(&current).expect("read rebuilt guest");
    fs::rename(&author, lib.join("retired")).expect("retire guest sources");
    success(&run(&root, "app", &["install", "--locked"]));
    success(&run(&root, "app", &["check"]));
    assert_greeting(&root, "second");
    fs::write(&current, &original).expect("replace cached guest with original bytes");
    refuses(&run(&root, "app", &["check"]), "digest mismatch");
    fs::write(&current, &bytes).expect("restore rebuilt guest");

    let pin = format!("{:x}", Sha256::digest(&bytes));
    fs::write(
        lib.join("flick.toml"),
        LIB.replace(
            "[project]",
            &format!("plugin-sha256 = \"{pin}\"\n[project]"),
        ),
    )
    .expect("pin the prebuilt guest");
    fs::write(&published, &bytes).expect("publish rebuilt guest");
    success(&run(&root, "app", &["install", "--locked"]));
    success(&run(&root, "app", &["check"]));
    assert_greeting(&root, "second");
    fs::write(&published, &original).expect("replace published guest with original bytes");
    refuses(
        &run(&root, "app", &["install", "--locked"]),
        "digest mismatch",
    );
    refuses(&run(&root, "app", &["check"]), "digest mismatch");

    let unrelated = wat::parse_str("(component)").expect("valid empty component");
    let other_pin = format!("{:x}", Sha256::digest(&unrelated));
    fs::write(&published, unrelated).expect("publish unrelated guest");
    fs::write(
        lib.join("flick.toml"),
        LIB.replace(
            "[project]",
            &format!("plugin-sha256 = \"{other_pin}\"\n[project]"),
        ),
    )
    .expect("pin unrelated guest");
    refuses(
        &run(&root, "app", &["install"]),
        "incompatible with flick:plugin",
    );
}

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn both_check_and_build_require_the_authors_net_grant() {
    let source = r#"module Hello.Guest exposing (expand)

import Bytes
import Plugin.Bindings as B
import Plugin.Defaults as Defaults
import Plugin.Quote as Q
import Plugin.Source as S

expand : B.Block -> Bytes.Bytes ->{B.Fetch} Result (List B.Diagnostic) B.Arena
let expand block state =
  request : B.Request
  let request = { method = "GET"; url = "https://example.invalid"; headers = []; body = Bytes.empty }
  match B.compiler_fetch request with
  | Err _ -> Defaults.expand block state
  | Ok _ -> Ok (Q.finish (Q.text (S.whole block) "granted" Q.empty))
"#;
    let root = source_project("authored-permission", &["expand=Fetch"], source);
    for command in ["check", "build"] {
        let out = run(&root, "library/author", &[command]);
        refuses(&out, "requires a net permission");
        assert!(String::from_utf8_lossy(&out.stderr).contains(".fl"));
    }
    let file = root.join("library/author/flick.toml");
    let manifest = fs::read_to_string(&file).expect("read plugin author manifest");
    fs::write(
        file,
        format!("{manifest}\n[plugins.hello]\nnet = [\"example.invalid\"]\n"),
    )
    .expect("grant fetch permission");
    success(&run(&root, "library/author", &["build"]));
}
