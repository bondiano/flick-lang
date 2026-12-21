//! An online installation must retain enough input to rebuild a released source guest offline.

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{self, Command},
};

use flick_core::project::{config::OFFICIAL_REPOSITORY, lock::Lock, store};
use flick_core::source::FileId;
use flick_wit::builtin;
use sha2::{Digest, Sha256};

use super::{
    IMPLICIT_PACKAGES, official_release, project, released, released_dependency, serve_once,
};

/// Publish a real source archive at a one-shot loopback URL.
fn publish(package: &Path, scratch: &Path) -> String {
    let output = released(
        package,
        &scratch.join("publisher-store"),
        &[
            "--offline",
            "pack",
            "--target",
            "vm",
            "--out-dir",
            scratch.join("dist").to_str().expect("path"),
        ],
    );
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("pack output");
    let (digest, file) = stdout
        .trim()
        .split_once("  ")
        .expect("archive digest and path");
    let url = serve_once(fs::read(file).expect("published archive"));
    format!("{{ url = \"{url}\", sha256 = \"{digest}\" }}")
}

/// The scratch root, and the local copy of the official repository that
/// releases the official packages.
fn publish_guest(repo: &Path) -> (PathBuf, PathBuf) {
    let scratch = env::temp_dir().join(format!("flick-fetched-source-plugin-{}", process::id()));
    let root = project(
        scratch.to_str().expect("scratch directory"),
        &[
            (
                "app/src/App.fl",
                "module App exposing (hello)\n\nimport Example exposing (plugin sample)\n\nhello : String\nlet hello = sample { }\n",
            ),
            (
                "library/src/Example.fl",
                "module Example exposing (version)\n\nversion : Int\nlet version = 1\n",
            ),
            (
                "library/flick.toml",
                "schema-version = 1\n[package]\nname = \"example\"\nversion = \"1.0.0\"\nplugin = \"dist/example.wasm\"\nplugin-source = \"author\"\n[project]\nkind = \"lib\"\n",
            ),
            (
                "library/author/src/Guest/Hooks.fl",
                r#"module Guest.Hooks exposing (metadata, expand)

import Bytes
import Plugin.Bindings as B
import Plugin.Quote as Q
import Plugin.Source as S

metadata : Unit -> B.PluginMetadata
let metadata () = {
  heads = [{ head = "sample"; module_ = "Example"; bare = false; declarations = []; named = false; top = false; bracket_args = false }]
  derives = []
  watch = []
  own_codes = []
  attributes = []
  projections = []
}

expand : B.Block -> Bytes.Bytes -> Result (List B.Diagnostic) B.Arena
let expand block _ = Ok (Q.finish (Q.text (S.whole block) "published" Q.empty))
"#,
            ),
        ],
    );
    // Official packages are trusted only as releases of the official repository.
    let official = official_release().to_path_buf();
    let implicit: String = IMPLICIT_PACKAGES
        .iter()
        .map(|name| released_dependency(name))
        .collect();
    let sdk = publish(&repo.join("packages/plugin-sdk"), &root);
    let author = root.join("library/author");
    fs::write(author.join("flick.toml"), format!("schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"wasm/component\"\n[target.wasm]\nworld = \"plugin\"\n[dependencies]\nplugin-sdk = {sdk}\n{implicit}")).expect("author manifest");
    let (resolve, world) = builtin::world("plugin").expect("plugin world");
    let entry = flick_wit::plugin_entry(
        &resolve,
        world,
        "Guest.Entry",
        "Guest.Hooks",
        &["metadata".into(), "expand".into()],
    )
    .expect("entry module");
    fs::write(author.join("src/Guest/Entry.fl"), entry).expect("entry");
    let plugin = publish(&root.join("library"), &root);
    fs::remove_dir_all(root.join("library")).expect("withdraw the publisher checkout");
    let app = root.join("app");
    fs::write(
        app.join("flick.toml"),
        format!(
            "schema-version = 1\n[project]\nkind = \"lib\"\n[dependencies]\nexample = {plugin}\n{implicit}"
        ),
    )
    .expect("consumer manifest");

    (root, official)
}

fn publish_backends(repo: &Path, root: &Path) -> PathBuf {
    let release = root.join("release");
    fs::create_dir(&release).expect("release directory");
    let entries = ["js", "wasm"].map(|target| {
        let package = repo.join("backends").join(target).join("package");
        let metadata: serde_json::Value = serde_json::from_slice(
            &fs::read(package.join("backend.json")).expect("backend metadata"),
        )
        .expect("backend pin");
        let asset = release.join(format!("{target}.wasm"));
        fs::copy(package.join("component.wasm"), &asset).expect("release asset");
        serde_json::json!({
            "id": metadata["identity"]["id"],
            "version": metadata["identity"]["version"],
            "sha256": metadata["sha256"],
            "backend_api": metadata["backend_api"],
            "ir": metadata["ir"],
            "url": asset,
        })
    });
    let index = release.join("backends.json");
    fs::write(&index, serde_json::json!({"backends": entries}).to_string()).expect("release index");
    index
}

#[test]
fn fetched_source_plugin_rebuilds_from_the_locked_sdk_and_seed_offline() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let (root, official) = publish_guest(&repo);
    let app = root.join("app");
    let index = publish_backends(&repo, &root);
    let asset = root.join("release/wasm.wasm");
    let seed_digest = format!(
        "{:x}",
        Sha256::digest(fs::read(&asset).expect("seed release"))
    );
    let storage = root.join("consumer-store");
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_flick"))
            .current_dir(&app)
            .args(args)
            .env("GIT_ALLOW_PROTOCOL", "file")
            .env("FLICK_STORE", &storage)
            .env("FLICK_BACKENDS_INDEX", &index)
            .env("XDG_CACHE_HOME", root.join("consumer-cache"))
            .env_remove("FLICK_STD_PATH")
            .env("GIT_CONFIG_COUNT", "1")
            .env(
                "GIT_CONFIG_KEY_0",
                format!("url.file://{}.insteadOf", official.display()),
            )
            .env("GIT_CONFIG_VALUE_0", OFFICIAL_REPOSITORY)
            .env("FLICK_PLUGIN_TRACE", root.join("trace"))
            .output()
            .expect("flick runs");
        assert!(
            out.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    };
    run(&["install"]);
    let lock_text = fs::read_to_string(app.join("flick.lock")).expect("consumer lock");
    let lock = Lock::parse(&lock_text, FileId::default()).expect("valid lock");
    assert_eq!(lock.packages.len(), IMPLICIT_PACKAGES.len() + 2);
    assert!(lock.packages.iter().any(|p| p.name == "plugin-sdk"));
    let library = lock
        .packages
        .iter()
        .find(|p| p.name == "example")
        .expect("published package")
        .dir(&storage);
    let backend = lock
        .backends
        .iter()
        .find(|backend| backend.id == "flick/wasm")
        .expect("seed pin");
    assert_eq!(backend.sha256, seed_digest);
    assert_eq!(Path::new(&backend.url), asset);
    let [guest] = lock.plugins.as_slice() else {
        panic!("one guest pin")
    };
    assert_eq!(guest.component, "package+example/dist/example.wasm");
    assert!(!library.join("dist/example.wasm").exists());
    let component = store::plugin_component(&storage, &guest.checksum).expect("cached plugin");
    let expected = fs::read(&component).expect("compiled guest");
    assert_eq!(
        guest.checksum,
        format!("sha256:{:x}", Sha256::digest(&expected))
    );

    fs::remove_dir_all(root.join("release")).expect("withdraw index and release assets");
    fs::remove_file(&component).expect("force guest recovery");
    fs::remove_dir_all(storage.join("plugin-builds")).expect("force fresh compile");
    run(&["install", "--locked", "--offline"]);
    assert_eq!(fs::read(&component).expect("rebuilt guest"), expected);
    assert_eq!(
        fs::read_to_string(app.join("flick.lock")).expect("lock"),
        lock_text
    );
    run(&["--offline", "check"]);
    assert!(
        fs::read_to_string(root.join("trace"))
            .expect("guest calls")
            .contains("expand")
    );
    for path in [
        "author/flick.lock",
        "author/.flick",
        "author/dist",
        "dist/example.wasm",
    ] {
        assert!(
            !library.join(path).exists(),
            "unexpected fetched source change: {path}"
        );
    }
    fs::remove_dir_all(root).expect("remove installation fixture");
}
