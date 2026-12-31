//! A machine of a fetched package, used after the sources of the package are
//! gone: what a consumer needs is in the saved artifacts.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use flick_core::build::go::executable;
use flick_core::build::runner_path;
use flick_core::project::config::MAIN_ENTRY;

const HASH: &str = "b1b2c3d4e5f6a7b8c9d0e1f2a3b4c5d6e7f8a9b0c1d2e3f4a5b6c7d8e9f0a1b2";

const UPLOAD: &str = "module Store.Upload exposing (
  Event(..), Path, Phase(..), State, initial, model, observe, paths, step,
)

import Machine exposing (plugin machine)

let fits bytes count = count > 0 && count <= 4 - bytes

machine Upload {
  data { bytes : Int }
  initial Writing { bytes = 0 }
  state Writing | Sealed
  terminal Published
  event Append { count : Int } | Seal | Publish

  on Writing + Append { count } when fits data.bytes count
    -> stay { bytes = data.bytes + count }
  on Writing + Seal when data.bytes > 0 -> Sealed
  on Sealed + Publish -> Published
  otherwise reject
}
";

const MAIN: &str = "module App.Main exposing (main)

import Host
import Machine exposing (Walk(..))
import Platform
import Store.Upload as Upload

publication : Int -> Upload.Path \"Writing\" \"Published\"
let publication count =
  Upload.paths.writing_append { count }
  |> Machine.then_ _ Upload.paths.writing_seal
  |> Machine.then_ _ Upload.paths.sealed_publish

let walked count =
  match Machine.walk Upload.model (publication count) Upload.initial with
  | Reached state _ -> \"published \\{show (Upload.observe state).bytes}\"
  | Stopped state _ _ -> \"stopped at \\{show (Upload.observe state).bytes}\"
  | Elsewhere -> \"elsewhere\"

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line \"\\{walked 2}, \\{walked 5}\"
";

#[test]
#[ignore = "needs Node and Go; run `just e2e-tests`"]
fn a_machine_of_a_package_runs_after_its_sources_are_gone() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("machine_package");
    let _ = fs::remove_dir_all(&dir);
    let app = dir.join("app");
    let package = dir.join(format!("store/{HASH}/lib"));
    let version = env!("CARGO_PKG_VERSION");
    let official = format!("[dependencies]\nstd = \"{version}\"\nmachine = \"{version}\"\n");
    let source = "git = \"https://example.com/uploads\", tag = \"v1.0.0\", subdir = \"lib\"";
    for (path, text) in [
        (
            app.join("flick.toml"),
            format!(
                "schema-version = 1\n[tools]\n\"flick/go\" = [\"go\"]\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n{official}uploads = {{ {source} }}\n"
            ),
        ),
        (
            app.join("flick.lock"),
            format!(
                "version = 1\n\n[[package]]\nname = \"uploads\"\nversion = \"1.0.0\"\nsource = \"git+https://example.com/uploads?tag=v1.0.0&subdir=lib#0123abcd\"\nchecksum = \"sha256:{HASH}\"\n"
            ),
        ),
        (app.join("src/App/Main.fl"), MAIN.to_owned()),
        (
            package.join("flick.toml"),
            format!(
                "schema-version = 1\n[package]\nname = \"uploads\"\nversion = \"1.0.0\"\n[project]\nkind = \"lib\"\n{official}"
            ),
        ),
        (package.join("src/Store/Upload.fl"), UPLOAD.to_owned()),
    ] {
        fs::create_dir_all(path.parent().expect("a parent")).expect("a directory");
        fs::write(path, text).expect("a file");
    }

    let flick = |args: &[&str]| -> Output {
        let out = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(args)
            .current_dir(&app)
            .env("FLICK_STORE", dir.join("store"))
            .env("XDG_CACHE_HOME", dir.join("cache"))
            .env("NO_COLOR", "1")
            .output()
            .expect("flick runs");
        assert!(
            out.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        out
    };
    let runs = |stage: &str| {
        for target in ["js", "go"] {
            let out = app.join(format!("out-{stage}-{target}"));
            let to = out.to_str().expect("a path");
            flick(&["build", "--offline", "--target", target, "--out-dir", to]);
            let mut run = if target == "js" {
                let mut node = Command::new("node");
                node.arg(out.join(runner_path(false)));
                node
            } else {
                Command::new(out.join(executable(MAIN_ENTRY)))
            };
            let ran = run.output().expect("the program runs");
            assert_eq!(
                String::from_utf8_lossy(&ran.stdout),
                "published 2, stopped at 0\n",
                "{stage} {target}: {}",
                String::from_utf8_lossy(&ran.stderr)
            );
        }
        let told = flick(&["inspect", "Store.Upload", "--emit", "machine"]).stdout;
        serde_json::from_slice::<serde_json::Value>(&told).expect("JSON")
    };
    let told = runs("fresh");
    assert_eq!(told["graph"]["states"][2]["name"], "Published");
    // the author did not say `publish model`
    assert!(told.get("model").is_none(), "{told}");

    fs::remove_dir_all(package.join("src")).expect("the sources go");
    assert_eq!(runs("saved"), told);
}
