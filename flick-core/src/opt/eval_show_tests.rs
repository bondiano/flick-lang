//! Integration tests for evaluating resolved `Show` dictionaries through known
//! `Option` and `Result` values across JS and Go (#807).

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::build::{self, Artifact, Settings};
use crate::codegen::Labels;
use crate::diagnostics::Severity;
use crate::project::{self, Host};
use crate::source::{FileId, SourceMap};

struct MemHost {
    files: BTreeMap<PathBuf, Vec<u8>>,
}

impl Host for MemHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files
            .get(path)
            .cloned()
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, path.display().to_string()))
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

fn build_project(
    entry_module: &str,
    entry_path: &str,
    files: &[(&str, &str)],
    release: bool,
) -> (Vec<Artifact>, Vec<Artifact>) {
    let mut map = BTreeMap::new();
    for (path, content) in files {
        map.insert(PathBuf::from(path), content.as_bytes().to_vec());
    }
    let host = MemHost { files: map };
    let mut sources = SourceMap::default();
    let root = PathBuf::from(entry_path);
    let (diags, compilation) = project::compile(&host, &mut sources, None, &[root]);
    let errs: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errs.is_empty(), "compile errors: {errs:#?}");

    let entries = [("main".to_owned(), entry_module.to_owned())];
    let source_path = |f: FileId| format!("file:{}", f.index());
    let source_dir = |_: &str| Some(PathBuf::from("src"));
    let settings = Settings {
        package: None,
        entries: &entries,
        typescript: false,
        release,
        extras: build::Extras {
            dts: false,
            promise_facade: false,
            rt: false,
            schema_aot: false,
            labels: Labels::None,
        },
        source_path: &source_path,
        source_dir: &source_dir,
        out_dir: Path::new("dist"),
        root: None,
        backend: build::Backend::Rt,
        effect_bridge: flick_backend_support::EffectBridge::Absent,
        ui: None,
        runners: &[],
        environment: None,
    };

    let (js_out, js_diags) = build::emit(&compilation, &sources, &settings);
    assert!(js_diags.is_empty(), "js diagnostics: {js_diags:#?}");
    let (go_out, go_diags) =
        build::go::emit(&compilation, &sources, &settings, &[], false, &|_| None);
    assert!(go_diags.is_empty(), "go diagnostics: {go_diags:#?}");
    (js_out, go_out)
}

fn find_artifact<'a>(artifacts: &'a [Artifact], suffix: &str) -> &'a str {
    artifacts
        .iter()
        .find_map(|a| a.path.ends_with(suffix).then_some(a.contents.as_str()))
        .unwrap_or_else(|| {
            let names: Vec<_> = artifacts.iter().map(|a| a.path.as_str()).collect();
            panic!("missing `{suffix}` in {names:?}");
        })
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_emitted_go(artifacts: &[Artifact]) -> String {
    static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-eval-show-{}-{id}", process::id()));
    let _guard = TempDir(dir.clone());
    for art in artifacts {
        let full = dir.join(&art.path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(&full, &art.contents).expect("write artifact");
    }
    let out = Command::new("go")
        .args(["run", "."])
        .current_dir(dir.join("go/main"))
        .env("GOTOOLCHAIN", "local")
        .env("CGO_ENABLED", "0")
        .output()
        .expect("run emitted go");
    assert!(
        out.status.success(),
        "Go fixture failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).expect("utf-8 stdout")
}

#[test]
fn options_playground_fixture_folds_all_four_strings_on_js_and_go() {
    let options_src = include_str!("../../../docs/src/playground/examples/options.fl").replace(
        "import Platform\n",
        "import Platform\nimport Int\nimport List\n",
    );
    let options_stdout = include_str!("../../../docs/src/playground/examples/options.stdout");

    let (js_rel, go_rel) = build_project(
        "Main",
        "src/Main.fl",
        &[("src/Main.fl", &options_src)],
        true,
    );
    let (_, go_dbg) = build_project(
        "Main",
        "src/Main.fl",
        &[("src/Main.fl", &options_src)],
        false,
    );

    let main_js = find_artifact(&js_rel, "Main.js");
    let main_go = find_artifact(&go_rel, "m_Main.go");
    for (label, code) in [("JS", main_js), ("Go", main_go)] {
        assert!(code.contains("\"Ok 36\""), "{label} missing Ok 36:\n{code}");
        assert!(
            code.contains("\"Err \\\"an age is not negative\\\"\""),
            "{label} missing negative Err:\n{code}"
        );
        assert!(
            code.contains("\"Err \\\"not a number: ada\\\"\""),
            "{label} missing non-number Err:\n{code}"
        );
        assert!(code.contains("\"None\""), "{label} missing None:\n{code}");
        assert!(
            !code.contains("Int_parse") && !code.contains("parseInt"),
            "{label} should not retain runtime Int.parse on closed inputs:\n{code}"
        );
    }
    assert_eq!(run_emitted_go(&go_dbg), options_stdout);
    assert_eq!(run_emitted_go(&go_rel), options_stdout);
}

const HELPER_V1_SRC: &str = r#"module App.Helper exposing (Tag(..), Display(..), ShownInt)

type Tag = Tag String

private_wrap : String -> String
let private_wrap s = "<" ++ s ++ ">"

instance Show Tag =
  let show (Tag s) = private_wrap s

class Show a => Display a =
  display_tag : a -> String

instance Display Tag =
  let display_tag (Tag s) = s

instance Display Int =
  let display_tag n = show n

type module ShownInt =
  type Item = Int
  class Show = Prelude.Show
  showing : Show.Dict Item
  instance Show Item from showing
"#;

const CUSTOM_INT_SRC: &str = r#"module App.CustomInt exposing (Item, Show(..), showing)

import Prelude exposing (Show(..))

type alias Item = Int

showing : Show.Dict Item
let showing = Show.dictionary { show = fun n -> "num:" ++ show n }
"#;

const SHOW_STATIC_SRC: &str = r"module App.ShowStatic(S : App.Helper.ShownInt) : Out

type module Out =
  render : Int -> String

render : Int -> String
let render n = show (Some n)
";

const MAIN_SHOW_SRC: &str = r#"module App.Main exposing (main)

import App.CustomInt
import App.Helper exposing (Tag(..), Display(..), ShownInt)
import App.ShowStatic
import Host
import Int
import List
import Platform

module StaticCustom = App.ShowStatic(App.CustomInt)

type module ShownResult =
  type Item = Result String Int
  class Show = Prelude.Show
  showing : Show.Dict Item
  instance Show Item from showing

module DynResA exposing (Item, Show(..), showing) =
  import Prelude exposing (Show(..))

  type alias Item = Result String Int

  showing : Show.Dict Item
  let showing =
    Show.dictionary {
      show = fun r ->
        match r with
        | Ok n -> "dyn-a:" ++ show n
        | Err e -> "dyn-a-err:" ++ e
    }

module DynResB exposing (Item, Show(..), showing) =
  import Prelude exposing (Show(..))

  type alias Item = Result String Int

  showing : Show.Dict Item
  let showing =
    Show.dictionary {
      show = fun r ->
        match r with
        | Ok n -> "dyn-b:" ++ show n
        | Err e -> "dyn-b-err:" ++ e
    }

age : String -> Result String Int
let age text =
  match Int.parse text with
  | Some n when n >= 0 -> Ok n
  | Some _ -> Err "an age is not negative"
  | None -> Err "not a number: \{text}"

show_via_super : Display a => Option a -> String
let show_via_super = show

main : Unit ->{Host.Console, Host.Arguments} Unit
let main () =
  let nested : Option (Result String (Option Tag)) = Some (Ok (Some (Tag "a \"b\"\nc")))
  let via_super = show_via_super (Some (Tag "hi world"))
  let super_int = show_via_super (Some 42)
  let packed_int : Module ShownInt = pack App.CustomInt as ShownInt
  let with_override = unpack packed_int as K in show (Some 7)
  let with_static = StaticCustom.render 9
  let dyn_input =
    match Platform.args () with
    | [x, ..._] -> x
    | [] -> "19"
  let packed_res : Module ShownResult =
    if List.is_empty (Platform.args ()) then pack DynResA as ShownResult
    else pack DynResB as ShownResult
  let known_res = show (age "36")
  let opaque_res = unpack packed_res as R in show (age "36")
  let mixed_res = show (age dyn_input)
  Platform.stdout_line (show nested)
  Platform.stdout_line via_super
  Platform.stdout_line super_int
  Platform.stdout_line with_override
  Platform.stdout_line with_static
  Platform.stdout_line known_res
  Platform.stdout_line opaque_res
  Platform.stdout_line mixed_res
"#;

#[test]
fn nested_escaping_superclass_override_and_opaque_show_evidence() {
    let files = [
        ("src/App/Helper.fl", HELPER_V1_SRC),
        ("src/App/CustomInt.fl", CUSTOM_INT_SRC),
        ("src/App/ShowStatic.fl", SHOW_STATIC_SRC),
        ("src/App/Main.fl", MAIN_SHOW_SRC),
    ];
    let (js_rel, go_rel) = build_project("App.Main", "src/App/Main.fl", &files, true);
    let (_, go_dbg) = build_project("App.Main", "src/App/Main.fl", &files, false);

    let main_js = find_artifact(&js_rel, "App/Main.js");
    let main_go = find_artifact(&go_rel, "m_App_Main.go");
    assert!(
        main_js.contains("\"Some (Ok (Some (<a \\\"b\\\"\\nc>)))\"")
            && main_go.contains("\"Some (Ok (Some (<a \\\"b\\\"\\u000ac>)))\""),
        "nested Option/Result/Tag with quotes and newline did not fold:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    assert!(
        main_js.contains("\"Some (<hi world>)\"") && main_go.contains("\"Some (<hi world>)\""),
        "superclass Show on imported Tag did not fold:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    assert!(
        main_js.contains("\"Some 42\"") && main_go.contains("\"Some 42\""),
        "superclass Show on Int did not fold:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    assert!(
        main_js.contains("\"Some num:7\"") && main_go.contains("\"Some num:7\""),
        "local unpacked Show override did not fold:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    assert!(
        main_js.contains("\"Some num:9\"") && main_go.contains("\"Some num:9\""),
        "static module Show dictionary did not fold:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    assert!(
        main_js.contains("\"Ok 36\"") && main_go.contains("\"Ok 36\""),
        "known age \"36\" did not fold:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    assert!(
        !main_js.contains("\"dyn-a:36\"") && !main_go.contains("\"dyn-a:36\""),
        "opaque Show dictionary must not be statically folded:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    assert_eq!(
        main_js.matches(".showing.show(").count(),
        1,
        "opaque Show method should be invoked exactly once in JS:\n{main_js}"
    );
    assert!(
        !main_js.contains("private_wrap") && !main_go.contains("private_wrap"),
        "private helper leaked into caller:\nJS:\n{main_js}\nGo:\n{main_go}"
    );

    let expected = "\
Some (Ok (Some (<a \"b\"
c>)))
Some (<hi world>)
Some 42
Some num:7
Some num:9
Ok 36
dyn-a:36
Ok 19
";
    assert_eq!(run_emitted_go(&go_dbg), expected);
    assert_eq!(run_emitted_go(&go_rel), expected);

    // Editing the imported private helper invalidates and updates the folded output.
    let helper_v2 = HELPER_V1_SRC.replace("\"<\" ++ s ++ \">\"", "\"[\" ++ s ++ \"]\"");
    let (js_v2, go_v2) = build_project(
        "App.Main",
        "src/App/Main.fl",
        &[
            ("src/App/Helper.fl", &helper_v2),
            ("src/App/CustomInt.fl", CUSTOM_INT_SRC),
            ("src/App/ShowStatic.fl", SHOW_STATIC_SRC),
            ("src/App/Main.fl", MAIN_SHOW_SRC),
        ],
        true,
    );
    let main_js_v2 = find_artifact(&js_v2, "App/Main.js");
    let main_go_v2 = find_artifact(&go_v2, "m_App_Main.go");
    assert!(
        main_js_v2.contains("\"Some [hi world]\"") && main_go_v2.contains("\"Some [hi world]\""),
        "edited helper must update specialization:\nJS:\n{main_js_v2}\nGo:\n{main_go_v2}"
    );
    let expected_v2 = "\
Some (Ok (Some [a \"b\"
c]))
Some [hi world]
Some 42
Some num:7
Some num:9
Ok 36
dyn-a:36
Ok 19
";
    assert_eq!(run_emitted_go(&go_v2), expected_v2);
}
