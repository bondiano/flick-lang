//! `flick agent context` on a small project: the whole answer, its agreement
//! with `flick check` after an edit, and what a target that is not there says.

use std::fs;
use std::path::{Path, PathBuf};

use crate::common::flick_in;

const STORE: &str = "module App.Store exposing (Users, Mail, User, Timeout(..))

type error Timeout = Timeout

/// Who gets a message.
type alias User = { id : Int; email : String }

service Users =
  /// The user of an id.
  find : Int ->{; Timeout} User

service Mail =
  send : String ->{} Unit
";

const CHECKOUT: &str = "module App.Checkout exposing (preview, dispatch)

import List
import App.Store exposing (Users, Mail, Timeout)

let emails ids = List.map .email (List.map Users.find ids)

preview : List Int ->{Users; Timeout} (List String)
let preview ids = emails ids

dispatch : List Int ->{Users, Mail; Timeout} (List String)
let dispatch ids =
  let found = emails ids
  List.each Mail.send found
  found
";

pub fn project(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("agent_context")
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src/App")).expect("dirs");
    let manifest = format!(
        "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nstd = \"{}\"\n",
        flick_core::DEFAULT_STD_VERSION
    );
    fs::write(dir.join("flick.toml"), manifest).expect("manifest");
    fs::write(dir.join("src/App/Store.fl"), STORE).expect("store");
    fs::write(dir.join("src/App/Checkout.fl"), CHECKOUT).expect("checkout");
    dir
}

fn context(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let args = [&["agent", "context"], args].concat();
    let out = flick_in(dir, &args);
    let text = |bytes| String::from_utf8(bytes).expect("utf-8");
    (out.status.code(), text(out.stdout), text(out.stderr))
}

#[test]
fn a_module_reads_as_signatures_with_what_they_need() {
    let dir = project("module");
    let (code, stdout, stderr) = context(&dir, &["src/App/Checkout.fl"]);
    assert_eq!((code, stderr.as_str()), (Some(0), ""));
    assert_eq!(
        stdout,
        "// module App.Checkout, src/App/Checkout.fl

emails : List Int ->{Users; Timeout} List String
// src/App/Checkout.fl:6:5, private, inferred
// requires App.Store.Users
// fails with App.Store.Timeout
// uses App.Store.Users.find, List.map

preview : List Int ->{Users; Timeout} (List String)
// src/App/Checkout.fl:9:5
// requires App.Store.Users
// fails with App.Store.Timeout
// uses App.Checkout.emails

dispatch : List Int ->{Users, Mail; Timeout} (List String)
// src/App/Checkout.fl:12:5
// requires App.Store.Mail, App.Store.Users
// fails with App.Store.Timeout
// uses App.Checkout.emails, App.Store.Mail.send, List.each
"
    );
    // the module's name finds it too
    assert_eq!(context(&dir, &["Checkout"]).1, stdout);
}

#[test]
fn a_symbol_brings_its_types_and_what_the_limit_left_out() {
    let dir = project("symbol");
    let (code, stdout, _) = context(&dir, &["Store", "--symbol", "Users", "--limit", "1"]);
    assert_eq!(code, Some(0));
    assert_eq!(
        stdout,
        "// module App.Store, src/App/Store.fl

service Users =
  find : Int ->{; Timeout} User
// src/App/Store.fl:8:9
// uses App.Store.Timeout, 1 more

// dependencies

type error Timeout = Timeout
// src/App/Store.fl:3:12

// 1 more dependencies left out by `--limit`
"
    );
}

#[test]
fn a_service_a_helper_gains_shows_as_the_compiler_reports_it() {
    let dir = project("gained");
    let edited = CHECKOUT.replace(
        "let emails ids = List.map .email (List.map Users.find ids)",
        "let emails ids =\n  Mail.send \"audit\"\n  List.map .email (List.map Users.find ids)",
    );
    assert_ne!(edited, CHECKOUT);
    fs::write(dir.join("src/App/Checkout.fl"), edited).expect("edit");

    let check = flick_in(&dir, &["check"]);
    let reported = String::from_utf8_lossy(&check.stderr);
    assert_eq!(check.status.code(), Some(1), "{reported}");
    assert!(
        reported.contains("the signature of `preview` does not allow service `Mail`"),
        "{reported}"
    );

    let (code, stdout, stderr) = context(&dir, &["src/App/Checkout.fl"]);
    assert_eq!(code, Some(0), "{stderr}");
    assert!(stdout.contains("\n// partial: "), "{stdout}");
    let of = |name: &str| {
        (stdout.split("\n\n"))
            .find(|part| part.starts_with(&format!("{name} : ")))
            .unwrap_or_else(|| panic!("no `{name}` in {stdout}"))
    };
    assert!(
        of("emails").contains("// requires App.Store.Mail, App.Store.Users\n"),
        "{stdout}"
    );
    let preview = of("preview");
    assert!(preview.contains("// unconfirmed: "), "{stdout}");
    assert!(
        preview.contains("// requires App.Store.Users\n"),
        "{stdout}"
    );
    assert!(!of("dispatch").contains("unconfirmed"), "{stdout}");
    // the reason is where diagnostics go
    assert!(stderr.contains("does not allow service `Mail`"), "{stderr}");
}

#[test]
fn a_target_that_is_not_there_exits_1_and_a_bad_option_2() {
    let dir = project("missing");
    for (args, message) in [
        (
            &["Chekout"][..],
            "`Chekout` is no module of the project; did you mean `App.Checkout`?",
        ),
        (&["src/App/Gone.fl"], "no file `src/App/Gone.fl`"),
        (
            &["Checkout", "--symbol", "dispach"],
            "`dispach` is no declaration of the module; did you mean `dispatch`?",
        ),
    ] {
        let (code, stdout, stderr) = context(&dir, args);
        assert_eq!((code, stdout.as_str()), (Some(1), ""), "{stderr}");
        assert!(stderr.contains(message), "{stderr}");
    }
    assert_eq!(context(&dir, &["Checkout", "--limit", "many"]).0, Some(2));
}

#[test]
fn a_built_in_package_says_so() {
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let (code, out, err) = context(&std, &["src/List.fl"]);
    assert_eq!((code, out.as_str()), (Some(1), ""), "{err}");
    assert!(err.contains("`std` is built into the compiler"), "{err}");
}
