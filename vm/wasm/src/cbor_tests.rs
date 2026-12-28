//! Native unit tests for [`crate::VmSession::load_program_cbor`] and filtered
//! [`crate::VmSession::run_loaded_test_suite`].

use std::io;
use std::path::{Path, PathBuf};
use std::slice;

use flick_core::ir::memory::Name;
use flick_core::project::{self, Host};
use flick_core::repl::memory_lower::lower_compilation_for_vm_run;
use flick_core::source::SourceMap;
use serde_json::{Value, from_str};

use crate::VmSession;

struct OneFileHost<'a>(&'a Path, &'a str);

impl Host for OneFileHost<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == self.0 {
            Ok(self.1.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

#[test]
fn load_program_cbor_and_filtered_suite_work() {
    let src = r#"module Main exposing (main)

import Test exposing (expect, to)
import Host
import Platform

suite "math" {
  test "alpha adds" {
    expect (2 + 2) |> to.equal 4
  }
  test "beta multiplies" {
    expect (3 * 4) |> to.equal 12
  }
}

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line "from cbor"
"#;
    let path = PathBuf::from("/Main.fl");
    let host = OneFileHost(&path, src);
    let mut sources = SourceMap::default();
    let (diagnostics, compilation) =
        project::compile(&host, &mut sources, None, slice::from_ref(&path));
    assert!(diagnostics.is_empty(), "{diagnostics:?}");

    let encode = |entry: &str| {
        let lowered =
            lower_compilation_for_vm_run(&compilation, &[Name::new("Main", entry)], false, false)
                .expect("lower entry");
        let mut buf = Vec::new();
        ciborium::into_writer(&lowered.program, &mut buf).expect("encode CBOR");
        (buf, lowered.root.map(|r| (r.module, r.name)))
    };

    let (main_cbor, main_root) = encode("main");
    let (rm, rn) = main_root.map_or((None, None), |(m, n)| (Some(m), Some(n)));
    let mut session = VmSession::new(Some(r#"{"preset":"untrusted","native":false}"#.into()))
        .expect("new session");
    session
        .load_program_cbor(&main_cbor, rm, rn)
        .expect("load_program_cbor");
    let started: Value = from_str(&session.start_eval("Main", "main", true)).expect("start JSON");
    assert_eq!(started["ok"], true, "{started}");
    let done = (0..100)
        .find_map(|_| {
            let step: Value = from_str(&session.step(50_000)).expect("step JSON");
            (step["status"] != "yielded").then_some(step)
        })
        .expect("completed");
    assert_eq!(done["status"], "completed", "{done}");
    assert_eq!(done["outcome"]["kind"], "value", "{done}");
    assert_eq!(done["outcome"]["stdout"], "from cbor\n", "{done}");
    session.shutdown().expect("clean shutdown");

    // Filtered test suite over CBOR
    let (test_cbor, test_root) = encode("tests");
    let (tm, tn) = test_root.map_or((None, None), |(m, n)| (Some(m), Some(n)));
    let mut test_session = VmSession::new(Some(r#"{"preset":"untrusted","native":false}"#.into()))
        .expect("new test session");
    test_session
        .load_program_cbor(&test_cbor, tm, tn)
        .expect("load tests CBOR");
    let cases: Vec<Value> = from_str(
        &test_session
            .run_loaded_test_suite("Main", "tests", 42, 500_000, None, Some("alpha".to_owned()))
            .expect("filtered suite"),
    )
    .expect("cases JSON");
    assert_eq!(cases.len(), 1, "{cases:?}");
    assert!(
        cases[0]["name"]
            .as_str()
            .is_some_and(|n| n.contains("alpha"))
    );
    assert_eq!(cases[0]["passed"], true);
    test_session.shutdown().expect("clean test shutdown");
}
