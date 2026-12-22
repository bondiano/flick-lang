//! One-shot automation has the same wire data for a local or shared session.

use serde_json::Value;

use super::{run_repl_piped_args, stderr, stdout};

fn json_result(args: &[&str], input: &str, status: i32) -> Value {
    let output = run_repl_piped_args(&[&["--format", "json"][..], args].concat(), input);
    assert_eq!(output.status.code(), Some(status), "{args:?} {output:?}");
    assert!(stderr(&output).is_empty(), "{output:?}");
    serde_json::from_str(&stdout(&output)).expect("one JSON object on stdout")
}

#[test]
fn local_queries_and_structured_eval() {
    let result = json_result(&["--eval", "1 + 2"], "", 0);
    assert_eq!(result["status"], "ok");
    assert_eq!(result["value"], "3");
    assert_eq!(result["type"], "Int");
    assert_eq!(result["stdout"], "");
    assert_eq!(result["stderr"], "");
    assert_eq!(result["diagnostics"], serde_json::json!([]));
    let ty = json_result(&["--type", "1 + 2"], "", 0);
    assert_eq!(ty["type"], "Int");
    let doc = json_result(&["--doc", "List.map"], "", 0);
    assert!(
        doc["sections"][0]["header"]
            .as_str()
            .expect("signature header")
            .starts_with("List.map :")
    );
    assert!(doc["sections"][0]["markdown"].is_string());
    let items = json_result(&["--complete", "List.ma"], "", 0);
    assert!(
        items["items"]
            .as_array()
            .expect("completion items")
            .iter()
            .any(|i| i["label"] == "map")
    );
    let record = json_result(&["--eval", "{ age = 3; name = \"a : b\" }"], "", 0);
    assert!(
        record["type"]
            .as_str()
            .is_some_and(|ty| ty.contains("age : Int") && ty.contains("name : String")),
        "{record}"
    );
    assert!(
        record["value"]
            .as_str()
            .is_some_and(|value| value.contains("a : b") && !value.contains("age : Int")),
        "{record}"
    );
    let bad = json_result(&["--eval", "1 + \"x\""], "", 1);
    assert_eq!(bad["diagnostics"][0]["code"], "FLICK-T003");
    assert_eq!(bad["status"], "error");
    let outputs = json_result(
        &[
            "--eval",
            "import Platform",
            "--eval",
            "Platform.stdout_line \"hi\"",
        ],
        "",
        0,
    );
    assert_eq!(outputs["stdout"], "hi\n");
    assert_eq!(outputs["results"][1]["stdout"], "hi\n");
    assert_eq!(outputs["results"][1]["type"], "Unit");
    let stdin = json_result(&["--eval", "-"], "let x = 20\nx + 22\n", 0);
    assert_eq!(stdin["results"][1]["value"], "42");
}

#[test]
fn local_timeout_and_usage_errors() {
    let timeout = json_result(&["--timeout", "20ms", "--eval", "loop { () }"], "", 124);
    assert_eq!(timeout["status"], "timeout");
    for args in [
        &["--eval", "1", "--type", "x"][..],
        &["--timeout", "no", "--eval", "1"],
        &["--timeout", "off", "--eval", "1"],
        &["--timeout", "0", "--eval", "1"],
        &["--type", "x", "--doc", "x"],
    ] {
        let out = run_repl_piped_args(args, "");
        assert_eq!(out.status.code(), Some(2), "{out:?}");
    }
}

#[cfg(unix)]
#[test]
fn shared_queries_timeout_and_file_error_policy() {
    use std::fs;
    use std::io::{BufRead, BufReader};
    use std::path::PathBuf;
    use std::process::{Child, Command, Stdio};

    struct Guard(Child, PathBuf);
    impl Drop for Guard {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
            let _ = fs::remove_dir_all(&self.1);
        }
    }

    let dir = super::listen::unique_tmp("a");
    fs::create_dir_all(&dir).expect("create directory");
    let socket = dir.join("s");
    let path = socket.to_str().expect("socket path");
    let run =
        |args: &[&str], status| json_result(&[&["--connect", path][..], args].concat(), "", status);
    assert_eq!(run(&["--status"], 3)["status"], "error");
    let mut guard = Guard(
        Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["repl", "--listen", path])
            .env("PATH", "")
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn server"),
        dir.clone(),
    );
    let mut ready = String::new();
    BufReader::new(guard.0.stdout.take().expect("server stdout"))
        .read_line(&mut ready)
        .expect("server ready");
    assert!(ready.contains("flick-repl"), "{ready}");
    run(&["--eval", "let answer = 42"], 0);
    assert_eq!(run(&["--type", "answer"], 0)["type"], "Int");
    assert_eq!(
        run(&["--complete", "answ"], 0)["items"][0]["label"],
        "answer"
    );
    assert_eq!(
        run(&["--timeout", "20ms", "--eval", "loop { () }"], 124)["status"],
        "timeout"
    );
    assert_eq!(run(&["--eval", "answer"], 0)["value"], "42");
    run(&["--eval", "let derived = answer + 1"], 0);
    let search = run(&["--search", "derived"], 0);
    assert_eq!(search["hits"][0]["name"], "derived", "{search}");
    for (flag, name, expected) in [
        ("--deps", "derived", "answer"),
        ("--impact", "answer", "<repl:3> ← answer <repl:1>"),
    ] {
        let reply = run(&[flag, name], 0);
        assert!(
            reply["output"]
                .as_str()
                .is_some_and(|s| s.contains(expected)),
            "{reply}"
        );
    }
    let file = dir.join("a.fl");
    fs::write(&file, "1 + \"x\"\nlet later = 3\n").expect("write test file");
    let file = file.to_str().expect("file path");
    assert_eq!(run(&["--eval-file", file], 1)["evaluated"], 0);
    run(&["--type", "later"], 1);
    assert_eq!(
        run(&["--eval-file", file, "--keep-going"], 1)["evaluated"],
        1
    );
    assert_eq!(run(&["--eval", "later"], 0)["value"], "3");
}

#[test]
fn affected_tests_return_machine_report() {
    use crate::common::{APP, project};
    use std::{fs, process::Command};

    let dir = project(
        "repl_automation_affected",
        &[
            ("flick.toml", APP),
            (
                "src/App/Main.fl",
                "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
            (
                "test/App/MainTest.fl",
                r#"module App.MainTest exposing (tests)

import Test

tests : List Test.Test
let tests = [Test.test "single" (fun () -> Test.equal 4 (2 + 2))]
"#,
            ),
        ],
    );
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .current_dir(&dir)
        .args([
            "repl",
            "--test-affected",
            "--format",
            "json",
            "--timeout",
            "5s",
        ])
        .output()
        .expect("run test query");
    fs::remove_dir_all(dir).expect("remove project");
    assert!(out.status.success(), "{out:?}");
    let result: Value = serde_json::from_slice(&out.stdout).expect("json test result");
    assert_eq!(
        result["report"]["tests"]
            .as_array()
            .expect("test cases")
            .len(),
        1,
        "{result}"
    );
}

#[test]
fn startup_errors_and_diagnostic_flags_are_machine_readable() {
    let startup = json_result(&["--target", "absent_backend", "--eval", "1"], "", 2);
    assert_eq!(startup["diagnostics"][0]["code"], "FLICK-P012");
    let out = run_repl_piped_args(
        &[
            "--diagnostics",
            "json",
            "--timeout",
            "3s",
            "--eval",
            "1 + \"x\"",
        ],
        "",
    );
    assert_eq!(out.status.code(), Some(1));
    let event: Value = serde_json::from_slice(&out.stderr).expect("one diagnostic event");
    assert_eq!(event["type"], "diagnostic");
    assert_eq!(event["code"], "FLICK-T003");
    assert!(event["range"]["start"].is_number(), "{event}");
}

#[test]
fn implicit_project_warning_survives_successful_json_eval() {
    use std::{fs, process::Command};

    use crate::common::project;

    let dir = project("repl_automation_warning", &[("flick.toml", "[broken toml")]);
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .current_dir(&dir)
        .args(["repl", "--format", "json", "--eval", "1 + 1"])
        .output()
        .expect("run with an implicitly discovered invalid manifest");
    fs::remove_dir_all(dir).expect("remove project");
    assert!(out.status.success(), "{out:?}");
    assert!(out.stderr.is_empty(), "{out:?}");
    let result: Value = serde_json::from_slice(&out.stdout).expect("one JSON object");
    assert_eq!(result["value"], "2");
    assert!(
        result["stderr"]
            .as_str()
            .is_some_and(|s| s.contains("flick.toml")),
        "{result}"
    );
}
