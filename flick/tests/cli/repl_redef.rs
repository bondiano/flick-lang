use std::io::Write;
use std::process::{Command, Output, Stdio};

fn run_repl_piped(input: &str, extra_args: &[&str]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
    cmd.arg("repl");
    cmd.args(extra_args);
    cmd.stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().expect("spawn flick repl");
    {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin
            .write_all(input.as_bytes())
            .expect("write piped repl input");
    }
    child.wait_with_output().expect("wait for flick repl")
}

#[test]
fn repl_redef_shadow_vs_hotswap_and_incompatible_refusal_via_cli() {
    let script = "\
let greet () = \"a\"
let call_greet () = greet ()
call_greet ()
:redef let greet () = \"b\"
call_greet ()
:redef let greet () = 1
call_greet ()
:set redef-mode hotswap
let greet () = \"c\"
call_greet ()
:set redef off
let greet () = \"d\"
greet ()
call_greet ()
:quit
";
    let output = run_repl_piped(script, &["--keep-going"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    assert!(
        !stdout.contains('\x1b') && !stderr.contains('\x1b'),
        "piped REPL must emit zero ANSI escapes\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        !output.status.success(),
        "incompatible :redef under --keep-going should record error exit status"
    );

    // Initial call returns "a", `:redef` swaps to "b", incompatible `:redef` is refused
    // naming `<repl:2>` and leaving "b" active, `:set redef-mode hotswap` swaps to "c",
    // `:set redef off` restores shadowing so `greet ()` is "d" while `call_greet ()` stays "c".
    let out_lines: Vec<&str> = stdout.lines().collect();
    assert!(
        out_lines.contains(&"\"a\" : String"),
        "expected initial \"a\" : String, stdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("redefined greet"),
        "expected :redef summary in stdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stderr.contains("refused `:redef` for `greet`") && stderr.contains("<repl:2>"),
        "expected incompatible :redef refusal naming <repl:2>, stderr:\n{stderr}"
    );
    assert!(
        stdout.contains("redef-mode = hotswap") && stdout.contains("redef-mode = shadow"),
        "expected :set redef-mode confirmations, stdout:\n{stdout}"
    );
    assert!(
        out_lines.contains(&"\"c\" : String") && out_lines.contains(&"\"d\" : String"),
        "expected hotswap \"c\" and shadowed \"d\", stdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let last_two: Vec<&str> = out_lines.iter().rev().take(2).copied().collect();
    assert_eq!(
        last_two,
        vec!["\"c\" : String", "\"d\" : String"],
        "expected `greet ()` -> \"d\" then `call_greet ()` -> \"c\", stdout:\n{stdout}"
    );
}

#[test]
fn repl_redef_generalizes_the_type_for_queries_and_new_calls() {
    let script = r#"let f x = x + 1
let call () = f 10
let saved = f
(call (), saved 10)
:redef let f x = x
:t f
:t saved
let text = f "hello"
text
(call (), saved 10)
:quit
"#;
    let output = run_repl_piped(script, &["--keep-going"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "stdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let results: Vec<_> = stdout
        .lines()
        .filter(|line| !line.starts_with("redefined "))
        .collect();
    assert_eq!(
        results,
        [
            "(11, 11) : (Int, Int)",
            "a -> a",
            "Int -> Int",
            "\"hello\" : String",
            "(10, 11) : (Int, Int)",
        ]
    );
}

#[test]
fn repl_redef_type_migration_and_migrate_command_via_cli() {
    let script = "\
import Ref
type alias State = { count : Int }
let! state = Ref.make { count = 1 }
:redef type alias State = { count : Int; tag : String } with fun _ -> todo
(Ref.get state).count
:redef type alias State = { count : Int; tag : String } with ({ count = _.count + 10; tag = \"v2\" })
(Ref.get state).count
(Ref.get state).tag
let! counter = Ref.make 5
:migrate counter fun n -> Int.to_string (n + 1)
Ref.get counter
:quit
";
    let output = run_repl_piped(script, &["--keep-going"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    assert!(
        !stdout.contains('\x1b') && !stderr.contains('\x1b'),
        "piped REPL must emit zero ANSI escapes\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stderr.contains("rolled back"),
        "expected failing migration rollback report, stderr:\n{stderr}"
    );
    assert!(
        stdout.contains("redefined type State (1 cell migrated)"),
        "expected State migration report, stdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("11 : Int") && stdout.contains("\"v2\" : String"),
        "expected migrated Ref fields, stdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("migrated counter") && stdout.contains("\"6\" : String"),
        "expected :migrate result, stdout:\n{stdout}\nstderr:\n{stderr}"
    );
}

/// A compiled call passes the evidence of a class as an argument, so the
/// definition behind it has to take the same.
#[test]
fn repl_redef_keeps_the_evidence_that_callers_pass() {
    let phrases = [
        "label : Int -> String\nlet label turns = \"old \" ++ show turns",
        "let twice n = label n ++ label n",
        "twice 3",
        ":redef let label turns = \"new \" ++ show turns",
        ":t label",
        "twice 3",
        ":redef label : Show a => a -> String\nlet label turns = \"any \" ++ show turns",
        "twice 4",
    ];
    let mut args = vec!["--target", "vm", "--keep-going"];
    args.extend(phrases.iter().flat_map(|phrase| ["--eval", phrase]));
    let output = run_repl_piped("", &args);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let results: Vec<_> = stdout
        .lines()
        .filter(|line| !line.starts_with("redefined "))
        .collect();
    assert_eq!(
        results,
        [
            "\"old 3old 3\" : String",
            "Int -> String",
            "\"new 3new 3\" : String",
            "\"new 4new 4\" : String",
        ],
        "{stderr}"
    );
    let reason = "code compiled before passes no evidence, and the new definition takes `Show Int`";
    assert!(
        stderr.contains("refused `:redef` for `label`") && stderr.contains(reason),
        "{stderr}"
    );
}
