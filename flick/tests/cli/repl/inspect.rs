use super::{run_repl_piped, run_repl_piped_args, stderr, stdout};

#[test]
fn repl_type_and_kind_commands_never_evaluate() {
    let script = "\
import Platform
:t List.map
:t (eq _1 _1)
:t Platform.stdout_line
:t (+)
:t (+ 1)
:t Some
effect Ping =
  ping : Unit ->{} Int

:handle (try _ () with | Ping.ping () -> await (task { Platform.stdout_line \"SHOULD_NOT_RUN\"; 7 }))
:t Ping.ping ()
:k Option
:k Eff
type Handle (s : Region) = Handle Int
:k Handle
type CapBox (c : CaptureRow) a = CapBox a
:k CapBox
:quit
";
    let out = run_repl_piped(script);
    assert!(
        out.status.success(),
        "repl failed: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(
        err_text.is_empty(),
        "unexpected stderr:\n{err_text}\nstdout:\n{out_text}"
    );
    assert!(!out_text.contains('\x1b'));
    assert!(
        !out_text.contains("SHOULD_NOT_RUN"),
        ":t evaluated its argument!\nstdout:\n{out_text}"
    );
    assert!(
        out_text.contains("(a ->{b; c} d)^e -> List a ->{b; c} List d"),
        "missing :t List.map:\n{out_text}"
    );
    assert!(
        out_text.contains("Eq a => a -> Bool"),
        "missing :t (eq _1 _1):\n{out_text}"
    );
    assert!(
        out_text.contains("String ->{Console} Unit"),
        "missing :t Platform.stdout_line:\n{out_text}"
    );
    assert!(
        out_text.contains("Int -> Int -> Int") && out_text.contains("Int -> Int"),
        "missing operator section :t:\n{out_text}"
    );
    assert!(
        out_text.contains("a^b -> (Option a)^b"),
        "missing :t Some:\n{out_text}"
    );
    assert!(
        out_text.contains("Eff {Ping | a} b Int"),
        "missing :t Ping.ping ():\n{out_text}"
    );
    assert!(
        out_text.contains("Type -> Type"),
        "missing :k Option:\n{out_text}"
    );
    assert!(
        out_text.contains("ServiceRow -> ErrorRow -> Type -> Type"),
        "missing :k Eff:\n{out_text}"
    );
    assert!(
        out_text.contains("Region -> Type"),
        "missing :k Handle:\n{out_text}"
    );
    assert!(
        out_text.contains("CaptureRow -> Type -> Type"),
        "missing :k CapBox:\n{out_text}"
    );
}

#[test]
fn repl_info_browse_doc_and_suggestions() {
    let script = "\
:i Show
let x = 1
let y = 2
let z = 3
let w = 4
let x = \"newest\"
:i x
effect Ping =
  ping : Unit ->{} Int

:i Ping.ping
:browse List
:browse
:doc List.map
:doc x
let my_value = 99
:i my_valeu
:quit
";
    let out = run_repl_piped_args(&["--keep-going"], script);
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit 1 after unknown-name inspection under --keep-going: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(!out_text.contains('\x1b'));
    assert!(
        out_text.contains("class Show a") && out_text.contains("instance Show Int"),
        "missing :i Show instances:\n{out_text}"
    );
    assert!(
        out_text.contains("x : String")
            && out_text.contains("defined at <repl:5>")
            && out_text.contains("shadows earlier binding at <repl:1>"),
        "missing shadowed :i x info:\n{out_text}"
    );
    assert!(
        out_text.contains("Ping.ping :") && out_text.contains("operation of effect `Ping`"),
        "missing :i Ping.ping info:\n{out_text}"
    );
    assert!(
        out_text.contains("module List")
            && out_text.contains("map : forall r e c (linear a) (linear b). (a ->{r; e} b)^c -> List a ->{r; e} List b"),
        "missing :browse List:\n{out_text}"
    );
    assert!(
        out_text.contains("module Repl") && out_text.contains("[session <repl:5>]"),
        "missing :browse session markers:\n{out_text}"
    );
    assert!(
        out_text.contains("Applies `f` to each element"),
        "missing :doc List.map body:\n{out_text}"
    );
    assert!(
        out_text.contains("(no documentation comment)"),
        "missing undocumented :doc notice:\n{out_text}"
    );
    assert!(
        err_text.contains("FLICK-T001") && err_text.contains("my_value"),
        "expected did-you-mean suggestion `my_value` in stderr:\n{err_text}"
    );
}

#[test]
fn repl_ls_and_doc_follow_session_shadowing_and_module_aliases() {
    let out = run_repl_piped(
        "\
import List as L
:paste
/// Adds one.
catalog_inc : Int -> Int
let catalog_inc n = n + 1
:end
:doc catalog_inc
:paste
/// Prefixes the supplied text.
catalog_inc : String -> String
let catalog_inc text = \"new\" ++ text
:end
:doc catalog_inc
:ls catalog_
:ls L.map
:doc L.map
:quit
",
    );
    let output = stdout(&out);
    assert!(out.status.success(), "{output}\n{}", stderr(&out));
    assert!(
        output.contains("catalog_inc : Int -> Int\n\nAdds one."),
        "{output}"
    );
    assert!(
        output.contains("catalog_inc : String -> String\n\nPrefixes the supplied text."),
        "{output}"
    );
    assert!(
        output.contains("catalog_inc : String -> String  [session <repl:3>]"),
        "{output}"
    );
    assert!(
        !output.contains("catalog_inc : Int -> Int  [session"),
        "{output}"
    );
    assert!(
        output.contains(
            "  map : forall r e c (linear a) (linear b). (a ->{r; e} b)^c -> List a ->{r; e} List b"
        ),
        "{output}"
    );
    assert!(output.contains("Applies `f` to each element"), "{output}");
}
