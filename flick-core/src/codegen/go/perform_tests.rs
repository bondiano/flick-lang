//! The Go of service operations: one given all its arguments up to its
//! first effectful stage, where that stage runs, is a fixed-arity
//! `flickrt.Perform0`/`Perform1`/`Perform2` (or variadic `Perform` for 3+
//! arguments) of a package variable; any other use is the curried value.

use super::tests::{app, build};

const GREETER: &str = "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
     service Greeter =\n  greet : String ->{} String\n  join : String -> String ->{} String\n\n\
     named : String -> Greeter.Impl\n\
     let named who = {\n  greet = fun n -> who ++ n\n  join = fun a b -> who ++ a ++ b\n}\n\n";

#[test]
fn an_operation_given_its_arguments_is_performed_through_a_package_variable() {
    let go = app(&format!(
        "{GREETER}main : Unit ->{{Host.Console; AppError}} Unit\n\
         let main () = provide Greeter (named \"a\") {{\n  \
         Platform.stdout_line (Greeter.greet \"x\")\n  \
         Platform.stdout_line (Greeter.join \"y\" \"z\")\n  \
         Platform.stdout_line (Greeter.greet \"w\")\n}}\n"
    ));
    // one variable for each operation of the module, however often it runs
    assert_eq!(
        go.matches("= flickrt.NewOp(\"App.Greeter\", \"greet\")")
            .count(),
        1,
        "{go}"
    );
    assert_eq!(
        go.matches("= flickrt.NewOp(\"App.Greeter\", \"join\")")
            .count(),
        1,
        "{go}"
    );
    let flat = go.replace(char::is_whitespace, "");
    assert_eq!(
        flat.matches("flickrt.Perform1(fb,K_App__").count(),
        2,
        "{go}"
    );
    assert_eq!(
        flat.matches("flickrt.Perform2(fb,K_App__").count(),
        1,
        "{go}"
    );
    assert!(!go.contains("flickrt.Perform("), "{go}");
    assert!(go.contains("flickrt.DirectOp1("), "{go}");
    assert!(go.contains("flickrt.DirectOp2("), "{go}");
    assert!(flat.contains(",\"y\",\"z\")"), "{go}");
    assert!(!go.contains("flickrt.Operation("), "{go}");
}

#[test]
fn an_operation_not_given_its_arguments_stays_a_value() {
    let go = app(&format!(
        "{GREETER}main : Unit ->{{Host.Console; AppError}} Unit\n\
         let main () = provide Greeter (named \"a\") {{\n  \
         let greet = Greeter.greet\n  \
         let join = Greeter.join \"y\"\n  \
         Platform.stdout_line (greet \"x\" ++ join \"z\")\n}}\n"
    ));
    // the function looks the implementation up when its task runs
    assert!(
        go.contains("flickrt.Operation(\"App.Greeter\", \"greet\", 1)"),
        "{go}"
    );
    assert!(
        go.contains("flickrt.Operation(\"App.Greeter\", \"join\", 2)"),
        "{go}"
    );
    assert!(!go.contains("flickrt.Perform"), "{go}");
}

#[test]
fn platform_stdout_line_uses_perform1_and_three_arg_op_uses_variadic_perform() {
    let out = build(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         service Tri =\n  combine : String -> String -> String ->{} String\n\n\
         main : Unit ->{Host.Console} Unit\n\
         let main () = provide (Layer.succeed Tri { combine = fun a b c -> a ++ b ++ c }) {\n  \
         Platform.stdout_line (Tri.combine \"a\" \"b\" \"c\")\n}\n",
    );
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let platform = out
        .files
        .iter()
        .find(|(name, _)| name == "m_Platform.go")
        .map(|(_, body)| body.as_str())
        .expect("m_Platform.go emitted");
    assert!(
        platform.contains("flickrt.Perform1(fb, K_Platform__0, l_text)"),
        "{platform}"
    );
    assert!(!platform.contains("flickrt.Perform("), "{platform}");

    let app_go = out
        .files
        .iter()
        .find(|(name, _)| name == "m_App.go")
        .map(|(_, body)| body.as_str())
        .expect("m_App.go emitted");
    let flat = app_go.replace(char::is_whitespace, "");
    assert!(
        flat.contains("flickrt.Perform(fb,K_App__") && flat.contains(",\"a\",\"b\",\"c\")"),
        "{app_go}"
    );
}
