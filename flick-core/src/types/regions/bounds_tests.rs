use crate::diagnostics::{Code, Severity, codes};
use crate::source::SourceMap;

fn errors(body: &str) -> Vec<(Code, String)> {
    let text = format!(
        "module App.Probe exposing (..)\n\n\
         apply_own : (a^u -> b) -> a -> b\n\
         let apply_own f x = f x\n\n{body}"
    );
    let mut sources = SourceMap::default();
    let file = sources.add("Probe.fl", text);
    crate::check_with_packages(&sources, file, &["std"])
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.message))
        .collect()
}

fn assert_t003(body: &str) {
    let errors = errors(body);
    assert!(
        errors.iter().any(|(code, _)| *code == codes::T003),
        "expected FLICK-T003 for\n{body}\ngot {errors:?}"
    );
}

/// A callback with its own row, checked before the argument that fixes its
/// parameter, still gives the closure it returns the parameter's type.
#[test]
fn a_closure_over_a_callback_parameter_keeps_its_type() {
    assert_t003("v : Unit -> Int\nlet v = apply_own (fun x -> fun () -> x) \"text\"\n");
    assert_t003(
        "v : Unit -> Unit -> Int\nlet v = apply_own (fun x -> fun () -> fun () -> x) \"text\"\n",
    );
    assert_t003(
        "v : Option (Unit -> Int)\nlet v = Option.map (fun x -> fun () -> x) (Some \"text\")\n",
    );
}

/// The same closures at the type their argument gives them check.
#[test]
fn a_closure_over_a_callback_parameter_checks_at_its_type() {
    for body in [
        "v : Unit -> String\nlet v = apply_own (fun x -> fun () -> x) \"text\"\n",
        "v : Unit -> Unit -> Int\nlet v = apply_own (fun x -> fun () -> fun () -> x) 1\n",
        "v : Option (Unit -> String)\nlet v = Option.map (fun x -> fun () -> x) (Some \"text\")\n",
        "v : Unit -> Int\nlet v = (apply_own (fun x -> fun () -> x) 1 : Unit -> Int)\n",
    ] {
        let errors = errors(body);
        assert!(
            errors.is_empty(),
            "expected no errors for\n{body}\ngot {errors:?}"
        );
    }
}
