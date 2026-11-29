use super::{run_repl_piped, run_repl_piped_args, stderr, stdout};

#[test]
fn repl_search_finds_list_map_exact_permuted_and_session_int_to_string() {
    let script = "\
:search (a -> b) -> List a -> List b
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
    assert!(
        stderr(&out).is_empty(),
        "unexpected stderr: {}",
        stderr(&out)
    );
    let exact_text = stdout(&out);
    assert!(!exact_text.contains('\x1b'));
    let first_line = exact_text.lines().next().unwrap_or("");
    assert!(
        first_line.starts_with("List.map : "),
        "expected `List.map` first for exact query, got:\n{exact_text}"
    );

    // Permuted argument order ranks `List.map` as a permutation.
    let perm_out = run_repl_piped(":search List a -> (a -> b) -> List b\n:quit\n");
    assert!(
        perm_out.status.success(),
        "permuted search failed:\nstdout={}\nstderr={}",
        stdout(&perm_out),
        stderr(&perm_out)
    );
    let perm_text = stdout(&perm_out);
    let perm_first = perm_text.lines().next().unwrap_or("");
    assert!(
        perm_first.starts_with("List.map : ") && perm_first.contains("[permutation]"),
        "expected `List.map` ranked as permutation, got:\n{perm_text}"
    );

    // `Int -> String` lists `show`, `Int.to_string`, and a function defined in a REPL phrase.
    let int_str_script = "\
let fmt_int n = show (n + 1)
:search Int -> String
:quit
";
    let int_str_out = run_repl_piped(int_str_script);
    assert!(
        int_str_out.status.success(),
        "Int -> String search failed:\nstdout={}\nstderr={}",
        stdout(&int_str_out),
        stderr(&int_str_out)
    );
    let int_str_text = stdout(&int_str_out);
    assert!(
        int_str_text.contains("fmt_int : Int -> String  -- <repl:1>"),
        "missing session-defined `fmt_int`:\n{int_str_text}"
    );
    assert!(
        int_str_text.contains("Int.to_string : Int -> String"),
        "missing `Int.to_string`:\n{int_str_text}"
    );
    assert!(
        int_str_text.contains("show : Show a => a -> String  -- Prelude"),
        "missing `show`:\n{int_str_text}"
    );
}

#[test]
fn repl_search_fuzzy_name_all_limit_help_and_usage_error() {
    let limited_out = run_repl_piped(":search map\n:quit\n");
    assert!(
        limited_out.status.success(),
        "limited :search map failed:\nstderr={}",
        stderr(&limited_out)
    );
    let limited_text = stdout(&limited_out);
    assert!(
        limited_text.contains("List.map : "),
        "missing `List.map` in fuzzy name search:\n{limited_text}"
    );
    assert!(
        limited_text.contains("use `:search --all map`"),
        "expected 20-result cap notice:\n{limited_text}"
    );
    // 20 result lines + 1 truncation footer line = 21 lines.
    assert_eq!(
        limited_text.lines().count(),
        21,
        "expected 20 results + footer:\n{limited_text}"
    );

    let all_out = run_repl_piped(":search --all map\n:quit\n");
    assert!(all_out.status.success());
    let all_text = stdout(&all_out);
    assert!(
        !all_text.contains("use `:search --all"),
        "--all should not print truncation notice:\n{all_text}"
    );
    assert!(
        all_text.lines().count() > 20,
        "expected > 20 results with --all, got {}:\n{all_text}",
        all_text.lines().count()
    );

    // `:help` documents `:search` and empty `:search` prints usage on stderr.
    let help_and_err = run_repl_piped_args(&["--keep-going"], ":help\n:search\n:quit\n");
    assert_eq!(help_and_err.status.code(), Some(1));
    assert!(
        stdout(&help_and_err).contains(":search [--all]"),
        "missing :search in :help:\n{}",
        stdout(&help_and_err)
    );
    assert!(
        stderr(&help_and_err).contains("usage: :search"),
        "missing usage error on stderr:\n{}",
        stderr(&help_and_err)
    );
}
