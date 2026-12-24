use crate::common;

use std::{fs, path};

use common::{flick, flick_stdin};

// three parameters: no shorter form, so these cases test the layout alone
const MESSY: &str = "let  f x y z   =\n    x+y+z\n";
const TIDY: &str = "let f x y z = x + y + z\n";

#[test]
fn fmt_stdin_omits_an_empty_error_row() {
    let out = flick_stdin(&["fmt", "--stdin"], "main : Unit ->{Async; none} Unit\n");
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "main : Unit ->{Async} Unit\n"
    );
}

#[test]
fn fmt_stdin_for_editors() {
    let out = flick_stdin(&["fmt", "--stdin", "--stdin-filepath", "src/A.fl"], MESSY);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&out.stdout), TIDY);

    let check = |input| {
        flick_stdin(&["fmt", "--stdin", "--check"], input)
            .status
            .code()
    };
    assert_eq!(check(TIDY), Some(0));
    assert_eq!(check(MESSY), Some(1));

    let broken = flick_stdin(
        &[
            "fmt",
            "--stdin",
            "--stdin-filepath",
            "src/A.fl",
            "--color",
            "never",
        ],
        "let = 1\n",
    );
    assert_eq!(broken.status.code(), Some(1));
    assert!(
        broken.stdout.is_empty(),
        "no output for a file with syntax errors"
    );
    let stderr = String::from_utf8_lossy(&broken.stderr);
    assert!(
        stderr.contains("FLICK-S007") && stderr.contains("src/A.fl:1:5"),
        "{stderr}"
    );
}

#[test]
fn fmt_files_in_place_and_check() {
    let dir = path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("fmt_files");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("nested")).expect("tmp dir");
    let messy = dir.join("nested/messy.fl");
    let tidy = dir.join("tidy.fl");
    fs::write(&messy, MESSY).expect("write");
    fs::write(&tidy, TIDY).expect("write");
    let dir_arg = dir.to_str().expect("utf-8 path");

    let check = flick(&["fmt", "--check", "--diagnostics", "json", dir_arg]);
    assert_eq!(check.status.code(), Some(1));
    let stderr = String::from_utf8(check.stderr).expect("utf-8");
    assert_eq!(stderr.lines().count(), 1, "{stderr}");
    assert!(
        stderr.contains("FLICK-P002") && stderr.contains("messy.fl"),
        "{stderr}"
    );
    assert_eq!(
        fs::read_to_string(&messy).expect("read"),
        MESSY,
        "--check writes nothing"
    );

    assert_eq!(flick(&["fmt", dir_arg]).status.code(), Some(0));
    assert_eq!(fs::read_to_string(&messy).expect("read"), TIDY);
    assert_eq!(flick(&["fmt", "--check", dir_arg]).status.code(), Some(0));
}

#[cfg(unix)]
mod files;

#[test]
fn fmt_needs_paths_or_stdin() {
    assert_eq!(flick(&["fmt"]).status.code(), Some(2));
    assert_eq!(
        flick(&["fmt", "--stdin-filepath", "a.fl", "x.fl"])
            .status
            .code(),
        Some(2)
    );
}

#[test]
fn fmt_says_what_it_formatted() {
    let dir = path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("fmt_summary");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("tmp dir");
    let messy = dir.join("messy.fl");
    fs::write(&messy, MESSY).expect("write");
    let arg = dir.to_str().expect("utf-8 path");

    // --check names what it would change, and writes nothing
    let check = flick(&["fmt", "--check", "--color", "never", arg]);
    assert_eq!(check.status.code(), Some(1));
    let stderr = String::from_utf8(check.stderr).expect("utf-8");
    assert!(stderr.contains("1 file is not formatted"), "{stderr}");

    let wrote = flick(&["fmt", "--color", "never", arg]);
    assert_eq!(wrote.status.code(), Some(0));
    let stderr = String::from_utf8(wrote.stderr).expect("utf-8");
    assert!(stderr.contains("Formatted 1 file"), "{stderr}");

    // a second run changes nothing
    let again = flick(&["fmt", "--color", "never", arg]);
    assert_eq!(again.status.code(), Some(0));
    let stderr = String::from_utf8(again.stderr).expect("utf-8");
    assert_eq!(stderr.trim(), "Done! Nothing to format.");

    let checked = flick(&["fmt", "--check", "--color", "never", arg]);
    assert_eq!(checked.status.code(), Some(0));
    let stderr = String::from_utf8(checked.stderr).expect("utf-8");
    assert_eq!(stderr.trim(), "Done! All files are formatted.");

    // --stdin prints the text itself, so it has no summary
    let stdin = flick_stdin(&["fmt", "--stdin", "--stdin-filepath", "src/A.fl"], MESSY);
    assert!(
        stdin.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&stdin.stderr)
    );
}

#[test]
fn fmt_counts_overlapping_paths_once() {
    let dir = path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("fmt_overlapping_paths");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("tmp dir");
    let file = dir.join("./messy.fl");
    fs::write(&file, MESSY).expect("write");
    let dir_arg = dir.to_str().expect("utf-8 path");
    let file_arg = file.to_str().expect("utf-8 path");

    let check = flick(&["fmt", "--check", "--color", "never", dir_arg, file_arg]);
    assert_eq!(check.status.code(), Some(1));
    let stderr = String::from_utf8(check.stderr).expect("utf-8");
    assert!(stderr.contains("1 file is not formatted"), "{stderr}");
    assert_eq!(stderr.matches("error[FLICK-P002]").count(), 1, "{stderr}");
    assert_eq!(fs::read_to_string(&file).expect("read"), MESSY);

    let wrote = flick(&["fmt", "--color", "never", dir_arg, file_arg]);
    assert_eq!(wrote.status.code(), Some(0));
    let stderr = String::from_utf8(wrote.stderr).expect("utf-8");
    assert!(stderr.contains("Formatted 1 file in "), "{stderr}");
    assert_eq!(fs::read_to_string(&file).expect("read"), TIDY);
}

#[test]
fn fmt_handles_fln_files_stdin_comments_and_errors() {
    let messy = "App.Config  {   host  =  \"localhost\";  port  =  8080u16  }\n";
    let expected = "App.Config { host = \"localhost\"; port = 8080u16 }\n";

    let out = flick_stdin(&["fmt", "--stdin", "--stdin-filepath", "config.fln"], messy);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&out.stdout), expected);

    let dir = path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("fmt_fln");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("tmp dir");
    let file = dir.join("config.fln");
    fs::write(&file, messy).expect("write");
    let arg = file.to_str().expect("utf-8");

    let check = flick(&["fmt", "--check", "--diagnostics", "json", arg]);
    assert_eq!(check.status.code(), Some(1));
    let stderr = String::from_utf8(check.stderr).expect("utf-8");
    assert!(stderr.contains("FLICK-P002"), "{stderr}");

    assert_eq!(flick(&["fmt", arg]).status.code(), Some(0));
    assert_eq!(fs::read_to_string(&file).expect("read"), expected);
    assert_eq!(flick(&["fmt", "--check", arg]).status.code(), Some(0));

    // Leading and interior comments are preserved while formatting layout.
    let with_header = "// header comment\nApp.Config {   host = \"https://example.com\" }\n";
    let header_out = flick_stdin(
        &["fmt", "--stdin", "--stdin-filepath", "header.fln"],
        with_header,
    );
    assert_eq!(header_out.status.code(), Some(0));
    assert_eq!(
        String::from_utf8_lossy(&header_out.stdout),
        "// header comment\nApp.Config { host = \"https://example.com\" }\n"
    );

    let with_interior = "{\n  // keep me\n  a   =   1 // trailing\n}\n";
    let expected_interior = "{\n  // keep me\n  a = 1 // trailing\n}\n";
    let interior_out = flick_stdin(
        &["fmt", "--stdin", "--stdin-filepath", "interior.fln"],
        with_interior,
    );
    assert_eq!(interior_out.status.code(), Some(0));
    assert_eq!(
        String::from_utf8_lossy(&interior_out.stdout),
        expected_interior
    );
    let interior_again = flick_stdin(
        &[
            "fmt",
            "--check",
            "--stdin",
            "--stdin-filepath",
            "interior.fln",
        ],
        expected_interior,
    );
    assert_eq!(interior_again.status.code(), Some(0));

    // Malformed .fln reports FLICK-S007 with file:line:col
    let broken = flick_stdin(
        &[
            "fmt",
            "--stdin",
            "--stdin-filepath",
            "bad.fln",
            "--color",
            "never",
        ],
        "{\n  a = [\n}\n",
    );
    assert_eq!(broken.status.code(), Some(1));
    assert!(broken.stdout.is_empty());
    let broken_err = String::from_utf8_lossy(&broken.stderr);
    assert!(
        broken_err.contains("FLICK-S007") && broken_err.contains("bad.fln:"),
        "{broken_err}"
    );
}

#[test]
fn fmt_rejects_repl_only_let_bang_without_panicking() {
    let out = flick_stdin(
        &[
            "fmt",
            "--stdin",
            "--stdin-filepath",
            "src/ReplOnly.fl",
            "--color",
            "never",
        ],
        "module App.ReplOnly\n\nlet! x = 1 + 2\n",
    );
    assert_eq!(out.status.code(), Some(1));
    assert!(
        out.stdout.is_empty(),
        "no formatted output on syntax error: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("FLICK-S019") && stderr.contains("src/ReplOnly.fl:3:1"),
        "{stderr}"
    );
}

const LONG: &str = "module App.Main exposing (main)

import Host

bump : List Int -> List Int
let bump xs = List.map (fun x ->   x + 1) xs

main : Unit ->{Host.Console} Unit
let main () = Host.Console.print_line (show (bump [1, 2]))
";

fn manifest(lint: &str) -> String {
    format!("schema-version = 1\n\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n{lint}")
}

/// Ordinary `flick fmt` writes the shorter forms `[lint] short-functions`
/// asks for, then lays the file out; `--check` reports them and writes
/// nothing, `--layout-only` and `short-functions = "off"` keep the written
/// form, and a second run changes nothing (#1396).
#[test]
fn fmt_writes_the_canonical_functions_of_a_project() {
    let dir = common::project(
        "fmt_canonical",
        &[("flick.toml", &manifest("")), ("src/App/Main.fl", LONG)],
    );
    let main = dir.join("src/App/Main.fl");
    let read = || fs::read_to_string(&main).expect("read");
    let laid_out = LONG.replace("(fun x ->   x + 1)", "(fun x -> x + 1)");
    // the section first, then the private declaration that now only forwards
    let canonical = LONG.replace(
        "let bump xs = List.map (fun x ->   x + 1) xs",
        "let bump = List.map (+ 1) _",
    );

    let check = common::flick_in(&dir, &["fmt", "--check", "--color", "never"]);
    assert_eq!(check.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&check.stderr).contains("FLICK-P002"));
    assert_eq!(read(), LONG, "--check writes nothing");

    assert!(
        common::flick_in(&dir, &["fmt", "--layout-only"])
            .status
            .success()
    );
    assert_eq!(read(), laid_out, "--layout-only keeps the lambda");

    assert!(common::flick_in(&dir, &["fmt"]).status.success());
    assert_eq!(read(), canonical);
    assert!(common::flick_in(&dir, &["fmt"]).status.success());
    assert_eq!(read(), canonical, "a second run changes nothing");
    assert!(common::flick_in(&dir, &["fmt", "--check"]).status.success());

    fs::write(&main, LONG).expect("write");
    let off = manifest("\n[lint]\nshort-functions = \"off\"\n");
    fs::write(dir.join("flick.toml"), off).expect("write");
    assert!(common::flick_in(&dir, &["fmt"]).status.success());
    assert_eq!(
        read(),
        laid_out,
        "short-functions = \"off\" keeps the lambda"
    );
}

#[test]
fn fmt_only_rewrites_narrowed_short_functions() {
    let source = "\
module App.Main exposing (main)

import Host
import List

type alias Model = { a : Int; label : String }

swap_sub : Int -> Int -> Int
let swap_sub = fun a b -> b - a

bump_a : Model -> Model
let bump_a = fun m -> { ...m; a = m.a + 1 }

clamp : Int -> Int
let clamp = fun x -> if x > 0 then x else 0

inc_all : List Int -> List Int
let inc_all xs = List.map (fun x -> x + 1) xs

main : Unit ->{Host.Console} Unit
let main () =
  let m = bump_a { a = clamp (swap_sub 1 3); label = \"ok\" }
  Host.Console.print_line (show (inc_all [m.a]))
";
    let dir = common::project(
        "fmt_narrowed_t097",
        &[("flick.toml", &manifest("")), ("src/App/Main.fl", source)],
    );
    let main = dir.join("src/App/Main.fl");
    assert!(common::flick_in(&dir, &["fmt"]).status.success());
    let formatted = fs::read_to_string(&main).expect("read");
    assert!(
        formatted.contains("let swap_sub = fun a b -> b - a"),
        "numbered placeholder rewrite must stay opt-in:\n{formatted}"
    );
    assert!(
        formatted.contains("let bump_a = fun m -> { ...m; a = m.a + 1 }"),
        "record spread lambda must stay named:\n{formatted}"
    );
    assert!(
        formatted.contains("let clamp = fun x -> if x > 0 then x else 0"),
        "conditional lambda must stay named:\n{formatted}"
    );
    assert!(
        formatted.contains("let inc_all = List.map (+ 1) _"),
        "simple canonical forms are still shortened:\n{formatted}"
    );
    assert!(common::flick_in(&dir, &["fmt", "--check"]).status.success());
}

/// `--stdin --stdin-filepath` formats the editor's text in its project,
/// in place of the file on disk.
#[test]
fn fmt_stdin_shortens_the_editors_text_in_its_project() {
    use std::io::Write as _;
    use std::process::{Command, Stdio};

    let dir = common::project(
        "fmt_canonical_stdin",
        &[
            ("flick.toml", &manifest("")),
            ("src/App/Main.fl", "module App.Main\n"),
        ],
    );
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["fmt", "--stdin", "--stdin-filepath", "src/App/Main.fl"])
        .current_dir(&dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("flick runs");
    let mut stdin = child.stdin.take().expect("stdin");
    stdin.write_all(LONG.as_bytes()).expect("write stdin");
    drop(stdin);
    let out = child.wait_with_output().expect("flick exits");
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        LONG.replace(
            "let bump xs = List.map (fun x ->   x + 1) xs",
            "let bump = List.map (+ 1) _"
        )
    );
    let disk = fs::read_to_string(dir.join("src/App/Main.fl")).expect("read");
    assert_eq!(disk, "module App.Main\n", "the file on disk is left alone");
}

/// A CRLF file with Unicode and a type error elsewhere: the verified form is
/// still written, the error stays where it is, and the text keeps its
/// characters (the layout writes LF lines, as it always has).
#[test]
fn fmt_shortens_a_crlf_unicode_file_with_an_error_elsewhere() {
    let source = "module App.Main exposing (run, broken)\r\n\r\n/// «hello» 👋\r\nbump : List Int -> List Int\r\nlet bump xs = List.map (fun x -> x + 1) xs\r\n\r\nrun : List Int -> List Int\r\nlet run xs = bump xs\r\n\r\nbroken : Int\r\nlet broken = \"not an int\"\r\n";
    let lib = "schema-version = 1\n\n[project]\nkind = \"lib\"\n";
    let dir = common::project(
        "fmt_canonical_crlf",
        &[("flick.toml", lib), ("src/App/Main.fl", source)],
    );
    assert!(common::flick_in(&dir, &["fmt"]).status.success());
    let written = fs::read_to_string(dir.join("src/App/Main.fl")).expect("read");
    let expected = source.replace("\r\n", "\n").replace(
        "let bump xs = List.map (fun x -> x + 1) xs",
        "let bump = List.map (+ 1) _",
    );
    assert_eq!(written, expected);
}

const NESTED: &str = "module App.Main exposing (main)

import Host

service Greeter =
  greet : String -> String

service Punctuation =
  mark : Unit -> String

hello : Greeter.Impl
let hello = { greet = (\"hello \" ++) }

bang : Punctuation.Impl
let bang = { mark = fun () -> \"!\" }

main : Unit ->{Host.Console} Unit
let main () =
  provide Greeter hello {
    provide Punctuation bang { Host.Console.print_line (Greeter.greet \"you\" ++ Punctuation.mark ()) }
  }
";

/// Ordinary `flick fmt` joins the `provide` blocks `[lint] provider-lists`
/// reports into one list and lays it out; `--check` reports them and writes
/// nothing, `--layout-only`, `provider-lists = "off"` and a comment between
/// the blocks keep them nested, and a second run changes nothing.
#[test]
fn fmt_joins_nested_provide_blocks_into_one_list() {
    let dir = common::project(
        "fmt_provider_lists",
        &[("flick.toml", &manifest("")), ("src/App/Main.fl", NESTED)],
    );
    let main = dir.join("src/App/Main.fl");
    let read = || fs::read_to_string(&main).expect("read");
    let (head, _) = NESTED.split_once("let main () =").expect("main");
    let nested = format!(
        "{head}let main () = provide Greeter hello {{\n  provide Punctuation bang {{ Host.Console.print_line (Greeter.greet \"you\" ++ Punctuation.mark ()) }}\n}}\n"
    );
    let list = format!(
        "{head}let main () = provide Greeter hello, Punctuation bang {{\n  Host.Console.print_line (Greeter.greet \"you\" ++ Punctuation.mark ())\n}}\n"
    );

    let check = common::flick_in(&dir, &["fmt", "--check", "--color", "never"]);
    assert_eq!(check.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&check.stderr).contains("FLICK-P002"));
    assert_eq!(read(), NESTED, "--check writes nothing");

    assert!((common::flick_in(&dir, &["fmt", "--layout-only"]).status).success());
    assert_eq!(read(), nested, "--layout-only keeps the blocks");

    assert!(common::flick_in(&dir, &["fmt"]).status.success());
    assert_eq!(read(), list);
    assert!(common::flick_in(&dir, &["fmt"]).status.success());
    assert_eq!(read(), list, "a second run changes nothing");
    assert!(common::flick_in(&dir, &["fmt", "--check"]).status.success());

    let commented = NESTED.replace(
        "  provide Greeter hello {\n",
        "  provide Greeter hello {\n    // kept apart\n",
    );
    fs::write(&main, &commented).expect("write");
    assert!(common::flick_in(&dir, &["fmt"]).status.success());
    assert!(
        read().contains("{\n  // kept apart\n  provide Punctuation"),
        "{}",
        read()
    );

    fs::write(&main, NESTED).expect("write");
    let off = manifest("\n[lint]\nprovider-lists = \"off\"\n");
    fs::write(dir.join("flick.toml"), off).expect("write");
    assert!(common::flick_in(&dir, &["fmt"]).status.success());
    assert_eq!(read(), nested, "provider-lists = \"off\" keeps the blocks");
}

#[test]
fn formats_multiple_block_comments_on_the_same_line() {
    let dir = common::project(
        "fmt_multiple_block_comments",
        &[
            (
                "flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n",
            ),
            (
                "src/Comments.fl",
                "/* a */ /* b */\nmodule Comments\nlet x = 1\n/* c */ /* d */\n",
            ),
        ],
    );
    let out = common::flick_in(&dir, &["fmt"]);
    assert!(out.status.success(), "{out:?}");
    let formatted = fs::read_to_string(dir.join("src/Comments.fl")).expect("formatted");
    assert_eq!(
        formatted,
        "/* a */\n/* b */\nmodule Comments\nlet x = 1\n/* c */\n/* d */\n"
    );
    let recheck = common::flick_in(&dir, &["fmt", "--check"]);
    assert!(recheck.status.success(), "{recheck:?}");
}
