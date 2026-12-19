//! Release JS on `--runtime rt` runs call arguments in the order written,
//! also where a built-in call is lowered to code that reads them in another
//! order. Node runs each function with a pure `note` that records its label.

use std::env;
use std::fmt::Write as _;
use std::process::Command;

use super::runtime_and_direct::release_rt_with_builtins;

/// Runs the exported `functions` of `js` in Node and returns, for each,
/// the labels its operands recorded and what it returned.
fn run(js: &str, functions: &[&str]) -> Vec<String> {
    let mut runnable = String::from("let notes = [];\n");
    for line in js.lines() {
        if line.contains("from \"./x.mjs\"") {
            runnable.push_str("const $f_note = (label, x) => (notes.push(label), x);\n");
        } else if let Some(rest) = line.strip_prefix("import * as ") {
            // the runtime's data copies are the identity on these values
            let name = rest.split_whitespace().next().expect("a namespace");
            writeln!(runnable, "const {name} = {{ copyData: (x) => x }};").expect("write");
        } else {
            runnable.push_str(line);
            runnable.push('\n');
        }
    }
    for f in functions {
        writeln!(
            runnable,
            "notes = []; {{ const r = {f}(); console.log(`{f}: ${{notes.join(\" \")}} -> ${{JSON.stringify(r)}}`); }}"
        )
        .expect("write");
    }
    let out = Command::new("node")
        .current_dir(env::temp_dir())
        .args(["--input-type=module", "-e", &runnable])
        .output()
        .expect("run node");
    assert!(
        out.status.success(),
        "node failed:\n{}\n{runnable}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout)
        .expect("utf-8")
        .lines()
        .map(str::to_owned)
        .collect()
}

#[test]
fn piped_and_reordered_builtin_calls_run_their_operands_in_the_order_written() {
    let functions = [
        "piped_int_max",
        "unpiped_contains",
        "slice",
        "piped_slice",
        "join",
        "starts_with",
        "replace_all",
        "piped_default",
        "piped_get_default",
        "get_piped_default",
    ];
    let js = release_rt_with_builtins(&format!(
        "module App exposing ({})\n\n\
         note : String -> a -> a\n\
         foreign pure note from \"./x.mjs\" \"note\"\n\n\
         piped_int_max : Unit -> Int\n\
         let piped_int_max () = note \"rhs\" 1 |> Int.max (note \"lhs\" 2)\n\n\
         unpiped_contains : Unit -> Bool\n\
         let unpiped_contains () = List.contains (note \"elem\" 1) (note \"xs\" [1, 2])\n\n\
         slice : Unit -> String\n\
         let slice () = String.slice (note \"start\" 0) (note \"end\" 2) (note \"s\" \"abc\")\n\n\
         piped_slice : Unit -> String\n\
         let piped_slice () = note \"s\" \"abc\" |> String.slice (note \"start\" 1) (note \"end\" 3)\n\n\
         join : Unit -> String\n\
         let join () = String.join (note \"sep\" \",\") (note \"xs\" [\"a\", \"b\"])\n\n\
         starts_with : Unit -> Bool\n\
         let starts_with () = String.starts_with (note \"prefix\" \"a\") (note \"s\" \"ab\")\n\n\
         replace_all : Unit -> String\n\
         let replace_all () = String.replace_all (note \"pattern\" \"a\") \"b\" (note \"s\" \"aa\")\n\n\
         piped_default : Unit -> Int\n\
         let piped_default () = note \"o\" (Some 1) |> Option.with_default (note \"fallback\" 0)\n\n\
         piped_get_default : Unit -> Int\n\
         let piped_get_default () =\n\
         \x20 note \"xs\" [1, 2] |> List.get (note \"i\" 1) |> Option.with_default (note \"fallback\" 0)\n\n\
         get_piped_default : Unit -> Int\n\
         let get_piped_default () =\n\
         \x20 List.get (note \"i\" 1) (note \"xs\" [1, 2]) |> Option.with_default (note \"fallback\" 0)\n",
        functions.join(", ")
    ));
    assert_eq!(
        run(&js, &functions),
        [
            "piped_int_max: rhs lhs -> 2",
            "unpiped_contains: elem xs -> true",
            "slice: start end s -> \"ab\"",
            "piped_slice: s start end -> \"bc\"",
            "join: sep xs -> \"a,b\"",
            "starts_with: prefix s -> true",
            "replace_all: pattern s -> \"bb\"",
            "piped_default: o fallback -> 1",
            "piped_get_default: xs i fallback -> 2",
            "get_piped_default: i xs fallback -> 2",
        ],
        "{js}"
    );
}
