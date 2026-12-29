use crate::common;
use std::fs;

#[test]
fn fix_only_removes_redundant_recursion_markers_and_settles() {
    let source = "module App.Count exposing (..)

step : Int -> Int
let step = (+ 10)

rec {
  // Keep the paired signatures and this comment.
  even : Int -> Bool
  let even x = if x == 0 then true else odd (x - 1)

  odd : Int -> Bool
  let odd x = if x == 0 then false else even (x - 1)
}

count : Int -> Int
let rec count n =
  let rec go k = if k == 0 then 0 else go (k - 1) + 1
  let rec step x = if x == 0 then 0 else step (x - 1) + 1
  if n == 0 then go (step n) else count (n - 1)
";
    let dir = common::project("recursive_fixes", &[("Count.fl", source)]);
    let expected = source
        .replace("rec {\n", "")
        .replace("\n}\n", "\n")
        .replace("  //", "//")
        .replace("  even :", "even :")
        .replace("  odd :", "odd :")
        .replace("  let even", "let even")
        .replace("  let odd", "let odd")
        .replace("let rec count", "let count")
        .replace("let rec go", "let go");
    for _ in 0..2 {
        let out = common::flick_in(&dir, &["check", "--fix", "--only", "T149", "Count.fl"]);
        assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
        assert_eq!(
            fs::read_to_string(dir.join("Count.fl")).expect("module"),
            expected
        );
    }
}

#[test]
fn fix_only_removes_redundant_recursion_without_changing_markdown_visibility() {
    let group = "rec {\n  ping : Int -> Int\n  let ping x = pong x\n  pong : Int -> Int\n  let pong x = ping x\n}";
    let mixed = group.replace("rec {", "# rec {").replace('}', "# }");
    let page = format!(
        "```flick\n{group}\n```\n\n```flick\n{mixed}\n```\n\n```flick keep\n{group}\n```\n"
    );
    let dir = common::project("recursive_page_fixes", &[("page.md", &page)]);
    let out = common::flick_in(&dir, &["check", "--fix", "--only", "FLICK-T149", "page.md"]);
    assert!(out.status.success(), "{out:?}");
    let expected = page.replacen(
        group,
        "ping : Int -> Int\nlet ping x = pong x\npong : Int -> Int\nlet pong x = ping x",
        1,
    );
    assert_eq!(
        fs::read_to_string(dir.join("page.md")).expect("page"),
        expected
    );
}
