//! Unit tests for proof-adaptive tight indexing (`xs[i]`, `m[k]`):
//! element-type promotion when proved, `Option` fallback when unproven or
//! demanded by context, IR validation of proven global calls, loop invariants,
//! contextual adaptation (`?`, `.field`, chained `m[i][j]`, calls), and
//! order-independent resolution.

use std::collections::BTreeSet;

use flick_ir::{Expr, ExprKind, ItemKind};

use crate::diagnostics::{Code, codes};
use crate::ir::lang_items;
use crate::ir::tests::lower_text;
use crate::types::builtins;
use crate::types::lint_tests::{HEAD, check};

fn assert_clean_and_valid_ir(body: &str) -> flick_ir::Module {
    let text = format!("{HEAD}{body}");
    let diags = check(&text);
    assert!(diags.is_empty(), "expected clean check, got {diags:?}");
    let module = lower_text("App", &text).expect("lowers cleanly");
    let mut files = BTreeSet::new();
    module.clone().each_span_mut(&mut |s| {
        files.insert(s.file);
    });
    let program = flick_ir::Program {
        ir_version: flick_ir::VERSION.into(),
        compiler: String::new(),
        files: Vec::new(),
        modules: vec![module.clone()],
        lang: lang_items(),
    };
    let builtin = |m: &str| builtins().iter().any(|b| b.module == m);
    let problems = flick_ir::validate(&program, &builtin, &files);
    assert!(problems.is_empty(), "IR validation problems: {problems:?}");
    module
}

fn contains_global(expr: &Expr, module: &str, name: &str) -> bool {
    let mut found = false;
    expr.walk_preorder(&mut |e| {
        if let ExprKind::Global {
            module: m, name: n, ..
        } = &e.kind
            && m == module
            && n == name
        {
            found = true;
        }
    });
    found
}

fn def_body<'a>(module: &'a flick_ir::Module, target: &str) -> &'a Expr {
    module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Value { name, body, .. } if name == target => Some(body),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing def `{target}`"))
}

#[test]
fn all_five_collections_promote_to_proven_get_and_validate_ir() {
    let module = assert_clean_and_valid_ir(
        r"import Buffer
import Bytes
import Chunk
import EqHash
import HashMap
import List

read_list : Int -> List Int -> Int
let read_list i xs = if i >= 0 && i < List.length xs then xs[i] else 0

read_bytes : Int -> Bytes.Bytes -> Int
let read_bytes i bs = if i >= 0 && i < Bytes.length bs then bs[i] else 0

read_chunk : Int -> Chunk.Chunk Int -> Int
let read_chunk i ch = if i >= 0 && i < Chunk.size ch then ch[i] else 0

read_buffer : Int -> Buffer.Buffer Buffer.Managed 4 Int -> Int
let read_buffer i buf = if i >= 0 && i < Buffer.length buf then buf[i] else 0

read_buffer_opt : Int -> Buffer.Buffer Buffer.Managed 4 Int -> Option Int
let read_buffer_opt i buf = buf[i]

read_map : String -> HashMap.HashMap EqHash.Canonical String Int -> Int
let read_map k m = if HashMap.has k m then m[k] else 0
",
    );
    assert!(contains_global(
        def_body(&module, "read_list"),
        "List.Core",
        "get"
    ));
    assert!(contains_global(
        def_body(&module, "read_bytes"),
        "Bytes",
        "get"
    ));
    assert!(contains_global(
        def_body(&module, "read_chunk"),
        "Chunk.Core",
        "get"
    ));
    assert!(contains_global(
        def_body(&module, "read_buffer"),
        "Buffer",
        "get"
    ));
    assert!(!contains_global(
        def_body(&module, "read_buffer_opt"),
        "Buffer",
        "get"
    ));
    assert!(contains_global(
        def_body(&module, "read_map"),
        "HashMap",
        "get"
    ));
}

#[test]
fn binary_search_with_adaptive_brackets_proves_and_rejects_broken_guard() {
    let proven = r"import List

binary_search : Int -> List Int -> Option Int
let binary_search target values =
  let mut low = 0
  let mut high = List.length values
  loop {
    if low >= high then break None
    let middle = low + (high - low) / 2
    let value = values[middle]
    if value == target then break (Some middle)
    if value < target then low = middle + 1 else high = middle
  }
";
    let module = assert_clean_and_valid_ir(proven);
    assert!(
        contains_global(def_body(&module, "binary_search"), "List.Core", "get"),
        "expected proven List.Core.get in binary_search IR"
    );

    let broken = format!(
        "{HEAD}{}",
        proven.replace(
            "if low >= high then break None",
            "if low > high then break None"
        )
    );
    let diags = check(&broken);
    assert_eq!(diags.len(), 1, "expected 1 T142, got {diags:?}");
    assert_eq!(diags[0].code, codes::T142);
    assert!(
        diags[0]
            .message
            .contains("without a proof, `values[middle]` returns an `Option`"),
        "unexpected T142 message: {}",
        diags[0].message
    );
}

#[test]
fn option_context_wins_even_under_proof() {
    let module = assert_clean_and_valid_ir(
        r"import List

type alias User = { name : String }

with_orelse : Int -> List Int -> Int
let with_orelse i xs = if i >= 0 && i < List.length xs then xs[i] orelse 0 else 0

with_match : Int -> List Int -> Int
let with_match i xs =
  if i >= 0 && i < List.length xs then
    match xs[i] with
    | Some x -> x + 1
    | None -> 0
  else
    0

with_none_branch : Int -> List Int -> Option Int
let with_none_branch i xs = if i >= 0 && i < List.length xs then xs[i] else None

with_let_else : Int -> List Int -> Int
let with_let_else i xs =
  if i >= 0 && i < List.length xs then
    let Some x = xs[i] else 0
    x
  else
    0

with_question : Int -> List User -> Option String
let with_question i users =
  if i >= 0 && i < List.length users then Some (users[i]?.name) else None

with_opt_field : Int -> List User -> Option String
let with_opt_field i users =
  if i >= 0 && i < List.length users then users[i].?name else None
",
    );
    for name in [
        "with_orelse",
        "with_match",
        "with_none_branch",
        "with_let_else",
        "with_question",
        "with_opt_field",
    ] {
        assert!(
            !contains_global(def_body(&module, name), "List.Core", "get"),
            "{name} should fall back to Option when Option context demands it"
        );
    }
}

#[test]
fn direct_element_contexts_and_2d_indexing() {
    let module = assert_clean_and_valid_ir(
        r#"import List

type alias User = { name : String }

field_direct : Int -> List User -> String
let field_direct i users =
  if i >= 0 && i < List.length users then users[i].name else ""

field_via_let : Int -> List User -> String
let field_via_let i users =
  if i >= 0 && i < List.length users then
    let u = users[i]
    u.name
  else
    ""

tuple_destructure : Int -> List (Int, Int) -> Int
let tuple_destructure i pairs =
  if i >= 0 && i < List.length pairs then
    let (a, b) = pairs[i]
    a + b
  else
    0

arith_int64 : Int -> List Int64 -> Int64
let arith_int64 i xs =
  if i >= 0 && i < List.length xs then xs[i] + 1 else 0

bool_cond : Int -> List Bool -> Int
let bool_cond i flags =
  if i >= 0 && i < List.length flags then (if flags[i] then 1 else 0) else 0

call_elem : Int -> List (Int -> Int) -> Int
let call_elem i fns =
  if i >= 0 && i < List.length fns then fns[i] 41 else 0

show_proven : List Int -> String
let show_proven xs = if List.is_empty xs then "" else show (xs[0])

show_unproven : List Int -> String
let show_unproven xs = show (xs[0])

matrix_proven_outer : Int -> Int -> List (List Int) -> Int
let matrix_proven_outer i j m =
  if i >= 0 && i < List.length m then m[i][j] orelse 0 else 0

matrix_both_proven : Int -> Int -> List (List Int) -> Int
let matrix_both_proven i j m =
  if i >= 0 && i < List.length m then
    let row = m[i]
    if j >= 0 && j < List.length row then row[j] else 0
  else
    0

length_preserved : Int -> List Int -> Int
let length_preserved i xs =
  let ys = List.map (+ 1) xs
  if i >= 0 && i < List.length xs then ys[i] else 0

interp_proven : List Int -> String
let interp_proven xs = if List.is_empty xs then "" else "v=\{xs[0]}"
"#,
    );
    for name in [
        "field_direct",
        "field_via_let",
        "tuple_destructure",
        "arith_int64",
        "bool_cond",
        "call_elem",
        "show_proven",
        "matrix_proven_outer",
        "matrix_both_proven",
        "length_preserved",
        "interp_proven",
    ] {
        assert!(
            contains_global(def_body(&module, name), "List.Core", "get"),
            "{name} should lower to proven List.Core.get"
        );
    }
    assert!(!contains_global(
        def_body(&module, "show_unproven"),
        "List.Core",
        "get"
    ));
}

#[test]
fn nested_option_elements_distinguish_inner_and_outer_options() {
    let module = assert_clean_and_valid_ir(
        r"import List

nested_opt_proven_unwrap : Int -> List (Option Int) -> Int
let nested_opt_proven_unwrap i xs =
  if i >= 0 && i < List.length xs then xs[i] orelse 0 else 0

nested_opt_proven_none : Int -> List (Option Int) -> Option Int
let nested_opt_proven_none i xs =
  if i >= 0 && i < List.length xs then xs[i] else None

nested_opt_fallback_outer : Int -> List (Option Int) -> Option Int
let nested_opt_fallback_outer i xs =
  if i >= 0 && i < List.length xs then xs[i] orelse Some 0 else None

nested_opt_unproven : Int -> List (Option Int) -> Option (Option Int)
let nested_opt_unproven i xs = xs[i]

nested_opt_question_proven : Int -> List (Option Int) -> Option Int
let nested_opt_question_proven i xs =
  if i >= 0 && i < List.length xs then
    let v = xs[i]?
    Some (v + 1)
  else
    None
",
    );
    for name in [
        "nested_opt_proven_unwrap",
        "nested_opt_proven_none",
        "nested_opt_question_proven",
    ] {
        assert!(
            contains_global(def_body(&module, name), "List.Core", "get"),
            "{name} should lower to proven List.Core.get"
        );
    }
    assert!(!contains_global(
        def_body(&module, "nested_opt_fallback_outer"),
        "List.Core",
        "get"
    ));
    assert!(!contains_global(
        def_body(&module, "nested_opt_unproven"),
        "List.Core",
        "get"
    ));
}

#[test]
fn polymorphism_order_independence_non_defaulting_and_mut_snapshot() {
    let module = assert_clean_and_valid_ir(
        r"import List

poly_index : Index c k r v => c -> k ->{r} Option v
let poly_index c k = c[k]

inferred_proven : List Int -> Int -> Int
let inferred_proven xs i =
  let f ys j = if j >= 0 && j < List.length ys then ys[j] else 0
  f xs i

order_proven_first : List Int -> Int -> Option Int
let order_proven_first xs i =
  if i >= 0 && i < List.length xs then xs[i] else xs[0]

order_unproven_first : List Int -> Int -> Option Int
let order_unproven_first xs i =
  if i >= 0 && i < List.length xs then xs[0] else xs[i]

local_non_defaulting_int64 : Int -> List Int -> (Int, Int64)
let local_non_defaulting_int64 i xs =
  let a = if i >= 0 && i < List.length xs then xs[i] else 0
  let bump = (+ 1)
  let b : Int64 = bump 1
  (a, b)

mut_direct_fallback : List Int -> Int
let mut_direct_fallback xs =
  let mut i = 0
  let mut acc = 0
  while i < List.length xs do {
    acc = acc + (xs[i] orelse 0)
    i = i + 1
  }
  acc

mut_snapshot_proven : List Int -> Int
let mut_snapshot_proven xs =
  let mut i = 0
  let mut acc = 0
  while i < List.length xs do {
    let idx = i
    acc = acc + xs[idx]
    i = i + 1
  }
  acc
",
    );
    assert!(contains_global(
        def_body(&module, "mut_snapshot_proven"),
        "List.Core",
        "get"
    ));
    assert!(!contains_global(
        def_body(&module, "mut_direct_fallback"),
        "List.Core",
        "get"
    ));
    assert!(!contains_global(
        def_body(&module, "order_proven_first"),
        "List.Core",
        "get"
    ));
    assert!(!contains_global(
        def_body(&module, "order_unproven_first"),
        "List.Core",
        "get"
    ));
}

#[test]
fn diagnostics_for_unproven_direct_use_non_canonical_map_closure_and_mismatch() {
    let cases: &[(&str, Code)] = &[
        (
            "import List\nf : List Int -> Int\nlet f xs = xs[0] + 1\n",
            codes::T142,
        ),
        (
            "import List\ntype alias User = { name : String }\nf : List User -> String\nlet f users = users[0].name\n",
            codes::T142,
        ),
        (
            "import List\nf : List (List Int) -> Int\nlet f m = m[0][0] orelse 0\n",
            codes::T142,
        ),
        (
            "import HashMap\nf : HashMap.HashMap w String Int -> Int\nlet f m = if HashMap.has \"a\" m then m[\"a\"] else 0\n",
            codes::T142,
        ),
        (
            "import List\nf : Int -> List Int -> Int\nlet f i xs =\n  if i >= 0 && i < List.length xs then\n    let g () = xs[i]\n    g ()\n  else\n    0\n",
            codes::T003,
        ),
        (
            "import List\nf : Int -> List Int -> Int\nlet f i xs =\n  if i >= 0 && i < List.length xs then\n    let g () = xs[i] + 1\n    g ()\n  else\n    0\n",
            codes::T142,
        ),
        (
            "import List\nf : Int -> List Int -> String\nlet f i xs = if i >= 0 && i < List.length xs then xs[i] else \"x\"\n",
            codes::T003,
        ),
    ];
    for (body, expected_code) in cases {
        let diags = check(&format!("{HEAD}{body}"));
        assert!(
            diags.iter().any(|d| d.code == *expected_code),
            "expected {expected_code} for:\n{body}\ngot: {diags:?}"
        );
    }

    // Non-canonical HashMap falls back cleanly to Option when context handles Option.
    let fallback_map = format!(
        "{HEAD}{}",
        r#"import HashMap

f : HashMap.HashMap w String Int -> Int
let f m = if HashMap.has "a" m then m["a"] orelse 0 else 0
"#
    );
    let diags = check(&fallback_map);
    assert!(diags.is_empty(), "expected clean fallback, got {diags:?}");
}
