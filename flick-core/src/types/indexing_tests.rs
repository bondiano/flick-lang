//! Unit tests for tight indexing (`xs[i]`, `map[k]`), mutable index writes
//! (`arr[i] = v`, `arr[i] op= v`), formatting, hover, and IR lowering (`#2282`).

use std::collections::BTreeSet;

use crate::diagnostics::codes;
use crate::fmt;
use crate::ir::lang_items;
use crate::ir::tests::lower_text;
use crate::source::FileId;
use crate::types::builtins;
use crate::types::lint_tests::{HEAD, check};

#[test]
fn indexing_checks_all_collections_and_local_array_writes() {
    let text = format!(
        "{HEAD}{}",
        r#"import Bytes
import Chunk
import HashMap
import Local.Array as Array
import NonEmpty
import OrderedMap
import Trie

read_list : List Int -> Option Int
let read_list xs = xs[0]

read_map : HashMap.HashMap w String Int -> Int
let read_map m = m["port"] orelse 8080

read_ordered : OrderedMap.OrderedMap String Int -> Option Int
let read_ordered m = m["k"]

read_trie : Trie.Trie Int -> Option Int
let read_trie t = t["k"]

read_ne : NonEmpty.NonEmpty Int -> Option Int
let read_ne ne = ne[0]

read_chunk : Chunk.Chunk Int -> Option Int
let read_chunk ch = ch[0]

read_bytes : Bytes.Bytes -> Option Int
let read_bytes bs = bs[0]

swap_generic : IndexMut c k r e v => c -> k -> k ->{r; e} Unit
let swap_generic a i j =
  let Some x = a[i] else ()
  let Some y = a[j] else ()
  a[i] = y
  a[j] = x

swap_arr : List Int -> List Int
let swap_arr xs =
  let pick_first c = c[0]
  let _first = pick_first xs
  mut {
    let arr = Array.from_list xs
    ignore (result {
      swap_generic arr 0 1
      arr[0] += 10
    })
    Array.to_list arr
  }
"#
    );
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
        modules: vec![module],
        lang: lang_items(),
    };
    let builtin = |m: &str| builtins().iter().any(|b| b.module == m);
    let problems = flick_ir::validate(&program, &builtin, &files);
    assert!(problems.is_empty(), "IR validation problems: {problems:?}");
}

#[test]
fn immutable_index_write_reports_t069() {
    let text = format!(
        "{HEAD}{}",
        r"bad : List Int -> Unit
let bad xs =
  xs[0] = 1
  ()
"
    );
    let diags = check(&text);
    assert!(
        diags.iter().any(|d| d.code == codes::T069),
        "expected FLICK-T069 on List index assignment, got {diags:?}"
    );
}

#[test]
fn pure_context_array_write_reports_e001() {
    let text = format!(
        "{HEAD}{}",
        r"import Local.Array as Array

bad : Array.Array s Int -> Unit
let bad arr =
  arr[0] = 1
  ()
"
    );
    let diags = check(&text);
    assert!(
        diags.iter().any(|d| d.code == codes::E001),
        "expected FLICK-E001 on pure Local.Array write, got {diags:?}"
    );
}

#[test]
fn linear_array_overwrite_reports_t107() {
    let text = format!(
        "{HEAD}{}",
        r"import Local.Array as Array

linear type Ticket = Ticket Int

bad : Array.Array s Ticket -> Ticket ->{mut s; Array.IndexError} Unit
let bad arr t =
  arr[0] = t
  ()
"
    );
    let diags = check(&text);
    assert!(
        diags.iter().any(|d| d.code == codes::T107),
        "expected FLICK-T107 on linear overwrite, got {diags:?}"
    );
}

#[test]
fn formatter_preserves_tight_index_and_list_application_space() {
    let src = "module App\n\nlet f xs = xs[0]\n\nlet g h = h [0, 1]\n\nlet w arr i v =\n  arr[i] = v\n  arr[i] += 1\n  ()\n";
    let formatted = fmt::format(src, FileId::new(0)).expect("formats");
    assert_eq!(formatted, src);
}

#[test]
fn non_indexable_type_reports_c001() {
    let text = format!(
        "{HEAD}{}",
        r"bad : Int -> Option Int
let bad n = n[0]
"
    );
    let diags = check(&text);
    assert!(
        diags.iter().any(|d| d.code == codes::C001),
        "expected FLICK-C001 on Int[0], got {diags:?}"
    );
}

#[test]
fn array_index_write_rejects_inner_region_escape() {
    let text = format!(
        "{HEAD}{}",
        r"import Local.Array as Array

type alias Box = { mut value : Int }

bad : Unit -> Int
let bad () =
  mut outer {
    let init : Local outer Box = { value = 0 }
    let arr : Array.Array outer (Local outer Box) = Array.make 1 init
    mut inner {
      let local_box : Local inner Box = { value = 1 }
      ignore (result { arr[0] = local_box })
      ()
    }
    0
  }
"
    );
    let diags = check(&text);
    assert!(
        !diags.is_empty(),
        "expected region mismatch/escape diagnostic on inner-region store, got clean check"
    );
}

#[test]
fn chained_indexing_with_question_field_orelse_and_section() {
    let text = format!(
        "{HEAD}{}",
        r"type alias User = { name : String }

first_name : List User -> Option String
let first_name users = Some (users[0]?.name)

first_name_opt_field : List User -> Option String
let first_name_opt_field users = users[0].?name

matrix_cell : List (List Int) -> Int -> Int -> Option Int
let matrix_cell m i j = m[i]?[j]

first_or : List User -> User -> User
let first_or users guest = users[0] orelse guest

first_of_each : List (List Int) -> List (Option Int)
let first_of_each rows = List.map (_[0]) rows
"
    );
    let diags = check(&text);
    assert!(diags.is_empty(), "expected clean check, got {diags:?}");
}
