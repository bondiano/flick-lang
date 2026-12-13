//! Codegen and runtime tests for recursive closed ADTs represented as typed Go
//! pointers (`*AR_...` / `*ARI_...`), Shape 1 nil representation, Shape 2
//! discriminated structs with shared singletons, `Option` safety, mutual
//! recursion, custom instances, and the `Language.RecursiveAdt` fixture.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::{env, fs, process};

use super::tests::{build, run_fixture};
use super::{Input, Output, RUNTIME, go, go_mod, go_release};
use crate::build::builtin_modules;
use crate::build::go::bindings;
use crate::codegen::Known;
use crate::ir::tests::{check_text_with, lower_text};
use crate::ir::{Module, lang_items};
use crate::opt;
use crate::types;

fn file<'a>(files: &'a [(String, String)], suffix: &str) -> &'a str {
    files
        .iter()
        .find(|(name, _)| name.ends_with(suffix))
        .map(|(_, content)| content.as_str())
        .expect(suffix)
}

fn fn_body<'a>(go_src: &'a str, full_name: &str) -> &'a str {
    let start = go_src
        .find(&format!("func {full_name}("))
        .unwrap_or_else(|| panic!("missing {full_name}:\n{go_src}"));
    let rest = &go_src[start..];
    let end = rest.find("\n\nfunc ").unwrap_or(rest.len());
    &rest[..end]
}

struct TempAdtGoDir(PathBuf);

impl TempAdtGoDir {
    fn new(prefix: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("flick-go-rec-{prefix}-{}-{id}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("flickrt")).expect("create temp go dir");
        Self(dir)
    }
}

impl Drop for TempAdtGoDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_go_project(dir: &TempAdtGoDir, out: &Output) {
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    assert!(out.packages.is_empty(), "{:?}", out.packages);
    fs::write(dir.0.join("go.mod"), go_mod(&[])).expect("write go.mod");
    for &(name, src) in RUNTIME {
        fs::write(dir.0.join("flickrt").join(name), src).expect("write runtime file");
    }
    for (rel, src) in &out.files {
        let path = dir.0.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent dir");
        }
        fs::write(path, src).expect("write emitted go file");
    }
}

fn run_go_output(prefix: &str, out: &Output) -> String {
    let dir = TempAdtGoDir::new(prefix);
    write_go_project(&dir, out);
    let res = run_fixture(&dir.0, &[("CGO_ENABLED", "0")]);
    assert!(
        res.status.success(),
        "Go fixture failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&res.stdout),
        String::from_utf8_lossy(&res.stderr)
    );
    String::from_utf8(res.stdout).expect("utf-8 stdout")
}

fn build_release(module: &str, src: &str) -> Output {
    let mut ir = lower_text(module, src).expect("lowers");
    let exported = |name: &str| name == "main";
    opt::optimize(&mut ir, &exported, &|_, _| None, &|_, _| None);
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    go_release(&Input {
        own: &[&ir],
        builtins: &builtins,
        entry: &ir.name,
        suites: &[],
        test: false,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: bindings(),
        lang: &Known::of(&lang_items()),
    })
}

fn run_go_test_extra(prefix: &str, out: &Output, go_test_file: &str) {
    let dir = TempAdtGoDir::new(prefix);
    write_go_project(&dir, out);
    fs::write(dir.0.join("rec_adt_extra_test.go"), go_test_file).expect("write extra go test");
    let res = process::Command::new("go")
        .args(["test", "-v", "."])
        .current_dir(&dir.0)
        .env("CGO_ENABLED", "0")
        .output()
        .expect("run go test");
    assert!(
        res.status.success(),
        "go test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&res.stdout),
        String::from_utf8_lossy(&res.stderr)
    );
}

#[test]
fn recursive_shape1_variant_and_tree_have_24_byte_layout_nil_tests_and_zero_alloc_find() {
    for (label, src) in [
        (
            "variant",
            include_str!("../../../../tools/bench/variant.fl"),
        ),
        ("tree", include_str!("../../../../tools/bench/tree.fl")),
    ] {
        let out = build_release("App.Main", src);
        assert!(out.diagnostics.is_empty(), "{label}: {:?}", out.diagnostics);

        let main_go = file(&out.files, "m_App_Main.go");
        let adts_go = file(&out.files, "adt_types.go");

        if label == "variant" {
            assert!(
                adts_go.contains(
                    "type AR_App_Main__Tree struct {\n\tf0 *AR_App_Main__Tree\n\tf1 *AR_App_Main__Tree\n\tf2 int32\n\tf3 int32\n}"
                ),
                "unexpected variant Node layout:\n{adts_go}"
            );
        } else {
            let records_go = file(&out.files, "record_types.go");
            assert!(
                adts_go.contains("type AR_App_Main__Tree struct {\n\tf0 R_"),
                "unexpected tree Node layout:\n{adts_go}"
            );
            assert!(
                records_go.contains("*AR_App_Main__Tree") && records_go.contains("int32"),
                "unexpected record layout for tree.fl:\n{records_go}"
            );
        }

        let insert_fn = fn_body(main_go, "F_App_Main__insert");
        let find_fn = fn_body(main_go, "F_App_Main__find");
        assert!(
            insert_fn.contains("== nil") || insert_fn.contains("!= nil"),
            "{label} insert should test nil:\n{insert_fn}"
        );
        assert!(
            find_fn.contains("== nil") || find_fn.contains("!= nil"),
            "{label} find should test nil:\n{find_fn}"
        );
        assert!(
            !find_fn.contains("flickrt.Value")
                && !find_fn.contains("Box_")
                && !find_fn.contains("T_App_Main__"),
            "{label} find should stay unboxed without flickrt.Value allocations:\n{find_fn}"
        );

        let go_test = r#"package main

import (
	"testing"
	"unsafe"
	"flick.app/flickrt"
)

func TestNodeSizeAndZeroAllocFind(t *testing.T) {
	if got := unsafe.Sizeof(AR_App_Main__Tree{}); got != 24 {
		t.Fatalf("expected 24-byte AR_App_Main__Tree, got %d", got)
	}
	var tree *AR_App_Main__Tree
	for i := int32(1); i <= 64; i++ {
		tree = F_App_Main__insert(nil, i, i*10, tree)
	}
	allocs := testing.AllocsPerRun(100, func() {
		opt := F_App_Main__find(nil, 42, tree)
		if !opt.Ok || opt.Val != 420 {
			t.Fatalf("unexpected find result: %+v", opt)
		}
		miss := F_App_Main__find(nil, 999, tree)
		if miss.Ok {
			t.Fatalf("expected miss, got %+v", miss)
		}
	})
	if allocs != 0 {
		t.Fatalf("expected 0 allocs in find, got %v", allocs)
	}
	if Box_AR_App_Main__Tree((*AR_App_Main__Tree)(nil)) == nil {
		t.Fatalf("Box_AR_App_Main__Tree(nil) produced a Go nil interface")
	}
	_ = flickrt.Unit
}
"#;
        run_go_test_extra(&format!("shape1_{label}"), &out, go_test);
    }
}

#[test]
fn recursive_shape1_option_safety_typed_nil_trap_and_polymorphic_roundtrip() {
    let src = r#"module App exposing (main)

import Codec
import HashMap
import Host
import Json
import Platform
import Schema

type Tree = Leaf | Node Tree Int Int Tree
  deriving Eq, Ord, Hash, Show, Schema

id_poly : a -> a
let id_poly x = x

classify : Option Tree -> String
let classify opt =
  match opt with
  | None -> "none"
  | Some Leaf -> "some-leaf"
  | Some (Node _ k _ _) -> "some-node-" ++ show k

roundtrip_json : Tree -> Option Tree
let roundtrip_json t =
  let wire = Codec.json Tree.schema
  match Codec.encode_result wire t with
  | Err _ -> None
  | Ok j ->
    match Json.parse (Json.stringify j) with
    | Err _ -> None
    | Ok u ->
      match Codec.decode_result wire u with
      | Ok out -> Some out
      | Err _ -> None

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let t1 = Node (Node Leaf 1 10 Leaf) 2 20 Leaf
  let t2 = id_poly t1
  let leaf_rt = id_poly (Leaf : Tree)
  let o_none : Option Tree = None
  let o_leaf : Option Tree = Some Leaf
  let o_node : Option Tree = Some t1
  let m = HashMap.insert Leaf "leaf" (HashMap.insert t1 "t1" HashMap.empty)
  Platform.stdout_line (show (
    classify o_none,
    classify o_leaf,
    classify o_node,
    o_leaf == o_none,
    id_poly o_leaf == o_leaf,
    id_poly o_none == o_none,
    t1 == t2,
    leaf_rt == Leaf,
    compare Leaf t1,
    hash t1 == hash t2,
    hash Leaf == hash leaf_rt,
    show leaf_rt,
    show t2,
    HashMap.get Leaf m,
    HashMap.get t2 m,
    roundtrip_json Leaf,
    roundtrip_json t1
  ))
"#;
    let out = build(src);
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let main_go = file(&out.files, "m_App.go");
    let adts_go = file(&out.files, "adt_types.go");

    // Option Tree uses flickrt.Opt[*AR_App__Tree], NEVER OptRef.
    assert!(
        main_go.contains("flickrt.Opt[*AR_App__Tree]"),
        "expected flickrt.Opt[*AR_App__Tree] in m_App.go:\n{main_go}"
    );
    assert!(
        !main_go.contains("OptRef"),
        "Option Tree must not use OptRef:\n{main_go}"
    );
    // Box_AR_App__Tree maps nil to non-nil T_App__Leaf{} singleton and As_ maps it back to nil.
    assert!(
        adts_go.contains("if v == nil {\n\t\treturn flickrt.Value(T_App__Leaf{})\n\t}"),
        "{adts_go}"
    );
    assert!(
        adts_go.contains("case T_App__Leaf:\n\t\treturn (*AR_App__Tree)(nil)"),
        "{adts_go}"
    );

    let dbg_stdout = run_go_output("shape1_opt_dbg", &out);
    let rel_out = build_release("App", src);
    let rel_stdout = run_go_output("shape1_opt_rel", &rel_out);
    assert_eq!(dbg_stdout, rel_stdout);
    assert_eq!(
        dbg_stdout.trim(),
        "(\"none\", \"some-leaf\", \"some-node-2\", false, true, true, true, true, LT, true, true, \"Leaf\", \"Node (Node Leaf 1 10 Leaf) 2 20 Leaf\", Some \"leaf\", Some \"t1\", Some Leaf, Some (Node (Node Leaf 1 10 Leaf) 2 20 Leaf))"
    );
}

#[test]
fn recursive_shape2_mutual_recursion_and_custom_instances() {
    let src = r#"module App exposing (main)

import Host
import Platform
import Schema

type Expr = Lit Int | Neg Expr | Add Expr Expr
  deriving Eq, Ord, Hash, Show, Schema

type Stmt = Nop | Assign String Int | Seq (List Stmt)
  deriving Eq, Ord, Hash, Show

type Even = EZero | ESucc Odd
  deriving Eq, Ord, Hash, Show

type Odd = OSucc Even
  deriving Eq, Ord, Hash, Show

type Custom = CLeaf | CNode Custom Int
  deriving Show

instance Eq Custom =
  let eq a b =
    match (a, b) with
    | (CLeaf, CLeaf) -> true
    | (CNode _ x, CNode _ y) -> x == y
    | _ -> false

id_poly : a -> a
let id_poly x =
  match Some x with
  | Some y -> y
  | None -> x

eval : Expr -> Int
let rec eval e =
  match e with
  | Lit n -> n
  | Neg x -> 0 - eval x
  | Add a b -> eval a + eval b

rec {
  even_depth : Even -> Int
  let even_depth e =
    match e with
    | EZero -> 0
    | ESucc o -> 1 + odd_depth o

  odd_depth : Odd -> Int
  let odd_depth o =
    match o with
    | OSucc e -> 1 + even_depth e
}

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let e = Add (Neg (Lit 3)) (Lit 10)
  let s = Seq [Nop, Assign "x" 5]
  let ev = ESucc (OSucc EZero)
  let c1 = CNode CLeaf 7
  let c2 = CNode (CNode CLeaf 99) 7
  let mut cur : Expr = Lit 1
  cur = Add cur e
  Platform.stdout_line (show (
    eval cur,
    e == id_poly e,
    compare (Lit 1) (Neg (Lit 1)),
    hash e == hash (id_poly e),
    s == id_poly s,
    Some Nop == (None : Option Stmt),
    even_depth ev,
    ev == id_poly ev,
    show ev,
    c1 == c2,
    show c1
  ))
"#;
    let out = build(src);
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let main_go = file(&out.files, "m_App.go");
    let adts_go = file(&out.files, "adt_types.go");

    // Shape 2 uses *AR_... with shared package-level singletons for nullary constructors.
    assert!(adts_go.contains("type AR_App__Expr struct"), "{adts_go}");
    assert!(
        adts_go.contains("var S_AR_App__Stmt_0 = &AR_App__Stmt{}"),
        "{adts_go}"
    );
    assert!(adts_go.contains("type AR_App__Even struct"), "{adts_go}");
    assert!(adts_go.contains("type AR_App__Odd struct"), "{adts_go}");
    assert!(main_go.contains("var l_cur *AR_App__Expr"), "{main_go}");
    // Custom Eq on Custom is NOT bypassed by derived Eq_AR_App__Custom.
    assert!(
        fn_body(main_go, "F_App__main").contains("F_App__Eq_x20_Custom_x24_eq(")
            && !fn_body(main_go, "F_App__main").contains("Eq_AR_App__Custom("),
        "{main_go}"
    );

    let stdout = run_go_output("shape2_mutual", &out);
    assert_eq!(
        stdout.trim(),
        "(8, true, LT, true, true, false, 2, true, \"ESucc (OSucc EZero)\", true, \"CNode CLeaf 7\")"
    );
}

#[test]
fn recursive_adt_language_fixture_compiles_and_passes_on_go() {
    let fixture = include_str!("../../../../tests/language/test/Language/RecursiveAdt.fl");
    let (fixture_ir, _) =
        check_text_with("Language.RecursiveAdt", fixture, types::builtins()).expect("check");
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let suite = "Language.RecursiveAdt".to_string();
    let out = go(&Input {
        own: &[&fixture_ir],
        builtins: &builtins,
        entry: &fixture_ir.name,
        suites: &[suite],
        test: true,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: bindings(),
        lang: &Known::of(&lang_items()),
    });
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let stdout = run_go_output("lang_fixture", &out);
    assert!(
        stdout.contains("\"passed\":9") || stdout.contains("9 passed"),
        "{stdout}"
    );
}
