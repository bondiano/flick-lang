//! Codegen and allocation tests for typed `*big.Int` representations and
//! in-place expression temporary reuse (`#1046`).

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::{self, Command};
use std::sync::atomic::{AtomicU64, Ordering};
use std::{env, fs};

use super::tests::{app, build, run_fixture};
use super::{Input, Output, RUNTIME, go, go_mod};
use crate::build::builtin_modules;
use crate::build::go::bindings;
use crate::codegen::Known;
use crate::ir::tests::lower_text;
use crate::ir::{Module, lang_items};
use crate::opt;

const STEP_SRC: &str = r"module App exposing (main, step, right_side, both_sides, neg_chain, shared_local)

import Host
import Platform
import BigInt

step : BigInt -> BigInt -> BigInt -> BigInt -> BigInt
let step x a b m = (x * a + b) % m

right_side : BigInt -> BigInt -> BigInt -> BigInt
let right_side b x a = b + (x * a)

both_sides : BigInt -> BigInt -> BigInt -> BigInt -> BigInt
let both_sides x a y b = (x * a) + (y * b)

neg_chain : BigInt -> BigInt -> BigInt
let neg_chain x a = -(x * a)

shared_local : BigInt -> BigInt -> BigInt
let shared_local x a =
  let prod = x * a
  prod + prod

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let total =
    step 5n 7n 3n 11n
      + right_side 2n 3n 4n
      + both_sides 2n 3n 4n 5n
      + neg_chain 3n 4n
      + shared_local 5n 7n
  Platform.stdout_line (BigInt.to_string total)
";

const STEP_ALLOCS_GO_TEST: &str = r#"package main

import (
	"math/big"
	"testing"

	"flick.app/flickrt"
)

func TestEmittedStepAllocsPerRun(t *testing.T) {
	x := flickrt.BigLit("1234567890123456789")
	a := flickrt.BigLit("6364136223846793005")
	b := flickrt.BigLit("1442695040888963407")
	m := flickrt.BigLit("18446744073709551616")

	var got *big.Int
	allocs := testing.AllocsPerRun(100, func() {
		got = F_App__step(nil, x, a, b, m)
	})
	if allocs != 1 {
		t.Fatalf("emitted (x * a + b) %% m allocated %v objects/run, want 1", allocs)
	}
	want := new(big.Int).Rem(new(big.Int).Add(new(big.Int).Mul(x, a), b), m)
	if got.Cmp(want) != 0 {
		t.Fatalf("got %s, want %s", got, want)
	}

	allocsR := testing.AllocsPerRun(100, func() {
		got = F_App__right_side(nil, b, x, a)
	})
	if allocsR != 1 {
		t.Fatalf("emitted b + (x * a) allocated %v objects/run, want 1", allocsR)
	}

	allocsBoth := testing.AllocsPerRun(100, func() {
		got = F_App__both_sides(nil, x, a, b, m)
	})
	if allocsBoth != 2 {
		t.Fatalf("emitted (x * a) + (y * b) allocated %v objects/run, want 2", allocsBoth)
	}

	gotShared := F_App__shared_local(nil, flickrt.BigLit("5"), flickrt.BigLit("7"))
	if gotShared.String() != "70" {
		t.Fatalf("shared_local(5, 7) = %s, want 70", gotShared)
	}
}
"#;

struct TempGoDir(PathBuf);

impl TempGoDir {
    fn new(prefix: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("flick-go-bigint-{prefix}-{}-{id}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("flickrt")).expect("create temp go dir");
        Self(dir)
    }
}

impl Drop for TempGoDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_go_project(dir: &TempGoDir, out: &Output) {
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

#[test]
fn emitted_bigint_step_reuses_temporaries_in_place_with_one_alloc_per_run() {
    let out = build(STEP_SRC);
    let app_go = out
        .files
        .iter()
        .find_map(|(n, s)| n.ends_with("m_App.go").then_some(s.as_str()))
        .expect("m_App.go");

    assert!(app_go.contains("import \"math/big\""), "{app_go}");
    assert!(
        app_go.contains(
            "func F_App__step(fb *flickrt.Fiber, l_x *big.Int, l_a *big.Int, l_b *big.Int, l_m *big.Int) *big.Int {\n\treturn flickrt.RemBigIntoL(flickrt.AddBigIntoL(flickrt.MulBig(l_x, l_a), l_b), l_m)\n}"
        ),
        "{app_go}"
    );
    assert!(
        app_go.contains("return flickrt.AddBigIntoR(l_b, flickrt.MulBig(l_x, l_a))"),
        "{app_go}"
    );
    assert!(
        app_go.contains(
            "return flickrt.AddBigIntoL(flickrt.MulBig(l_x, l_a), flickrt.MulBig(l_y, l_b))"
        ),
        "{app_go}"
    );
    assert!(
        app_go.contains("return flickrt.NegBigInto(flickrt.MulBig(l_x, l_a))"),
        "{app_go}"
    );
    assert!(
        app_go.contains("return flickrt.AddBig(l_prod, l_prod)"),
        "{app_go}"
    );

    let dir = TempGoDir::new("step-allocs");
    write_go_project(&dir, &out);
    fs::write(dir.0.join("step_allocs_test.go"), STEP_ALLOCS_GO_TEST)
        .expect("write step_allocs_test.go");

    let status = Command::new("go")
        .args(["test", "-v", "-run", "TestEmittedStepAllocsPerRun", "."])
        .current_dir(&dir.0)
        .output()
        .expect("run go test");
    assert!(
        status.status.success(),
        "go test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&status.stdout),
        String::from_utf8_lossy(&status.stderr)
    );
}

#[test]
fn bigint_comparisons_options_records_adts_and_loops_compile_cleanly() {
    let src = r#"module App exposing (main)

import Host
import Platform

type Span = Empty | Span BigInt (Option BigInt)
  deriving Eq, Ord, Hash, Show

clamp_pair : { lo : BigInt; hi : BigInt } -> BigInt -> Option BigInt
let clamp_pair r x =
  if r.lo > r.hi then
    None
  else if x < r.lo then
    Some r.lo
  else if x > r.hi then
    Some r.hi
  else
    Some x

sum_to : BigInt -> BigInt -> BigInt
let sum_to n acc = if n <= 0n then acc else sum_to (n - 1n) (acc + n)

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let c = clamp_pair { lo = 10n; hi = 20n } (sum_to 5n 0n)
  let s1 = Span 15n c
  let s2 = Span 15n (Some 15n)
  Platform.stdout_line "\{s1 == s2}:\{compare s1 s2 == EQ}:\{hash s1 == hash s2}:\{show s1}"
"#;
    let go_src = app(src);
    assert!(go_src.contains(".Cmp("), "{go_src}");
    assert!(go_src.contains("flickrt.Opt[*big.Int]"), "{go_src}");

    let out = build(src);
    let dir = TempGoDir::new("aggregates");
    write_go_project(&dir, &out);
    let run = run_fixture(&dir.0, &[]);
    assert!(
        run.status.success(),
        "Go fixture failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "true:true:true:Span 15n (Some 15n)"
    );
}

#[test]
fn bigint_and_bytesize_benchmarks_build_with_typed_go_signatures() {
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let items = lang_items();
    let lang = Known::of(&items);

    for (label, bench_src) in [
        ("bigint", include_str!("../../../../tools/bench/bigint.fl")),
        (
            "bytesize",
            include_str!("../../../../tools/bench/bytesize.fl"),
        ),
    ] {
        let mut ir = lower_text("App.Main", bench_src).expect("bench lowers");
        opt::optimize(
            &mut ir,
            &|name: &str| name == "main",
            &|_: &str, _: &str| None,
            &|_, _| None,
        );
        let out = go(&Input {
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
            lang: &lang,
        });
        let main_go = out
            .files
            .iter()
            .find_map(|(n, s)| n.ends_with("m_App_Main.go").then_some(s.as_str()))
            .expect("m_App_Main.go");
        if label == "bigint" {
            let run_start = main_go.find("func F_App_Main__run(").expect("run fn");
            let run_end = main_go[run_start..]
                .find("\nfunc F_App_Main__main(")
                .expect("main fn")
                + run_start;
            let run_fn = &main_go[run_start..run_end];
            assert!(!run_fn.contains("flickrt.Value"), "{run_fn}");
            assert!(run_fn.contains("flickrt.RemBigIntoL("), "{run_fn}");
            assert!(run_fn.contains("flickrt.AddBigIntoR("), "{run_fn}");
        }

        let dir = TempGoDir::new(label);
        write_go_project(&dir, &out);
        let build_out = Command::new("go")
            .args(["build", "."])
            .current_dir(&dir.0)
            .output()
            .expect("go build");
        assert!(
            build_out.status.success(),
            "go build failed on {label}:\n{}",
            String::from_utf8_lossy(&build_out.stderr)
        );
    }
}
