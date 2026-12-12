//! Whole-program Go specialization tests (#1049): `List.sort` on `List Int`
//! (`AC #1`), `Option.with_default` and `Show (Option Int)` on `Option Int`
//! (`AC #2`), determinism, stats, and `#743` budgets (`AC #5`).

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::tests::run_fixture;
use crate::build::{self, Artifact, Settings};
use crate::codegen::go::specialize::{GoSpecializeReport, SpecializeConfig, specialize_program};
use crate::codegen::go::{Input, go_release};
use crate::codegen::{Known, Labels};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::ir::{Module, lang_items};
use crate::project::{self, Host};
use crate::source::{FileId, SourceMap};

pub(super) struct MemHost {
    pub(super) files: BTreeMap<PathBuf, Vec<u8>>,
}

impl Host for MemHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files
            .get(path)
            .cloned()
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, path.display().to_string()))
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

pub(super) fn build_go_with(
    src: &str,
    extra_files: &[(&str, &str)],
    release: bool,
    config: &SpecializeConfig,
) -> (Vec<Artifact>, Vec<Diagnostic>, Vec<GoSpecializeReport>) {
    let root = PathBuf::from("src/App/Main.fl");
    let mut files = BTreeMap::new();
    files.insert(root.clone(), src.as_bytes().to_vec());
    let mut go_map = BTreeMap::new();
    for (p, content) in extra_files {
        if Path::new(p)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("fl"))
        {
            files.insert(PathBuf::from(p), content.as_bytes().to_vec());
        } else {
            go_map.insert(PathBuf::from(p), (*content).to_owned());
        }
    }
    let host = MemHost { files };
    let mut sources = SourceMap::default();
    let (diags, compilation) = project::compile(&host, &mut sources, None, &[root]);
    let errs: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errs.is_empty(), "compile errors: {errs:#?}");
    let entries = [("main".to_owned(), "App.Main".to_owned())];
    let source_path = |f: FileId| format!("file:{}", f.index());
    let source_dir = |_: &str| Some(PathBuf::from("src/App"));
    let settings = Settings {
        package: None,
        entries: &entries,
        typescript: false,
        release,
        extras: build::Extras {
            dts: false,
            promise_facade: false,
            rt: false,
            schema_aot: false,
            labels: Labels::None,
        },
        source_path: &source_path,
        source_dir: &source_dir,
        out_dir: Path::new("dist"),
        root: None,
        backend: build::Backend::Rt,
        effect_bridge: flick_backend_support::EffectBridge::Absent,
        ui: None,
        runners: &[],
        environment: None,
    };
    build::go::emit_with_specialize(
        &compilation,
        &sources,
        &settings,
        (&[], false),
        config,
        &|p| go_map.get(p).cloned(),
    )
}

pub(super) fn build_go_program(src: &str, release: bool) -> (Vec<Artifact>, Vec<Diagnostic>) {
    let (artifacts, diags, _) = build_go_with(src, &[], release, &SpecializeConfig::default());
    (artifacts, diags)
}

pub(super) fn find_go_file<'a>(artifacts: &'a [Artifact], suffix: &str) -> &'a str {
    artifacts
        .iter()
        .find_map(|a| a.path.ends_with(suffix).then_some(a.contents.as_str()))
        .unwrap_or_else(|| {
            let paths: Vec<_> = artifacts.iter().map(|a| a.path.as_str()).collect();
            panic!("missing `{suffix}` in {paths:?}")
        })
}

pub(super) fn fn_block<'a>(src: &'a str, header_prefix: &str) -> &'a str {
    let start = src
        .find(header_prefix)
        .unwrap_or_else(|| panic!("missing `{header_prefix}` in:\n{src}"));
    let rest = &src[start..];
    let end = rest
        .find("\n}\n")
        .map_or(rest.len(), |idx| idx + "\n}\n".len());
    &rest[..end]
}

struct TempGoDir(PathBuf);

impl Drop for TempGoDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(super) fn run_emitted_go(artifacts: &[Artifact]) -> String {
    static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-go-spec-{}-{id}", process::id()));
    let _guard = TempGoDir(dir.clone());
    for art in artifacts {
        let full = dir.join(&art.path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(&full, &art.contents).expect("write artifact");
    }
    let mod_dir = dir.join("go/main");
    let out = run_fixture(&mod_dir, &[("GOTOOLCHAIN", "local"), ("CGO_ENABLED", "0")]);
    assert!(
        out.status.success(),
        "Go fixture failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).expect("utf-8 stdout")
}

#[test]
fn ac1_list_sort_int_calls_no_method_no_apply2_and_makes_no_data() {
    let src = r"module App.Main exposing (main)

import List
import Host
import Platform

sorted_ints : List Int -> List Int
let sorted_ints = List.sort

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show (sorted_ints [4, 1, 3, 2, 1]))
";
    let (artifacts, diags) = build_go_program(src, true);
    assert!(diags.is_empty(), "unexpected diagnostics: {diags:#?}");
    let list_core_go = find_go_file(&artifacts, "m_List_Core.go");
    let sort_copy = fn_block(list_core_go, "func F_List_Core__sort_x24_s_");
    assert!(
        !sort_copy.contains("flickrt.Method"),
        "specialized List.sort still calls flickrt.Method:\n{sort_copy}"
    );
    assert!(
        !sort_copy.contains("flickrt.Apply2"),
        "specialized List.sort still calls flickrt.Apply2:\n{sort_copy}"
    );
    assert!(
        !sort_copy.contains("*flickrt.Data"),
        "specialized List.sort still mentions *flickrt.Data:\n{sort_copy}"
    );
    assert!(
        !sort_copy.contains("flickrt.ListSortBy"),
        "specialized List.sort still calls erased ListSortBy:\n{sort_copy}"
    );
    assert!(
        !sort_copy.contains("flickrt.BoxOrdering"),
        "specialized List.sort still boxes Ordering:\n{sort_copy}"
    );
    assert!(
        sort_copy.contains("flickrt.ListSortOrdered(l_xs)"),
        "expected ListSortOrdered over []int32:\n{sort_copy}"
    );

    let (dbg_artifacts, dbg_diags) = build_go_program(src, false);
    assert!(dbg_diags.is_empty(), "debug diagnostics: {dbg_diags:#?}");
    let dbg_list = find_go_file(&dbg_artifacts, "m_List_Core.go");
    assert!(
        !dbg_list.contains("F_List_Core__sort_x24_s_"),
        "debug profile must not run whole-program specialization:\n{dbg_list}"
    );
    let dbg_sort = fn_block(dbg_list, "func F_List_Core__sort(");
    assert!(
        dbg_sort.contains("flickrt.Method(fb, d0, \"compare\")"),
        "expected reference debug lowering in F_List_Core__sort:\n{dbg_sort}"
    );

    // The argument count keeps the values unknown to the release evaluator,
    // so `show` stays a call of the specialized instance.
    let big_src = r#"module App.Main exposing (main)

import List
import Host
import Platform

big_pick : Int -> Option BigInt
let rec big_pick n = if n <= 0 then None else if n == 1 then Some 42n else big_pick (n - 1)

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let n = List.length (Platform.args ())
  let xs = List.sort [30n, -5n, 12n, -5n, 0n]
  Platform.stdout_line (show xs ++ ":" ++ show (big_pick (n + 2)))
"#;
    let (big_art, big_diags) = build_go_program(big_src, true);
    assert!(big_diags.is_empty(), "BigInt diagnostics: {big_diags:#?}");
    let big_list_go = find_go_file(&big_art, "m_List_Core.go");
    assert!(
        big_list_go.contains("flickrt.OrdBigInt("),
        "expected List.sort on BigInt to call flickrt.OrdBigInt:\n{big_list_go}"
    );
    let big_inst_go = find_go_file(&big_art, "m_Instances.go");
    assert!(
        big_inst_go.contains("import \"math/big\"")
            && big_inst_go.contains("flickrt.Opt[*big.Int]"),
        "expected typed Opt[*big.Int] and math/big import in specialized Show (Option BigInt):\n{big_inst_go}"
    );
    assert_eq!(
        run_emitted_go(&big_art).trim(),
        "[-5n, -5n, 0n, 12n, 30n]:Some 42n"
    );
}

#[test]
fn ac2_option_with_default_and_contextual_show_specialize_typed_opt_int() {
    // The argument count keeps the values unknown to the release evaluator,
    // so `show` stays a call of the specialized instance.
    let src = r#"module App.Main exposing (main)

import List
import Option
import Host
import Platform

pick_opt : Int -> Option Int
let pick_opt n = if n > 0 then Some (n + 10) else None

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let n = List.length (Platform.args ())
  let a = pick_opt (n + 5)
  let b = pick_opt n
  let sum = Option.with_default 99 a + Option.with_default 99 b
  Platform.stdout_line (show sum ++ ":" ++ show a ++ ":" ++ show b)
"#;
    let root = PathBuf::from("src/App/Main.fl");
    let mut files = BTreeMap::new();
    files.insert(root.clone(), src.as_bytes().to_vec());
    let mut sources = SourceMap::default();
    let (_, compilation) = project::compile(&MemHost { files }, &mut sources, None, &[root]);
    let own_raw: Vec<&Module> = compilation.modules.iter().map(|m| &*m.ir).collect();
    let builtins: Vec<&Module> = build::builtin_modules()
        .iter()
        .filter(|m| m.name != "App.Main")
        .collect();
    let lang = lang_items();
    let known = Known::of(&lang);
    let spec = specialize_program(
        &own_raw,
        &builtins,
        &lang,
        &[("App.Main".to_owned(), "main".to_owned())],
        &SpecializeConfig::default(),
    )
    .expect("specializes")
    .expect("has root");
    let spec_own: Vec<&Module> = spec.own.iter().collect();
    let spec_builtins: Vec<&Module> = spec.builtins.iter().collect();
    let uninlined_out = go_release(&Input {
        own: &spec_own,
        builtins: &spec_builtins,
        entry: "App.Main",
        suites: &[],
        test: false,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: build::go::bindings(),
        lang: &known,
    });
    assert!(uninlined_out.diagnostics.is_empty());
    let (_, option_go) = uninlined_out
        .files
        .iter()
        .find(|(p, _)| p.ends_with("m_Option.go"))
        .expect("m_Option.go emitted when Option.with_default is not inlined");
    let wd_copy = fn_block(option_go, "func F_Option__with_default_x24_s_");
    let wd_header = wd_copy.lines().next().unwrap_or("");
    assert!(
        wd_header.contains("int32") && wd_header.contains("flickrt.Opt[int32]) int32"),
        "expected typed Opt[int32] signature on specialized Option.with_default:\n{wd_copy}"
    );
    assert!(
        !wd_copy.contains("BoxOptInt") && !wd_copy.contains("*flickrt.Data"),
        "specialized Option.with_default must not box Option Int:\n{wd_copy}"
    );
    let (_, uninlined_main) = uninlined_out
        .files
        .iter()
        .find(|(p, _)| p.ends_with("m_App_Main.go"))
        .expect("m_App_Main.go");
    assert!(
        uninlined_main.contains("F_Option__with_default_x24_s_")
            && !uninlined_main.contains("flickrt.BoxOptInt")
            && !uninlined_main.contains("flickrt.WithDefaultOpt"),
        "caller must pass flickrt.Opt[int32] directly without BoxOptInt:\n{uninlined_main}"
    );

    let (artifacts, diags) = build_go_program(src, true);
    assert!(diags.is_empty(), "unexpected diagnostics: {diags:#?}");
    let main_go = find_go_file(&artifacts, "m_App_Main.go");
    assert!(
        !main_go.contains("flickrt.BoxOptInt") && !main_go.contains("flickrt.WithDefaultOpt"),
        "release App.Main must have zero BoxOptInt:\n{main_go}"
    );
    let instances_go = find_go_file(&artifacts, "m_Instances.go");
    let show_opt = fn_block(
        instances_go,
        "func F_Instances__Show_x20__x28_Option_x20_a_x29__x24_show_x24_m_",
    );
    let show_header = show_opt.lines().next().unwrap_or("");
    assert!(
        show_header.contains("flickrt.Opt[int32]) string") && !show_header.contains("d0 "),
        "contextual Show (Option Int) must take Opt[int32] with zero runtime dict:\n{show_opt}"
    );

    assert_eq!(run_emitted_go(&artifacts).trim(), "114:Some 15:None");
}

#[test]
fn ac5_deterministic_builds_stats_and_743_budgets() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root");
    for rel_path in [
        "tools/bench/lists.fl",
        "tools/bench/option.fl",
        "tools/bench/classes.fl",
    ] {
        let src = fs::read_to_string(repo_root.join(rel_path)).expect("read bench source");
        let (art1, d1, r1) = build_go_with(&src, &[], true, &SpecializeConfig::default());
        let (art2, d2, r2) = build_go_with(&src, &[], true, &SpecializeConfig::default());
        assert!(d1.is_empty() && d2.is_empty(), "{rel_path}: {d1:#?}");
        assert_eq!(r1, r2, "non-deterministic report for {rel_path}");
        assert_eq!(art1.len(), art2.len());
        for (a, b) in art1.iter().zip(&art2) {
            assert_eq!(a.path, b.path);
            assert_eq!(
                a.contents, b.contents,
                "non-deterministic Go output in {} for {rel_path}",
                a.path
            );
        }
        assert!(
            r1[0].stats.specialized_instances > 0 && r1[0].go_output_bytes > 0,
            "expected non-zero specialization stats for {rel_path}: {:?}",
            r1[0]
        );
    }

    let bench_lists = fs::read_to_string(repo_root.join("tools/bench/lists.fl")).expect("lists.fl");
    let tiny_instances = SpecializeConfig {
        max_instances: 2,
        ..SpecializeConfig::default()
    };
    let (_, inst_diags, _) = build_go_with(&bench_lists, &[], true, &tiny_instances);
    assert!(
        inst_diags.iter().any(|d| {
            d.code == codes::P012
                && d.message
                    .contains("specialization instantiation count budget exceeded")
        }),
        "expected #743 max_instances diagnostic, got: {inst_diags:#?}"
    );

    for byte_limit in [256, 5_500] {
        let tiny_bytes = SpecializeConfig {
            max_output_bytes: Some(byte_limit),
            ..SpecializeConfig::default()
        };
        let (_, byte_diags, _) = build_go_with(&bench_lists, &[], true, &tiny_bytes);
        assert!(
            byte_diags.iter().any(|d| {
                d.code == codes::P012
                    && d.message
                        .contains("specialization output size (bytes) budget exceeded")
            }),
            "expected #743 max_output_bytes diagnostic at {byte_limit}, got: {byte_diags:#?}"
        );
    }
}

#[test]
fn default_class_method_with_own_constraint_specializes_without_poly_mismatch() {
    let src = r#"module App.Main exposing (main)

import Host
import Platform

class Pretty a =
  pretty : a -> String
  verbose : a -> String
  let verbose x = "<" ++ pretty x ++ ">"
  framed : Show b => (a, b) -> String
  let framed (x, tag) = show tag ++ ": " ++ verbose x

instance Pretty Float =
  let pretty n = show n

instance Pretty Bool =
  let pretty b = if b then "yes" else "no"
  let verbose b = "the answer is " ++ pretty b

wrap_framed : Show b => b -> String
let wrap_framed tag = framed (2, tag)

main : Unit ->{Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (verbose 1)
  Platform.stdout_line (verbose true)
  Platform.stdout_line (framed (2, "n"))
  Platform.stdout_line (framed (true, 42))
  Platform.stdout_line (wrap_framed "ok")
"#;
    let (artifacts, diags) = build_go_program(src, true);
    assert!(diags.is_empty(), "unexpected diagnostics: {diags:#?}");
    let main_go = find_go_file(&artifacts, "m_App_Main.go");
    let framed_float = fn_block(
        main_go,
        "func F_App_Main__Pretty_x20_Float_x24_framed_x24_m_",
    );
    let header = framed_float.lines().next().unwrap_or("");
    assert!(
        !header.contains("d0 ") && !framed_float.contains("flickrt.Poly("),
        "specialized default method with known method-level Show dict must take zero runtime dicts:\n{framed_float}"
    );
    assert_eq!(
        run_emitted_go(&artifacts),
        "<1>\nthe answer is yes\n\"n\": <2>\n42: the answer is yes\n\"ok\": <2>\n"
    );
}
