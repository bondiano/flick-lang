//! Issue #1779 regression tests: static Go stream fusion, chunked
//! `Stream.map_effect`, typed `Ref Int` get/set, and typed `Queue.offer_all`
//! (`List.range` and typed slices) without `BoxListInt` or `Apply`/`Apply2`.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use super::specialize::SpecializeConfig;
use super::specialize_tests::run_emitted_go;
use crate::build::{self, Artifact, Settings};
use crate::codegen::Labels;
use crate::diagnostics::Severity;
use crate::project::config::{Build, Dependency, Kind, TestConfig, official_source};
use crate::project::{self, Config, Host, Project};
use crate::source::{FileId, SourceMap, Span};
use crate::types::Thresholds;

struct OverlayHost {
    files: BTreeMap<PathBuf, Vec<u8>>,
}

impl Host for OverlayHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if let Some(bytes) = self.files.get(path) {
            return Ok(bytes.clone());
        }
        fs::read(path)
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

fn build_stream_go(src: &str, release: bool) -> Vec<Artifact> {
    let root = PathBuf::from("/p/src/App/Main.fl");
    let mut files = BTreeMap::new();
    files.insert(root.clone(), src.as_bytes().to_vec());
    let host = OverlayHost { files };
    let mut sources = SourceMap::default();
    let cfg_file = sources.add("flick.toml", String::new());
    let dependencies = ["std", "stream"]
        .into_iter()
        .map(|dep| Dependency {
            name: dep.to_owned(),
            source: official_source(dep, crate::VERSION),
            span: Span::new(cfg_file, 0, 0),
        })
        .collect();
    let project = Project {
        root: PathBuf::from("/p"),
        config_file: cfg_file,
        workspace: None,
        config: Config {
            kind: Kind::Lib,
            source_dir: "src".into(),
            test_dir: "test".into(),
            proof_dir: "proofs".into(),
            entries: Vec::new(),
            dependencies,
            target_dependencies: Vec::new(),
            package: None,
            host: None,
            build: Build::default(),
            targets: BTreeMap::new(),
            memory: BTreeMap::new(),
            sql_dialect: Default::default(),
            allow: Vec::new(),
            max_params_by_function: Vec::new(),
            std_prelude: true,
            no_let_assert: false,
            unused_proof_premises: false,
            thresholds: Thresholds::default(),
            plugins: BTreeMap::new(),
            tools: BTreeMap::new(),
            test: TestConfig::default(),
        },
    };
    let (diags, compilation) = project::compile(&host, &mut sources, Some(&project), &[root]);
    let errs: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errs.is_empty(), "compile errors: {errs:#?}");
    let entries = [("main".to_owned(), "App.Main".to_owned())];
    let source_path = |f: FileId| format!("file:{}", f.index());
    let source_dir = |_: &str| Some(PathBuf::from("/p/src/App"));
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
    let (artifacts, go_diags, _) = build::go::emit_with_specialize(
        &compilation,
        &sources,
        &settings,
        (&[], false),
        &SpecializeConfig::default(),
        &|_| None,
    );
    assert!(go_diags.is_empty(), "go codegen diagnostics: {go_diags:#?}");
    artifacts
}

fn find_go<'a>(artifacts: &'a [Artifact], suffix: &str) -> &'a str {
    artifacts
        .iter()
        .find_map(|a| a.path.ends_with(suffix).then_some(a.contents.as_str()))
        .unwrap_or_else(|| {
            let paths: Vec<_> = artifacts.iter().map(|a| a.path.as_str()).collect();
            panic!("missing `{suffix}` in {paths:?}")
        })
}

fn fn_block<'a>(src: &'a str, header_prefix: &str) -> &'a str {
    let start = src
        .find(header_prefix)
        .unwrap_or_else(|| panic!("missing `{header_prefix}` in:\n{src}"));
    let rest = &src[start..];
    let end = rest
        .find("\n}\n")
        .map_or(rest.len(), |idx| idx + "\n}\n".len());
    &rest[..end]
}

#[test]
fn streams_bench_fuses_all_pipelines_with_zero_value_buffers_and_box_list_int() {
    let bench_src = include_str!("../../../../tools/bench/streams/src/App/Main.fl");
    let rel = build_stream_go(bench_src, true);
    let main_go = find_go(&rel, "m_App_Main.go");

    let pure_fn = fn_block(main_go, "func F_App_Main__pure_part(");
    assert!(
        !pure_fn.contains("[]flickrt.Value")
            && !pure_fn.contains("flickrt.Value")
            && !pure_fn.contains("flickrt.AsInt")
            && !pure_fn.contains("flickrt.Apply")
            && !pure_fn.contains("StreamRange")
            && !pure_fn.contains("StreamMap")
            && !pure_fn.contains("StreamFilter")
            && !pure_fn.contains("StreamRunFold"),
        "pure_part was not fully fused and unboxed:\n{pure_fn}"
    );
    assert!(
        pure_fn.contains("flickrt.Check(fb)") || pure_fn.contains("flickrt.Check(localFb)"),
        "pure_part missing cooperative flickrt.Check:\n{pure_fn}"
    );

    let eff_fn = fn_block(main_go, "func F_App_Main__effect_part(");
    assert!(
        !eff_fn.contains("[]flickrt.Value")
            && !eff_fn.contains("flickrt.AsInt")
            && !eff_fn.contains("flickrt.Apply")
            && !eff_fn.contains("StreamMapEffect")
            && !eff_fn.contains("StreamRunFold"),
        "effect_part was not fully fused and unboxed:\n{eff_fn}"
    );
    assert!(
        eff_fn.contains("var l_state int32")
            && !eff_fn.contains("flickrt.RefMake")
            && !eff_fn.contains("flickrt.RefGet")
            && !eff_fn.contains("flickrt.RefSet"),
        "effect_part should unbox non-escaping Ref Int to a plain int32 local:\n{eff_fn}"
    );
    assert!(
        eff_fn.contains("flickrt.Check(fb)"),
        "effect_part missing cooperative flickrt.Check(fb):\n{eff_fn}"
    );

    let q_fn = fn_block(main_go, "func F_App_Main__queue_part(");
    assert!(
        !q_fn.contains("BoxListInt")
            && !q_fn.contains("flickrt.Apply2")
            && !q_fn.contains("StreamFromQueue")
            && !q_fn.contains("StreamRunFold"),
        "queue_part still boxes List.range or uses unfused queue stream:\n{q_fn}"
    );
    assert!(
        q_fn.contains("flickrt.QueueOfferAllRange")
            && q_fn.contains("flickrt.QueueTakeAllChunkInt"),
        "queue_part missing QueueOfferAllRange/QueueTakeAllChunkInt:\n{q_fn}"
    );
    for forbidden in [
        "flickrt/filesystem.go",
        "flickrt/regexp.go",
        "flickrt/testing.go",
        "flickrt/arbitrary.go",
    ] {
        assert!(
            !rel.iter().any(|a| a.path.ends_with(forbidden)),
            "streams benchmark must not reach {forbidden}"
        );
    }

    let rel_out = run_emitted_go(&rel);
    assert_eq!(rel_out, "-1618776800 -2083774016 705082704\n");
}

const FUSED_STREAM_CASES_SRC: &str = r#"module App.Main exposing (main)

import Stream
import Queue
import List
import Int
import Ref
import Host
import Platform

test_unwrap_fallback : Unit ->{} List (Option Int)
let test_unwrap_fallback () =
  Stream.range 1 3
  |> Stream.map (fun x ->
    let o : Option Int = if x == 2 then None else Some x
    let v = o?
    Some (v * 10)
  )
  |> Stream.run_collect

mark : Ref String -> String -> a ->{State} a
let mark order s v =
  Ref.set order (Ref.get order ++ s)
  v

main : Unit ->{State, Host.Console, Async; AppError} Unit
let main () =
  // Shadowed param names across map, filter, map_effect, run_fold + drop + take
  let calls = Ref.make 0
  let folded =
    Stream.range 1 20
    |> Stream.map (fun x ->
      let doubled = x * 2
      doubled
    )
    |> Stream.filter (fun x ->
      let rem = x % 4
      rem == 0
    )
    |> Stream.drop 1
    |> Stream.map_effect (fun x ->
      Ref.set calls (Ref.get calls + 1)
      x + 1
    )
    |> Stream.take 3
    |> Stream.run_fold 0 (fun acc x ->
      let sum = acc + x
      sum
    )

  // take 0 must never invoke upstream map_effect
  let zero_calls = Ref.make 0
  let zero_res =
    Stream.range 1 10
    |> Stream.map_effect (fun x ->
      Ref.set zero_calls (Ref.get zero_calls + 1)
      x
    )
    |> Stream.take 0
    |> Stream.run_count

  // take before filter stops upstream even if last taken item fails filter
  let stop_calls = Ref.make 0
  let stop_res =
    Stream.range 1 20
    |> Stream.map_effect (fun x ->
      Ref.set stop_calls (Ref.get stop_calls + 1)
      x
    )
    |> Stream.take 4
    |> Stream.filter (fun x ->
      let rem = x % 2
      rem == 1
    )
    |> Stream.run_collect

  // from_list + run_sum + run_count + run_drain
  let drained = Ref.make 0
  Stream.from_list [10, 20, 30, 40]
  |> Stream.drop 1
  |> Stream.take 2
  |> Stream.map_effect (fun x ->
    Ref.set drained (Ref.get drained + x)
    x
  )
  |> Stream.run_drain
  let sum_val =
    Stream.from_list [1, 2, 3, 4]
    |> Stream.map Int.to_float
    |> Stream.run_sum
  let cnt_val =
    Stream.range 5 4
    |> Stream.run_count

  // Queue.offer_all with List.range AND typed slice (no BoxListInt)
  let q : Queue.Queue none Int = Queue.unbounded ()
  let _ = Queue.offer_all (List.range 1 4) q
  let _ = Queue.offer_all [10, 20] q
  let _ = Queue.end q
  let q_col = Stream.from_queue q |> Stream.run_collect

  // Eval order: piped vs direct
  let order = Ref.make ""
  let direct_res =
    Stream.run_fold (mark order "I" 0) (+) (Stream.take (mark order "T" 2) (Stream.range (mark order "L" 1) (mark order "H" 5)))
  let piped_res =
    Stream.range (mark order "l" 1) (mark order "h" 5)
    |> Stream.take (mark order "t" 2)
    |> Stream.run_fold (mark order "i" 0) (+)

  let unwrap_res = test_unwrap_fallback ()
  Platform.stdout_line
    (show folded
      ++ "|" ++ show (Ref.get calls)
      ++ "|" ++ show zero_res
      ++ "|" ++ show (Ref.get zero_calls)
      ++ "|" ++ show stop_res
      ++ "|" ++ show (Ref.get stop_calls)
      ++ "|" ++ show (Ref.get drained)
      ++ "|" ++ show sum_val
      ++ "|" ++ show cnt_val
      ++ "|" ++ show q_col
      ++ "|" ++ show direct_res
      ++ "|" ++ show piped_res
      ++ "|" ++ Ref.get order
      ++ "|" ++ show unwrap_res)
"#;

#[test]
fn fused_stream_stages_sinks_shadowing_take_and_queue_slices_match_debug() {
    let dbg = build_stream_go(FUSED_STREAM_CASES_SRC, false);
    let rel = build_stream_go(FUSED_STREAM_CASES_SRC, true);

    let main_go = find_go(&rel, "m_App_Main.go");
    let main_fn = fn_block(main_go, "func F_App_Main__main(");
    assert!(
        !main_fn.contains("BoxListInt"),
        "Queue.offer_all still boxes List.range/slice:\n{main_fn}"
    );
    assert!(
        main_fn.contains("flickrt.QueueOfferAllRange")
            && main_fn.contains("flickrt.QueueOfferAllSlice"),
        "missing QueueOfferAllRange/QueueOfferAllSlice:\n{main_fn}"
    );

    let dbg_out = run_emitted_go(&dbg);
    let rel_out = run_emitted_go(&rel);
    assert_eq!(dbg_out, rel_out, "debug vs release stdout mismatch");
    assert_eq!(
        rel_out,
        "39|3|0|0|[1, 3]|4|50|10|0|[1, 2, 3, 10, 20]|3|3|ITLHlhti|[Some 10, None, Some 30]\n"
    );
}

#[test]
fn optimize_selects_stream_fusion_per_function() {
    let source = "\
module App.Main exposing (main)

import Stream
import Host
import Platform

@optimize(speed)
@inline never
fast : Int -> Int
let fast n = Stream.range 1 n |> Stream.run_count

@optimize(size)
@inline never
compact : Int -> Int
let compact n = Stream.range 1 n |> Stream.run_count

@optimize(none)
trace : Int -> Int
let trace n = Stream.range 1 n |> Stream.run_count

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (fast 4, compact 4, trace 4))
";
    let rel = build_stream_go(source, true);
    let main_go = find_go(&rel, "m_App_Main.go");
    for name in ["fast", "compact", "trace"] {
        let body = fn_block(main_go, &format!("func F_App_Main__{name}("));
        assert_eq!(body.contains("for "), name == "fast", "{body}");
    }
    assert_eq!(run_emitted_go(&rel), "(4, 4, 4)\n");
}
