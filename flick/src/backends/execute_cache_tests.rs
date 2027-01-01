//! Verified step cache, pure link-option object reuse, corruption recovery,
//! cancellation safety, and concurrent wave execution tests (`#2556`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;
use std::{env, fs, process, slice, thread};

use flick_backend::host::runtime::Cancellation;
use flick_backend::{
    Artifact, ArtifactKind, BuildResult, InputRef, StepOutput, Toolchain, ToolchainStep,
};

use super::{Failure, Reads, run_with_cache};
use crate::backends::tools::Tool;
use crate::backends::tools::tests::script;
use crate::component;

const COUNTING_TOOL: &str = r#"#!/bin/sh
case "$1" in
--version) echo v1.0.0 ;;
obj)
  echo x >> "$2"
  cat "$3" > "$4"
  ;;
link)
  echo x >> "$2"
  shift 2
  out="$1"
  flag="$2"
  shift 2
  printf "LINK:%s:" "$flag" > "$out"
  cat "$@" >> "$out"
  ;;
sleep_fail)
  sleep 2
  exit 1
  ;;
esac
"#;

struct CacheCase {
    root: PathBuf,
    out: PathBuf,
    cache: PathBuf,
    obj_log: PathBuf,
    link_log: PathBuf,
    tool: Tool,
}

fn cache_case(name: &str) -> CacheCase {
    let root = env::temp_dir().join(format!("flick-step-cache-{name}-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(root.join("bin")).expect("bin dir");
    script(&root.join("bin/node"), COUNTING_TOOL.as_bytes(), 0o755);
    let tool = Tool::at_path("node", &root.join("bin/node")).expect("fake tool");
    CacheCase {
        out: root.join("out"),
        cache: root.join("cache"),
        obj_log: root.join("obj.log"),
        link_log: root.join("link.log"),
        root,
        tool,
    }
}

fn line_count(path: &Path) -> usize {
    fs::read_to_string(path).map_or(0, |s| s.lines().count())
}

fn two_cgu_dag(
    pin: &Toolchain,
    obj_log: &Path,
    link_log: &Path,
    a_bytes: &[u8],
    b_bytes: &[u8],
    link_flag: &str,
) -> (BuildResult, Vec<usize>) {
    let step_a = ToolchainStep {
        id: "obj-a".into(),
        dependencies: vec![],
        toolchain: pin.clone(),
        arguments: vec![
            "obj".into(),
            obj_log.display().to_string(),
            "a.ll".into(),
            "a.o".into(),
        ],
        environment: vec![],
        inputs: vec![InputRef::Artifact("ir-a".into())],
        outputs: vec![StepOutput {
            id: "o-a".into(),
            path: "a.o".into(),
            kind: ArtifactKind::Object,
        }],
    };
    let step_b = ToolchainStep {
        id: "obj-b".into(),
        dependencies: vec![],
        toolchain: pin.clone(),
        arguments: vec![
            "obj".into(),
            obj_log.display().to_string(),
            "b.ll".into(),
            "b.o".into(),
        ],
        environment: vec![],
        inputs: vec![InputRef::Artifact("ir-b".into())],
        outputs: vec![StepOutput {
            id: "o-b".into(),
            path: "b.o".into(),
            kind: ArtifactKind::Object,
        }],
    };
    let link = ToolchainStep {
        id: "native-link".into(),
        dependencies: vec!["obj-a".into(), "obj-b".into()],
        toolchain: pin.clone(),
        arguments: vec![
            "link".into(),
            link_log.display().to_string(),
            "app".into(),
            link_flag.into(),
            "a.o".into(),
            "b.o".into(),
        ],
        environment: vec![],
        inputs: vec![
            InputRef::Artifact("o-a".into()),
            InputRef::Artifact("o-b".into()),
        ],
        outputs: vec![StepOutput {
            id: "exe".into(),
            path: "app".into(),
            kind: ArtifactKind::Executable,
        }],
    };
    let result = BuildResult {
        artifacts: vec![
            Artifact {
                id: "ir-a".into(),
                path: "a.ll".into(),
                kind: ArtifactKind::Source,
                bytes: a_bytes.to_vec(),
            },
            Artifact {
                id: "ir-b".into(),
                path: "b.ll".into(),
                kind: ArtifactKind::Source,
                bytes: b_bytes.to_vec(),
            },
        ],
        steps: vec![step_a, step_b, link],
        runtime_dependencies: vec![],
        launches: vec![],
        diagnostics: vec![],
    };
    (result, vec![0, 1, 2])
}

fn token() -> Cancellation {
    Cancellation::new(component::engine().expect("engine"))
}

#[test]
fn step_cache_reuses_unchanged_cgus_and_pure_link_change_reuses_objects() {
    let c = cache_case("reuse");
    let pin = c.tool.pin.clone();
    let sources = BTreeMap::new();
    let reads = Reads::new();

    // 1. Cold build: 2 object misses + 1 link miss.
    let (r1, o1) = two_cgu_dag(&pin, &c.obj_log, &c.link_log, b"A1|", b"B1|", "normal");
    let (out1, s1) = run_with_cache(
        &r1,
        &o1,
        &sources,
        &reads,
        slice::from_ref(&c.tool),
        &c.out,
        &token(),
        Some(&c.cache),
    )
    .unwrap_or_else(|_| panic!("cold build"));
    assert_eq!(
        (
            s1.object_hits,
            s1.object_misses,
            s1.link_hits,
            s1.link_misses
        ),
        (0, 2, 0, 1)
    );
    assert_eq!(line_count(&c.obj_log), 2);
    assert_eq!(line_count(&c.link_log), 1);
    assert_eq!(out1[2].contents, b"LINK:normal:A1|B1|");

    // 2. No-op rebuild: 100% cache hit, 0 tool invocations!
    let (out2, s2) = run_with_cache(
        &r1,
        &o1,
        &sources,
        &reads,
        slice::from_ref(&c.tool),
        &c.out,
        &token(),
        Some(&c.cache),
    )
    .unwrap_or_else(|_| panic!("noop build"));
    assert_eq!(
        (
            s2.object_hits,
            s2.object_misses,
            s2.link_hits,
            s2.link_misses
        ),
        (2, 0, 1, 0)
    );
    assert_eq!(line_count(&c.obj_log), 2);
    assert_eq!(line_count(&c.link_log), 1);
    assert_eq!(out2[2].contents, b"LINK:normal:A1|B1|");

    // 3. Edit only branch A: B hits, only A + link miss!
    let (r3, o3) = two_cgu_dag(&pin, &c.obj_log, &c.link_log, b"A2|", b"B1|", "normal");
    let (out3, s3) = run_with_cache(
        &r3,
        &o3,
        &sources,
        &reads,
        slice::from_ref(&c.tool),
        &c.out,
        &token(),
        Some(&c.cache),
    )
    .unwrap_or_else(|_| panic!("branch edit"));
    assert_eq!(
        (
            s3.object_hits,
            s3.object_misses,
            s3.link_hits,
            s3.link_misses
        ),
        (1, 1, 0, 1)
    );
    assert_eq!(line_count(&c.obj_log), 3);
    assert_eq!(line_count(&c.link_log), 2);
    assert_eq!(out3[2].contents, b"LINK:normal:A2|B1|");

    // 4. Pure link-option change ("strip"): ALL objects hit, ONLY link runs!
    let (r4, o4) = two_cgu_dag(&pin, &c.obj_log, &c.link_log, b"A2|", b"B1|", "strip");
    let (out4, s4) = run_with_cache(
        &r4,
        &o4,
        &sources,
        &reads,
        slice::from_ref(&c.tool),
        &c.out,
        &token(),
        Some(&c.cache),
    )
    .unwrap_or_else(|_| panic!("pure link change"));
    assert_eq!(
        (
            s4.object_hits,
            s4.object_misses,
            s4.link_hits,
            s4.link_misses
        ),
        (2, 0, 0, 1)
    );
    assert_eq!(line_count(&c.obj_log), 3);
    assert_eq!(line_count(&c.link_log), 3);
    assert_eq!(out4[2].contents, b"LINK:strip:A2|B1|");

    let _ = fs::remove_dir_all(&c.root);
}

#[test]
fn damaged_step_cache_entry_lazily_recovers_and_heals() {
    let c = cache_case("corrupt");
    let pin = c.tool.pin.clone();
    let (r, o) = two_cgu_dag(&pin, &c.obj_log, &c.link_log, b"A|", b"B|", "normal");
    let sources = BTreeMap::new();
    let reads = Reads::new();

    run_with_cache(
        &r,
        &o,
        &sources,
        &reads,
        slice::from_ref(&c.tool),
        &c.out,
        &token(),
        Some(&c.cache),
    )
    .unwrap_or_else(|_| panic!("seed"));

    // Corrupt the record of every step on disk.
    let mut corrupted = 0;
    for shard in fs::read_dir(c.cache.join("steps"))
        .expect("shards")
        .flatten()
    {
        if shard.path().is_dir() {
            for entry in fs::read_dir(shard.path()).expect("entries").flatten() {
                fs::write(entry.path(), b"corrupted-garbage-bytes").expect("corrupt");
                corrupted += 1;
            }
        }
    }
    assert!(corrupted >= 3, "expected >= 3 cached step entries");

    // Next build detects invalid checksums, lazily rebuilds, and heals the cache.
    let (out, stats) = run_with_cache(
        &r,
        &o,
        &sources,
        &reads,
        slice::from_ref(&c.tool),
        &c.out,
        &token(),
        Some(&c.cache),
    )
    .unwrap_or_else(|_| panic!("recover"));
    assert_eq!(
        (
            stats.object_hits,
            stats.object_misses,
            stats.link_hits,
            stats.link_misses
        ),
        (0, 2, 0, 1)
    );
    assert_eq!(out[2].contents, b"LINK:normal:A|B|");

    // Subsequent build hits the healed entries cleanly.
    let (_, stats2) = run_with_cache(
        &r,
        &o,
        &sources,
        &reads,
        slice::from_ref(&c.tool),
        &c.out,
        &token(),
        Some(&c.cache),
    )
    .unwrap_or_else(|_| panic!("healed hit"));
    assert_eq!(
        (
            stats2.object_hits,
            stats2.object_misses,
            stats2.link_hits,
            stats2.link_misses
        ),
        (2, 0, 1, 0)
    );

    let _ = fs::remove_dir_all(&c.root);
}

#[test]
fn cancelled_step_publishes_no_cache_entry_and_concurrent_builds_stay_consistent() {
    let c = cache_case("concurrent");
    let pin = c.tool.pin.clone();
    let cancel_step = ToolchainStep {
        id: "slow-link".into(),
        dependencies: vec![],
        toolchain: pin.clone(),
        arguments: vec!["sleep_fail".into()],
        environment: vec![],
        inputs: vec![],
        outputs: vec![StepOutput {
            id: "exe".into(),
            path: "app".into(),
            kind: ArtifactKind::Executable,
        }],
    };
    let cancel_result = BuildResult {
        artifacts: vec![],
        steps: vec![cancel_step],
        runtime_dependencies: vec![],
        launches: vec![],
        diagnostics: vec![],
    };
    let cancel = token();
    let cancel_clone = cancel.clone();
    let stopper = thread::spawn(move || {
        thread::sleep(Duration::from_millis(50));
        cancel_clone.cancel();
    });
    let res = run_with_cache(
        &cancel_result,
        &[0],
        &BTreeMap::new(),
        &Reads::new(),
        slice::from_ref(&c.tool),
        &c.out,
        &cancel,
        Some(&c.cache),
    );
    stopper.join().expect("stopper");
    assert!(matches!(res, Err(Failure::Cancelled)));
    assert!(
        !c.cache.exists(),
        "cancelled step must publish no cache entry"
    );

    // Run 4 concurrent builds against the exact same shared step cache directory.
    let cache = Arc::new(c.cache.clone());
    let root = Arc::new(c.root.clone());
    let tool_path = root.join("bin/node");
    let mut handles = Vec::new();
    for tid in 0..4 {
        let cache = Arc::clone(&cache);
        let out = root.join(format!("out-{tid}"));
        let obj_log = root.join(format!("obj-{tid}.log"));
        let link_log = root.join(format!("link-{tid}.log"));
        let tool_path = tool_path.clone();
        handles.push(thread::spawn(move || {
            let tool = Tool::at_path("node", &tool_path).expect("tool");
            let (r, o) = two_cgu_dag(&tool.pin, &obj_log, &link_log, b"CONC_A|", b"CONC_B|", "ok");
            let (outs, _) = run_with_cache(
                &r,
                &o,
                &BTreeMap::new(),
                &Reads::new(),
                slice::from_ref(&tool),
                &out,
                &token(),
                Some(&cache),
            )
            .unwrap_or_else(|_| panic!("concurrent build {tid}"));
            outs[2].contents.clone()
        }));
    }
    for h in handles {
        assert_eq!(h.join().expect("join"), b"LINK:ok:CONC_A|CONC_B|");
    }

    let _ = fs::remove_dir_all(&c.root);
}
