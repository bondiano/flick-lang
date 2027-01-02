//! Unit and integration tests for the dynamic DAG scheduler, unified CPU/memory
//! budget, fused `opt | llc` pipes, and cross-worker-count determinism (`#2557`).

use std::collections::BTreeMap;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::time::{Duration, Instant};
use std::{env, fs, thread};

use flick_backend::host::runtime::Cancellation;
use flick_backend::{
    Artifact, ArtifactKind, BuildResult, InputRef, StepOutput, Toolchain, ToolchainStep,
};

use super::budget::{
    PoolConfig, ResourceBudget, StepCost, estimate_fused_cost, estimate_step_cost,
};
use super::exec::Failure;
use crate::backends::execute::{Reads, run_with_config};
use crate::backends::tools::Tool;
use crate::backends::tools::tests::script;
use crate::component;

/// Fake `opt`: supports `-o -` (piped stdout) and `-o FILE`, fails on `BAD_IR`,
/// sleeps when IR contains `SLEEP_MS=<n>` or `HANG_PID=<path>`.
const FAKE_OPT: &str = r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  printf '  LLVM version 23.1.3\n'
  exit 0
fi
in_file=""
out_file=""
while [ $# -gt 0 ]; do
  case "$1" in
    -o) out_file="$2"; shift 2 ;;
    -*) shift ;;
    *) in_file="$1"; shift ;;
  esac
done
content=$(cat "$in_file")
case "$content" in
  *BAD_IR*)
    printf 'opt: %s:1:1: error: malformed IR\n' "$in_file" >&2
    exit 1
    ;;
  *HANG_PID=*)
    pidfile=$(printf '%s' "$content" | sed -n 's/.*HANG_PID=\([^ ]*\).*/\1/p')
    sleep 30 &
    echo $! > "$pidfile"
    wait
    exit 0
    ;;
  *SLEEP_MS=*)
    ms=$(printf '%s' "$content" | sed -n 's/.*SLEEP_MS=\([0-9]*\).*/\1/p')
    awk "BEGIN { system(\"sleep \" ($ms / 1000.0)) }"
    ;;
esac
if [ "$out_file" = "-" ]; then
  printf 'BC[%s:%s]' "$in_file" "$content"
else
  printf 'BC[%s:%s]' "$in_file" "$content" > "$out_file"
fi
"#;

/// Fake `llc`: supports `-` stdin / `-o -` stdout and file paths, records marker if `MARK=<path>`.
const FAKE_LLC: &str = r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  printf '  LLVM version 23.1.3\n'
  exit 0
fi
in_file=""
out_file=""
while [ $# -gt 0 ]; do
  case "$1" in
    -o) out_file="$2"; shift 2 ;;
    -) in_file="-"; shift ;;
    -*) shift ;;
    *) in_file="$1"; shift ;;
  esac
done
if [ "$in_file" = "-" ]; then
  bc=$(cat)
else
  bc=$(cat "$in_file")
fi
case "$bc" in
  *MARK=*)
    mfile=$(printf '%s' "$bc" | sed -n 's/.*MARK=\([^] ]*\).*/\1/p')
    printf 'ran\n' > "$mfile"
    ;;
esac
if [ "$out_file" = "-" ]; then
  printf 'OBJ(%s)' "$bc"
else
  printf 'OBJ(%s)' "$bc" > "$out_file"
fi
"#;

/// Fake `clang`: concatenates object inputs in order into `-o OUT`.
const FAKE_CLANG: &str = r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  printf 'clang version 23.1.3\n'
  exit 0
fi
out_file=""
objs=""
while [ $# -gt 0 ]; do
  case "$1" in
    -o) out_file="$2"; shift 2 ;;
    -*) shift ;;
    *) objs="$objs $1"; shift ;;
  esac
done
: > "$out_file"
for f in $objs; do
  cat "$f" >> "$out_file"
  printf '|' >> "$out_file"
done
"#;

pub(super) struct Fixture {
    pub(super) root: PathBuf,
    pub(super) out: PathBuf,
    pub(super) cache: PathBuf,
    pub(super) tools: Vec<Tool>,
}

impl Fixture {
    pub(super) fn new(name: &str) -> Self {
        let root = env::temp_dir().join(format!("flick-llvm-pool-test-{name}-{}", process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("bin")).expect("bin dir");
        script(&root.join("bin/opt"), FAKE_OPT.as_bytes(), 0o755);
        script(&root.join("bin/llc"), FAKE_LLC.as_bytes(), 0o755);
        script(&root.join("bin/clang"), FAKE_CLANG.as_bytes(), 0o755);
        let tools = vec![
            Tool::at_path("opt", &root.join("bin/opt")).expect("fake opt"),
            Tool::at_path("llc", &root.join("bin/llc")).expect("fake llc"),
            Tool::at_path("clang", &root.join("bin/clang")).expect("fake clang"),
        ];
        Self {
            out: root.join("out"),
            cache: root.join("cache"),
            root,
            tools,
        }
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

pub(super) fn token() -> Cancellation {
    Cancellation::new(component::engine().expect("engine"))
}

pub(super) fn multi_cgu_dag(
    tools: &[Tool],
    units: &[(&str, &str)],
    link_flag: &str,
) -> (BuildResult, Vec<usize>) {
    let opt_pin = &tools[0].pin;
    let llc_pin = &tools[1].pin;
    let clang_pin = &tools[2].pin;
    let mut artifacts = Vec::new();
    let mut steps = Vec::new();
    let mut link_deps = Vec::new();
    let mut link_inputs = Vec::new();
    let mut link_args = vec![link_flag.to_owned()];

    for (unit, body) in units {
        let ir_id = format!("ir-{unit}");
        let ll_path = format!("{unit}.ll");
        let bc_id = format!("bc-{unit}");
        let bc_path = format!("{unit}.bc");
        let obj_id = format!("obj-{unit}");
        let obj_path = format!("{unit}.o");
        let opt_id = format!("llvm-opt-{unit}");
        let llc_id = format!("llvm-llc-{unit}");

        artifacts.push(Artifact {
            id: ir_id.clone(),
            path: ll_path.clone(),
            kind: ArtifactKind::Source,
            bytes: body.as_bytes().to_vec(),
        });
        steps.push(ToolchainStep {
            id: opt_id.clone(),
            dependencies: vec![],
            toolchain: opt_pin.clone(),
            arguments: vec![
                "-passes=verify,default<O2>".into(),
                ll_path,
                "-o".into(),
                bc_path.clone(),
            ],
            environment: vec![],
            inputs: vec![InputRef::Artifact(ir_id)],
            outputs: vec![StepOutput {
                id: bc_id.clone(),
                path: bc_path.clone(),
                kind: ArtifactKind::Object,
            }],
        });
        steps.push(ToolchainStep {
            id: llc_id.clone(),
            dependencies: vec![opt_id],
            toolchain: llc_pin.clone(),
            arguments: vec![
                "-mtriple=x86_64-unknown-linux-gnu".into(),
                "-filetype=obj".into(),
                "-O2".into(),
                bc_path,
                "-o".into(),
                obj_path.clone(),
            ],
            environment: vec![],
            inputs: vec![InputRef::Artifact(bc_id)],
            outputs: vec![StepOutput {
                id: obj_id.clone(),
                path: obj_path.clone(),
                kind: ArtifactKind::Object,
            }],
        });
        link_deps.push(llc_id);
        link_inputs.push(InputRef::Artifact(obj_id));
        link_args.push(obj_path);
    }
    link_args.push("-o".into());
    link_args.push("app".into());
    steps.push(ToolchainStep {
        id: "native-link".into(),
        dependencies: link_deps,
        toolchain: clang_pin.clone(),
        arguments: link_args,
        environment: vec![],
        inputs: link_inputs,
        outputs: vec![StepOutput {
            id: "exe".into(),
            path: "app".into(),
            kind: ArtifactKind::Executable,
        }],
    });
    let order: Vec<usize> = (0..steps.len()).collect();
    (
        BuildResult {
            artifacts,
            steps,
            runtime_dependencies: vec![],
            launches: vec![],
            diagnostics: vec![],
        },
        order,
    )
}

pub(super) fn leftover_job_dirs(pool_root: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    for worker in fs::read_dir(pool_root).into_iter().flatten().flatten() {
        if worker.path().is_dir() {
            for entry in fs::read_dir(worker.path()).into_iter().flatten().flatten() {
                found.push(entry.path());
            }
        }
    }
    found
}

#[test]
fn resource_budget_bounds_cpu_thinlto_and_memory_without_deadlock() {
    let thin_link = ToolchainStep {
        id: "native-link".into(),
        dependencies: vec![],
        toolchain: Toolchain {
            id: "clang".into(),
            version: "23.1.3".into(),
            sha256: "0".repeat(64),
        },
        arguments: vec![
            "-flto=thin".into(),
            "-fuse-ld=lld".into(),
            "-Wl,--threads=4".into(),
            "-Wl,--thinlto-jobs=4".into(),
            "a.o".into(),
            "-o".into(),
            "app".into(),
        ],
        environment: vec![],
        inputs: vec![],
        outputs: vec![StepOutput {
            id: "exe".into(),
            path: "app".into(),
            kind: ArtifactKind::Executable,
        }],
    };
    let link_cost = estimate_step_cost(&thin_link, 1024, 4);
    assert_eq!(link_cost.cpu_slots, 4);
    assert!(link_cost.mem_mb >= 768);

    let mut budget = ResourceBudget::new(4, 2048);
    assert!(budget.can_admit(link_cost));
    budget.acquire(link_cost);
    assert!(!budget.can_admit(estimate_fused_cost(1024)));
    budget.release(link_cost);
    assert_eq!(budget.active_jobs(), 0);

    let mut tight = ResourceBudget::new(4, 400);
    let heavy = StepCost {
        cpu_slots: 1,
        mem_mb: 512,
    };
    assert!(tight.can_admit(heavy), "idle budget must always admit");
    tight.acquire(heavy);
    assert!(!tight.can_admit(StepCost {
        cpu_slots: 1,
        mem_mb: 64
    }));
}

#[test]
fn dynamic_dag_starts_downstream_llc_without_waiting_for_slow_sibling_opt() {
    let fx = Fixture::new("no-wave-barrier");
    let marker = fx.root.join("fast_llc_done");
    let slow_ir = "SLEEP_MS=400".to_owned();
    let fast_ir = format!("MARK={}", marker.display());
    let (result, order) = multi_cgu_dag(
        &fx.tools,
        &[("cgu_slow", &slow_ir), ("cgu_fast", &fast_ir)],
        "-O2",
    );
    let cfg = PoolConfig {
        max_workers: 2,
        mem_budget_mb: 4096,
        pool_threshold: 2,
        fresh_tools: true,
        recycle_after_jobs: 64,
    };
    let watched = marker.clone();
    let started = Instant::now();
    let observer = thread::spawn(move || {
        let deadline = Instant::now() + Duration::from_secs(5);
        while !watched.is_file() && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(5));
        }
        started.elapsed()
    });
    let (outs, _) = run_with_config(
        &result,
        &order,
        &BTreeMap::new(),
        &Reads::new(),
        &fx.tools,
        &fx.out,
        &token(),
        None,
        &cfg,
    )
    .expect("dynamic DAG succeeds");
    let fast_llc_at = observer.join().expect("observer");
    assert!(
        fast_llc_at < Duration::from_millis(300),
        "expected downstream llc to finish before 400ms slow sibling opt, took {fast_llc_at:?}"
    );
    assert!(
        outs.last()
            .expect("exe")
            .contents
            .starts_with(b"OBJ(BC[cgu_slow.ll:")
    );
}

fn pool_cfg(max_workers: usize, fresh_tools: bool) -> PoolConfig {
    PoolConfig {
        max_workers,
        mem_budget_mb: 4096,
        pool_threshold: 2,
        fresh_tools,
        recycle_after_jobs: 64,
    }
}

#[test]
fn deterministic_outputs_across_worker_counts_and_fresh_cache_interop() {
    let fx = Fixture::new("determinism");
    let units = [
        ("cgu0", "fn_0"),
        ("cgu1", "fn_1"),
        ("cgu2", "fn_2"),
        ("cgu3", "fn_3"),
    ];
    let (result, order) = multi_cgu_dag(&fx.tools, &units, "-O2");

    let mut baselines = Vec::new();
    for (workers, fresh) in [(1, false), (2, false), (4, false), (4, true)] {
        let (outs, stats) = run_with_config(
            &result,
            &order,
            &BTreeMap::new(),
            &Reads::new(),
            &fx.tools,
            &fx.out,
            &token(),
            None,
            &pool_cfg(workers, fresh),
        )
        .expect("build succeeds");
        assert_eq!((stats.object_misses, stats.link_misses), (8, 1));
        baselines.push(outs);
    }
    for other in &baselines[1..] {
        assert_eq!(baselines[0], *other);
    }

    let (out_warm, s_warm) = run_with_config(
        &result,
        &order,
        &BTreeMap::new(),
        &Reads::new(),
        &fx.tools,
        &fx.out,
        &token(),
        Some(&fx.cache),
        &pool_cfg(4, false),
    )
    .expect("warm seed");
    assert_eq!((s_warm.object_misses, s_warm.link_misses), (8, 1));
    let (out_fresh, s_fresh) = run_with_config(
        &result,
        &order,
        &BTreeMap::new(),
        &Reads::new(),
        &fx.tools,
        &fx.out,
        &token(),
        Some(&fx.cache),
        &pool_cfg(4, true),
    )
    .expect("fresh hit");
    assert_eq!(
        (
            s_fresh.object_hits,
            s_fresh.object_misses,
            s_fresh.link_hits,
            s_fresh.link_misses
        ),
        (8, 0, 1, 0)
    );
    assert_eq!(out_warm, out_fresh);
}

#[test]
fn equivalent_diagnostics_across_worker_counts_on_malformed_ir() {
    let fx = Fixture::new("diag-det");
    let (bad_res, bad_ord) = multi_cgu_dag(
        &fx.tools,
        &[("cgu0", "ok_0"), ("cgu1", "BAD_IR"), ("cgu2", "ok_2")],
        "-O2",
    );
    let mut errors = Vec::new();
    for workers in [1, 2, 4] {
        let Err(Failure::Step(why)) = run_with_config(
            &bad_res,
            &bad_ord,
            &BTreeMap::new(),
            &Reads::new(),
            &fx.tools,
            &fx.out,
            &token(),
            None,
            &pool_cfg(workers, false),
        ) else {
            panic!("expected malformed IR failure");
        };
        assert!(
            why.contains("llvm-opt-cgu1") && why.contains("malformed IR"),
            "{why}"
        );
        errors.push(why);
    }
    assert_eq!(errors[0], errors[1]);
    assert_eq!(errors[1], errors[2]);
}

#[test]
fn real_llvm_multi_cgu_deterministic_across_worker_counts_and_fresh_mode() {
    let (Ok(opt), Ok(llc), Ok(clang)) = (
        Tool::find("opt", None),
        Tool::find("llc", None),
        Tool::find("clang", None),
    ) else {
        return;
    };
    let root = env::temp_dir().join(format!("flick-llvm-real-pool-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    let out = root.join("out");
    let cache = root.join("cache");
    fs::create_dir_all(&out).expect("out dir");
    let tools = [opt, llc, clang];
    let units = [
        (
            "u0",
            "define dso_local i32 @u0() {\nentry:\n  ret i32 10\n}\n",
        ),
        (
            "u1",
            "define dso_local i32 @u1() {\nentry:\n  ret i32 20\n}\n",
        ),
        (
            "u2",
            "define dso_local i32 @u2() {\nentry:\n  ret i32 12\n}\n",
        ),
        (
            "main",
            "declare i32 @u0()\ndeclare i32 @u1()\ndeclare i32 @u2()\ndefine dso_local i32 @main() {\nentry:\n  %a = call i32 @u0()\n  %b = call i32 @u1()\n  %c = call i32 @u2()\n  %ab = add i32 %a, %b\n  %abc = add i32 %ab, %c\n  ret i32 %abc\n}\n",
        ),
    ];
    let (result, order) = multi_cgu_dag(&tools, &units, "-O2");

    let mut runs = Vec::new();
    for (workers, fresh) in [(1, false), (2, false), (4, false), (4, true)] {
        let (outs, _) = run_with_config(
            &result,
            &order,
            &BTreeMap::new(),
            &Reads::new(),
            &tools,
            &out,
            &token(),
            None,
            &pool_cfg(workers, fresh),
        )
        .expect("real LLVM multi-CGU build");
        runs.push(
            outs[..8]
                .iter()
                .map(|a| (a.path.clone(), a.contents.clone()))
                .collect::<Vec<_>>(),
        );
        let exe = out.join(format!("app-{workers}-{fresh}"));
        fs::write(&exe, &outs.last().expect("exe").contents).expect("write exe");
        fs::set_permissions(&exe, fs::Permissions::from_mode(0o755)).expect("chmod");
        assert_eq!(
            Command::new(&exe).status().expect("run exe").code(),
            Some(42)
        );
    }
    for other in &runs[1..] {
        assert_eq!(runs[0], *other);
    }

    let (_, s1) = run_with_config(
        &result,
        &order,
        &BTreeMap::new(),
        &Reads::new(),
        &tools,
        &out,
        &token(),
        Some(&cache),
        &pool_cfg(4, false),
    )
    .expect("warm cache seed");
    assert_eq!((s1.object_misses, s1.link_misses), (8, 1));
    let (_, s2) = run_with_config(
        &result,
        &order,
        &BTreeMap::new(),
        &Reads::new(),
        &tools,
        &out,
        &token(),
        Some(&cache),
        &pool_cfg(4, true),
    )
    .expect("fresh cache hit");
    assert_eq!(
        (
            s2.object_hits,
            s2.object_misses,
            s2.link_hits,
            s2.link_misses
        ),
        (8, 0, 1, 0)
    );
    let _ = fs::remove_dir_all(&root);
}
