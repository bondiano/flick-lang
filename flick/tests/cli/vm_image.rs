//! CLI integration tests for `flick build --target vm` and `flick run --target vm <image.fvm>`.

use std::env;
use std::fs;
use std::path::Path;
use std::process::{self, Command, Output};

#[cfg(feature = "vm")]
use flick_vm::tier1::Prepared;

use crate::common::{APP, project};

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn flick_no_path(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("PATH", "")
        .output()
        .expect("flick runs without PATH")
}

#[cfg(feature = "vm")]
#[test]
fn release_vm_preserves_closed_record_slots_in_the_image() {
    use flick_core::ir::memory::Name;
    use flick_core::repl::{PrintLimits, PrintableValue, TypePrintContext};
    use flick_vm::image::VmImage;
    use flick_vm::session::{PrintableEvalOutcome, VmSession};
    use flick_vm::tier0::HostMode;
    use flick_vm::tier1::{self, DisasmScope};

    let source = r"module App.Main exposing (main, read_x, open_x, closed_total)

import Host
import Platform

type alias Row = { a : Int; x : Int; z : Int }

read_x : Row -> Int
let read_x row = row.x

open_x : forall r. Int -> { x : Int | r } -> Int
let rec open_x depth row = if depth <= 0 then row.x else open_x (depth - 1) row

sum_rows : Row -> Row -> Int -> Int
let sum_rows left right count =
  let mut i = count
  let mut acc = 0
  while i > 0 do
    let row = if i % 2 == 0 then left else right
    acc = acc + row.x
    i = i - 1
  acc

closed_total : Int
let closed_total =
  let row = { z = 90; x = 7; a = 80 }
  sum_rows row { ...row; x = 11 } 4

main : Unit ->{Host.Console, Host.Arguments} Unit
let main () =
  let n = List.length (Platform.args ())
  let r = { z = 90; x = n + 7; a = 80 }
  let s = { ...r; x = n + 11 }
  let a = { x = n + 13; z = 90 }
  let b = { a = 80; x = n + 17 }
  Platform.stdout_line (show [read_x r, read_x s, open_x n a, open_x n b, open_x n a, open_x n b, closed_total])
";
    let dir = project(
        "closed_record_slot_image",
        &[("flick.toml", APP), ("src/App/Main.fl", source)],
    );
    let build = flick_no_path(
        &dir,
        &[
            "build",
            "--target",
            "vm",
            "--profile",
            "release",
            "--out-dir",
            "dist",
        ],
    );
    assert!(build.status.success(), "{}", stderr(&build));
    let bytes = fs::read(dir.join("dist/main.fvm")).expect("read the compiled image");
    let image = VmImage::decode(&bytes).expect("decode release image");
    let entry = image.entry().expect("image entry");
    let prepared = match image.root_layer() {
        Some(root) => tier1::prepare_rooted(image.program(), entry, root),
        None => tier1::prepare(image.program(), entry),
    }
    .expect("prepare release bytecode");
    let code = prepared.disassemble("App.Main", DisasmScope::All);
    assert!(
        code.lines()
            .any(|line| line.contains("field_slot ") && line.contains(".x [1]")),
        "closed Row.x needs canonical slot 1: {code}"
    );

    let report = VmSession::with_host_mode(HostMode::Deterministic).measure_time(
        image.program(),
        &Name::new("App.Main", "closed_total"),
        None,
        &TypePrintContext::default(),
        &PrintLimits::default(),
        None,
        false,
        None,
    );
    assert_eq!(
        report.outcome,
        PrintableEvalOutcome::Value {
            value: PrintableValue::Number("36".into()),
            stdout: String::new(),
        }
    );
    let metrics = report.metrics.expect("Tier 1 counters");
    assert_eq!(metrics.record_slot_reads, 4);
    assert_eq!(metrics.record_slot_fallbacks, 0);
    assert_eq!(metrics.record_name_reads, 0);

    let expected = "[7, 11, 13, 17, 13, 17, 36]\n";
    assert_open_shape_reads(&prepared, expected);
    for tier in ["0", "1"] {
        let out = flick_no_path(
            &dir,
            &["run", "--target", "vm", "--vm-tier", tier, "dist/main.fvm"],
        );
        assert!(out.status.success(), "{}", stderr(&out));
        assert_eq!(stdout(&out), expected);
    }
}

#[cfg(feature = "vm")]
fn assert_open_shape_reads(main: &Prepared, expected: &str) {
    use flick_vm::record_shapes::{RecordReadCache, RecordShapeConfig};
    use flick_vm::tier0::{Heap, HostMode, ProgramOutcome, Value};
    use flick_vm::tier1;

    let mut heap = Heap::with_record_shapes(RecordShapeConfig::Shared {
        read_cache: RecordReadCache::Poly,
        cache_transitions: false,
    });
    let (run, metrics) = tier1::execute_prepared_main_outcome_measured(
        &mut heap,
        main,
        u64::MAX,
        HostMode::Deterministic,
    );
    assert!(
        matches!(run.outcome, ProgramOutcome::Returned(Value::Unit)),
        "{:?}",
        run.outcome
    );
    assert_eq!(run.stdout, expected);
    assert_eq!(
        (metrics.record_cache_hits, metrics.record_cache_misses),
        (2, 2)
    );
    heap.finish().expect("release image leaves no live objects");
}

#[test]
fn build_target_vm_emits_fvm_image_and_run_executes_it_standalone() {
    let main = "\
module App.Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console, Host.Arguments} Unit
let main () =
  let args = Platform.args ()
  Platform.stdout_line (\"hello from fvm: \" ++ show args)
";
    let dir = project(
        "vm_build_and_run_fvm",
        &[("flick.toml", APP), ("src/App/Main.fl", main)],
    );

    for profile in ["debug", "release"] {
        let out_dir = format!("out-{profile}");
        let build_out = flick_no_path(
            &dir,
            &[
                "build",
                "--target",
                "vm",
                "--profile",
                profile,
                "--out-dir",
                &out_dir,
            ],
        );
        assert!(
            build_out.status.success(),
            "flick build --target vm ({profile}) failed:\n{}",
            stderr(&build_out)
        );
        let image_path = dir.join(&out_dir).join("main.fvm");
        assert!(
            image_path.is_file(),
            "expected built VM image at {}",
            image_path.display()
        );
        let bytes = fs::read(&image_path).expect("read main.fvm");
        assert!(
            bytes.starts_with(b"FLKM"),
            "expected FLKM magic header in {}",
            image_path.display()
        );

        // Execute the built `.fvm` from an isolated directory without `flick.toml` or `PATH`.
        let isolated = env::temp_dir().join(format!(
            "flick_fvm_run_isolated_{}_{profile}",
            process::id()
        ));
        let _ = fs::create_dir_all(&isolated);
        let run_out = flick_no_path(
            &isolated,
            &[
                "run",
                "--target",
                "vm",
                &image_path.to_string_lossy(),
                "--",
                "alpha",
                "beta",
            ],
        );
        assert!(
            run_out.status.success(),
            "flick run --target vm ({profile}) failed:\n{}",
            stderr(&run_out)
        );
        assert_eq!(stdout(&run_out), "hello from fvm: [\"alpha\", \"beta\"]\n");
        let _ = fs::remove_dir_all(&isolated);
    }
}

#[test]
fn build_target_vm_handles_standalone_fl_and_library_and_rejects_corrupt_images() {
    let dir = project(
        "vm_build_standalone_and_corrupt",
        &[(
            "hello.fl",
            "module Hello exposing (main)\n\nimport Host\nimport Platform\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line \"standalone fvm\"\n",
        )],
    );

    let build_out = flick_no_path(
        &dir,
        &["build", "--target", "vm", "hello.fl", "--out-dir", "dist"],
    );
    assert!(
        build_out.status.success(),
        "standalone build --target vm failed:\n{}",
        stderr(&build_out)
    );
    let image_path = dir.join("dist/main.fvm");
    assert!(image_path.is_file());

    for tier in ["0", "1"] {
        let run_out = flick_no_path(
            &dir,
            &[
                "run",
                "--target",
                "vm",
                "--vm-tier",
                tier,
                &image_path.to_string_lossy(),
            ],
        );
        assert!(
            run_out.status.success(),
            "run standalone main.fvm --vm-tier {tier} failed:\n{}",
            stderr(&run_out)
        );
        assert_eq!(stdout(&run_out), "standalone fvm\n");
    }

    // Truncated image fails cleanly without panicking.
    let valid_bytes = fs::read(&image_path).expect("read valid image");
    let truncated_path = dir.join("dist/truncated.fvm");
    fs::write(&truncated_path, &valid_bytes[..40]).expect("write truncated");
    let trunc_run = flick_no_path(
        &dir,
        &["run", "--target", "vm", &truncated_path.to_string_lossy()],
    );
    assert_eq!(trunc_run.status.code(), Some(1), "{trunc_run:?}");
    assert!(
        stderr(&trunc_run).contains("FLICK-P012") && stderr(&trunc_run).contains("truncated"),
        "expected clean P012 truncation error, got:\n{}",
        stderr(&trunc_run)
    );

    // Compiler-hash mismatch reports BOTH expected and found hashes cleanly.
    let mut bad_hash = valid_bytes;
    bad_hash[8] ^= 0xff;
    let bad_hash_path = dir.join("dist/bad_hash.fvm");
    fs::write(&bad_hash_path, &bad_hash).expect("write bad_hash");
    let hash_run = flick_no_path(
        &dir,
        &["run", "--target", "vm", &bad_hash_path.to_string_lossy()],
    );
    assert_eq!(hash_run.status.code(), Some(1), "{hash_run:?}");
    let err = stderr(&hash_run);
    assert!(
        err.contains("FLICK-P012")
            && err.contains("compiler hash mismatch")
            && err.contains("expected ")
            && err.contains("found "),
        "expected both hashes in error message, got:\n{err}"
    );
}
