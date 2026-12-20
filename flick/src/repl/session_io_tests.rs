//! Unit tests for `:save`, `:stash`, `:load`, `:edit`, and `:image` (`#1022`).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

#[cfg(feature = "vm")]
use flick_core::repl::PrintOptions;

#[cfg(feature = "vm")]
use super::backend_session::TempSessionDir;
#[cfg(feature = "vm")]
use super::backend_switch::SwitchingReplEngine;
#[cfg(feature = "vm")]
use super::config::ProjectContext;
#[cfg(feature = "vm")]
use super::engine::FixPreview;
use super::engine::{EngineResponse, ReplEngine};
use super::session_io::{
    ImageCommand, TranscriptEntry, derive_module_name, format_stash, parse_image_args,
    parse_path_arg, parse_save_args, parse_stash,
};
#[cfg(feature = "vm")]
use super::{LoopOptions, run_eval_phrases};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn unique_tmp(name: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    env::temp_dir().join(format!("flick-repl-sio-{}-{n}-{name}", process::id()))
}

#[test]
fn parse_save_and_image_args_validate_inputs() {
    let (path, mod_name) = parse_save_args("/tmp/my_session.fl").expect("default module name");
    assert_eq!(path, PathBuf::from("/tmp/my_session.fl"));
    assert_eq!(mod_name, "MySession");

    let (path, mod_name) = parse_save_args("out.fl App.Saved").expect("explicit module name");
    assert_eq!(path, PathBuf::from("out.fl"));
    assert_eq!(mod_name, "App.Saved");

    assert!(parse_save_args("").is_err());
    assert!(parse_save_args("a.fl B C").is_err());
    assert_eq!(derive_module_name(Path::new("123.fl")), "SavedSession");

    assert_eq!(
        parse_image_args("save /tmp/a.fvm").expect("save"),
        ImageCommand::Save(PathBuf::from("/tmp/a.fvm"))
    );
    assert_eq!(
        parse_image_args("load /tmp/a.fvm").expect("load"),
        ImageCommand::Load(PathBuf::from("/tmp/a.fvm"))
    );
    assert!(parse_image_args("drop /tmp/a.fvm").is_err());
    assert!(parse_image_args("save").is_err());
}

#[test]
fn stash_round_trip_preserves_failed_phrases_and_skips_them_on_load() {
    let entries = vec![
        TranscriptEntry {
            input: "let x = 10".to_owned(),
            succeeded: true,
            is_command: false,
        },
        TranscriptEntry {
            input: "1 + \"bad\"".to_owned(),
            succeeded: false,
            is_command: false,
        },
        TranscriptEntry {
            input: ":t x".to_owned(),
            succeeded: true,
            is_command: true,
        },
        TranscriptEntry {
            input: ":set width 100".to_owned(),
            succeeded: true,
            is_command: true,
        },
        TranscriptEntry {
            input: ":bogus".to_owned(),
            succeeded: false,
            is_command: true,
        },
        TranscriptEntry {
            input: "let y = x + 32".to_owned(),
            succeeded: true,
            is_command: false,
        },
    ];
    let stashed = format_stash(&[], &entries);
    assert!(stashed.contains("-- flick-repl-stash v2"));
    assert!(stashed.contains("-- failed:\n-- 1 + \"bad\""));
    assert!(stashed.contains("-- failed:\n-- :bogus"));

    let replayed = parse_stash(&stashed).expect("recognized stash header");
    assert_eq!(
        replayed,
        vec!["let x = 10", ":set width 100", "let y = x + 32"]
    );
    assert!(parse_stash("module Foo exposing (..)\nlet x = 1\n").is_none());
}

#[cfg(feature = "vm")]
#[test]
fn vm_render_saved_module_drops_shadowed_decls_and_orders_dependencies() {
    let mut engine = super::vm_engine::VmReplEngine::new();
    let interrupt = Arc::new(AtomicBool::new(false));

    for phrase in [
        "let f = (+ 1)",
        "type Boxed = Boxed Int",
        "instance Show Boxed =\n  let show b = match b with | Boxed n -> \"Boxed(\" ++ show n ++ \")\"",
        "let f = (* 10)",
        "let use_both n = show (Boxed (f n))",
    ] {
        let resp = engine.eval(phrase, Arc::clone(&interrupt));
        assert!(
            matches!(resp, EngineResponse::Output { .. }),
            "phrase failed: {phrase}\n{resp:?}"
        );
    }

    let rendered = engine
        .render_saved_module("SavedCheck")
        .expect("render saved module");
    assert!(rendered.starts_with("module SavedCheck exposing (..)\n"));
    assert!(
        !rendered.contains("(+ 1)"),
        "shadowed version of f must be dropped:\n{rendered}"
    );
    assert!(rendered.contains("let f = (* 10)"), "{rendered}");
    let pos_type = rendered.find("type Boxed").expect("Boxed decl");
    let pos_f = rendered.find("let f = (* 10)").expect("f decl");
    let pos_use = rendered.find("let use_both").expect("use_both decl");
    assert!(
        pos_type < pos_use && pos_f < pos_use,
        "declarations must appear in dependency order:\n{rendered}"
    );
}

#[cfg(feature = "vm")]
#[test]
fn vm_image_save_and_load_preserves_let_bang_data_types_and_rejects_hash_mismatch() {
    let tmp_txt = unique_tmp("data.txt");
    let tmp_img = unique_tmp("session.fvm");
    fs::write(&tmp_txt, "hello-from-image").expect("write tmp txt");

    let interrupt = Arc::new(AtomicBool::new(false));
    {
        let mut engine = super::vm_engine::VmReplEngine::new();
        assert!(matches!(
            engine.eval("import File", Arc::clone(&interrupt)),
            EngineResponse::Output { .. }
        ));
        assert!(matches!(
            engine.provide("File.node", Arc::clone(&interrupt)),
            EngineResponse::Output { .. }
        ));
        let read_phrase = format!("let! content = File.read_text \"{}\"", tmp_txt.display());
        let resp = engine.eval(&read_phrase, Arc::clone(&interrupt));
        assert!(
            matches!(resp, EngineResponse::Output { .. }),
            "let! read_text failed: {resp:?}"
        );
        assert!(matches!(
            engine.eval("let double = (* 2)", Arc::clone(&interrupt)),
            EngineResponse::Output { .. }
        ));
        let save_resp = engine.save_image(&tmp_img);
        assert!(
            matches!(save_resp, EngineResponse::Output { .. }),
            "save_image failed: {save_resp:?}"
        );
    }

    // Delete the file BEFORE loading the image to prove effects are NOT re-run.
    let _ = fs::remove_file(&tmp_txt);

    {
        let mut fresh = super::vm_engine::VmReplEngine::new();
        let load_resp = fresh.load_image(&tmp_img);
        assert!(
            matches!(load_resp, EngineResponse::Output { .. }),
            "load_image failed: {load_resp:?}"
        );
        match fresh.eval("content", Arc::clone(&interrupt)) {
            EngineResponse::Output { result, .. } => {
                assert_eq!(result.as_deref(), Some("\"hello-from-image\" : String"));
            }
            other => panic!("expected restored content without re-running file read: {other:?}"),
        }
        match fresh.eval("double 21", Arc::clone(&interrupt)) {
            EngineResponse::Output { result, .. } => {
                assert_eq!(result.as_deref(), Some("42 : Int"));
            }
            other => panic!("expected restored function `double`: {other:?}"),
        }
        match fresh.type_of("content") {
            EngineResponse::Output { result, .. } => {
                assert_eq!(result.as_deref(), Some("String"));
            }
            other => panic!("expected :t content to work after image load: {other:?}"),
        }
        match fresh.type_of("double") {
            EngineResponse::Output { result, .. } => {
                assert_eq!(result.as_deref(), Some("Int -> Int"));
            }
            other => panic!("expected :t double to work after image load: {other:?}"),
        }
    }

    // Corrupt a byte inside the 32-byte compiler_hash (bytes 8..40) and verify
    // `:image load` fails naming BOTH expected and found hashes.
    let mut corrupted = fs::read(&tmp_img).expect("read saved image");
    assert!(corrupted.len() > 40);
    corrupted[8] ^= 0xff;
    let bad_img = unique_tmp("corrupted.fvm");
    fs::write(&bad_img, &corrupted).expect("write corrupted image");

    let mut fresh = super::vm_engine::VmReplEngine::new();
    match fresh.load_image(&bad_img) {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("compiler hash mismatch")
                    && message.contains("expected ")
                    && message.contains("found "),
                "expected mismatch naming both hashes, got: {message}"
            );
        }
        other => panic!("expected hash mismatch error, got: {other:?}"),
    }

    let _ = fs::remove_file(&tmp_img);
    let _ = fs::remove_file(&bad_img);
}

#[cfg(feature = "vm")]
#[test]
fn vm_image_marks_unserializable_host_resource_bindings_as_lost() {
    let tmp_img = unique_tmp("host-res.fvm");
    let interrupt = Arc::new(AtomicBool::new(false));
    {
        let mut engine = super::vm_engine::VmReplEngine::new();
        assert!(matches!(
            engine.eval("let! live_data = 7", Arc::clone(&interrupt)),
            EngineResponse::Output { .. }
        ));
        assert!(matches!(
            engine.eval("let! sock_handle = 1", Arc::clone(&interrupt)),
            EngineResponse::Output { .. }
        ));
        // Replace the VM global `Repl.P2.sock_handle` with a live `$vm_socket`
        // host handle object to simulate an unserializable host resource.
        engine.vm_session_mut().inject_host_handle_global_for_test(
            "Repl.P2",
            "sock_handle",
            "$vm_socket",
        );

        match engine.save_image(&tmp_img) {
            EngineResponse::Output {
                result: Some(msg), ..
            } => {
                assert!(
                    msg.contains("sock_handle") && msg.contains("open socket handle"),
                    "expected save message to mention skipped host resource: {msg}"
                );
            }
            other => panic!("expected lossy save to succeed with warning, got: {other:?}"),
        }
    }

    let mut fresh = super::vm_engine::VmReplEngine::new();
    match fresh.load_image(&tmp_img) {
        EngineResponse::Output {
            result: Some(msg), ..
        } => {
            assert!(
                msg.contains("sock_handle") && msg.contains(":rerun 2"),
                "expected load summary to mark sock_handle lost with :rerun hint: {msg}"
            );
        }
        other => panic!("expected load_image to succeed, got: {other:?}"),
    }
    assert_eq!(fresh.lost_binding_names(), vec!["sock_handle"]);
    // Plain-data let! survived without re-running effects.
    match fresh.eval("live_data", Arc::clone(&interrupt)) {
        EngineResponse::Output { result, .. } => {
            assert_eq!(result.as_deref(), Some("7 : Int"));
        }
        other => panic!("expected live_data to survive: {other:?}"),
    }
    // Using the lost host resource reports the actionable lost-binding error.
    match fresh.eval("sock_handle", Arc::clone(&interrupt)) {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("sock_handle") && message.contains(":rerun 2"),
                "expected lost binding error with :rerun 2, got: {message}"
            );
        }
        other => panic!("expected lost binding error, got: {other:?}"),
    }
    // `:t sock_handle` still works via restored interface!
    match fresh.type_of("sock_handle") {
        EngineResponse::Output { result, .. } => {
            assert_eq!(result.as_deref(), Some("Int"));
        }
        other => panic!("expected :t sock_handle to work: {other:?}"),
    }

    let _ = fs::remove_file(&tmp_img);
}

#[cfg(feature = "vm")]
#[test]
fn vm_image_load_preserves_configured_tier_sandbox_and_args_and_drops_breakpoints() {
    use flick_core::repl::PrintOptions;
    use flick_vm::reference::HostMode;
    use flick_vm::repl_host::ReplHostConfig;
    use flick_vm::sandbox::{Capability, CapabilitySet, ResourceLimits, SandboxConfig};
    use flick_vm::session::ExecutionTier;

    use super::debug_command::{BreakTarget, DebugCommand};
    use super::vm_engine::VmReplEngine;

    let tmp_img = unique_tmp("preserve-config.fvm");
    let interrupt = Arc::new(AtomicBool::new(false));
    {
        let mut engine = VmReplEngine::new();
        assert!(matches!(
            engine.eval("let answer = 42", Arc::clone(&interrupt)),
            EngineResponse::Output { .. }
        ));
        assert!(matches!(
            engine.save_image(&tmp_img),
            EngineResponse::Output { .. }
        ));
    }

    let caps = CapabilitySet::pure()
        .allow(Capability::Clock)
        .allow(Capability::Random);
    let mut limits = ResourceLimits::unlimited();
    limits.fuel = Some(100_000);
    limits.heap_bytes = Some(2 * 1024 * 1024);
    let config = ReplHostConfig {
        host_mode: HostMode::Deterministic,
        sandbox: SandboxConfig::untrusted()
            .with_capabilities(caps)
            .with_limits(limits),
        program_args: vec!["--mode".to_owned(), "check".to_owned()],
        tier: ExecutionTier::Engine,
        force_region_guard_fail: true,
    };

    let mut target = VmReplEngine::with_host_config(PrintOptions::plain(), config);
    // Arm a breakpoint before loading the image to verify it is reported dropped.
    assert!(matches!(
        target.debugger(
            DebugCommand::Break(BreakTarget::Error),
            Arc::clone(&interrupt)
        ),
        EngineResponse::Output { .. }
    ));

    match target.load_image(&tmp_img) {
        EngineResponse::Output {
            result: Some(msg), ..
        } => {
            assert!(
                msg.contains("dropped 1 breakpoint(s): the image starts a new session"),
                "expected dropped breakpoint notice: {msg}"
            );
        }
        other => panic!("expected load_image to succeed: {other:?}"),
    }

    let host = target.repl_host();
    assert_eq!(host.tier(), ExecutionTier::Engine);
    assert_eq!(host.session().tier(), ExecutionTier::Engine);
    assert_eq!(host.session().capabilities(), caps);
    assert_eq!(host.session().limits().fuel, Some(100_000));
    assert_eq!(host.session().limits().heap_bytes, Some(2 * 1024 * 1024));
    assert!(host.session().force_region_guard_fail());
    assert_eq!(host.config().host_mode, HostMode::Deterministic);
    assert_eq!(host.config().program_args, vec!["--mode", "check"]);
    assert!(!host.debugging());

    match target.eval("answer", Arc::clone(&interrupt)) {
        EngineResponse::Output { result, .. } => {
            assert_eq!(result.as_deref(), Some("42 : Int"));
        }
        other => panic!("expected restored `answer`: {other:?}"),
    }

    target.shutdown().expect("zero leaked VM roots");
    let _ = fs::remove_file(&tmp_img);
}

#[cfg(feature = "vm")]
#[test]
fn vm_image_load_syncs_compare_history_and_switching_engine_log() {
    let tmp_img = unique_tmp("compare-and-restart.fvm");
    let interrupt = Arc::new(AtomicBool::new(false));
    {
        let mut engine = SwitchingReplEngine::new_vm(
            PrintOptions::plain(),
            Box::new(|name, _| Err(format!("unexpected resolver call for `{name}`"))),
        );
        assert!(matches!(
            engine.eval("let k = 40", Arc::clone(&interrupt)),
            EngineResponse::Output { .. }
        ));
        assert!(matches!(
            engine.eval("let addk x = x + k", Arc::clone(&interrupt)),
            EngineResponse::Output { .. }
        ));
        assert!(matches!(
            engine.eval("let! bonus = task { 2 }", Arc::clone(&interrupt)),
            EngineResponse::Output { .. }
        ));
        assert!(matches!(
            engine.save_image(&tmp_img),
            EngineResponse::Output { .. }
        ));
        let _ = engine.shutdown();
    }

    let mut fresh = SwitchingReplEngine::new_vm(
        PrintOptions::plain(),
        Box::new(|name, _| Err(format!("unexpected resolver call for `{name}`"))),
    );
    match fresh.load_image(&tmp_img) {
        EngineResponse::Output { .. } => {}
        other => panic!("expected load_image to succeed, got: {other:?}"),
    }

    match fresh.eval("addk bonus", Arc::clone(&interrupt)) {
        EngineResponse::Output { result, .. } => {
            assert_eq!(result.as_deref(), Some("42 : Int"));
        }
        other => panic!("expected `addk bonus == 42 : Int`, got: {other:?}"),
    }

    match fresh.compare("--backends vm addk bonus", Arc::clone(&interrupt)) {
        EngineResponse::Output {
            result: Some(table),
            ..
        } => {
            assert!(
                table.contains("42 : Int"),
                "expected `:compare` after image load to return `42 : Int`, got:\n{table}"
            );
        }
        other => panic!("expected `:compare` after image load to succeed, got: {other:?}"),
    }

    match fresh.restart() {
        EngineResponse::Output { .. } => {}
        other => panic!("expected `:restart` after image load to succeed, got: {other:?}"),
    }

    match fresh.eval("addk bonus", Arc::clone(&interrupt)) {
        EngineResponse::Output { result, .. } => {
            assert_eq!(result.as_deref(), Some("42 : Int"));
        }
        other => panic!("expected `addk bonus == 42 : Int` after restart, got: {other:?}"),
    }

    let _ = fresh.shutdown();
    let _ = fs::remove_file(&tmp_img);
}

#[cfg(feature = "vm")]
#[test]
fn vm_image_load_preserves_project_context_and_project_modules() {
    let outside = TempSessionDir::create("img_proj_outside").expect("outside dir");
    let proj_dir = TempSessionDir::create("img_proj_demo").expect("proj dir");
    let std_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let manifest = format!(
        "schema-version = 1\n\n[package]\nname = \"demo\"\nversion = \"0.1.0\"\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nstd = {{ path = {:?} }}\n",
        std_dir.display().to_string()
    );
    fs::create_dir_all(proj_dir.path().join("src/Demo")).expect("src/Demo");
    fs::write(proj_dir.path().join("flick.toml"), manifest).expect("write flick.toml");
    fs::write(
        proj_dir.path().join("src/Demo/Math.fl"),
        "module Demo.Math exposing (add)\n\nadd : Int -> Int -> Int\nlet add a b = a + b\n",
    )
    .expect("write Math.fl");

    let tmp_img = unique_tmp("project-session.fvm");
    let interrupt = Arc::new(AtomicBool::new(false));
    let make_ctx = || ProjectContext {
        start_dir: outside.path().to_path_buf(),
        explicit_project: Some(proj_dir.path().to_path_buf()),
        ..ProjectContext::default()
    };

    {
        let mut engine = SwitchingReplEngine::new_vm_with_project(
            PrintOptions::plain(),
            Box::new(|name, _| Err(format!("unexpected resolver call for `{name}`"))),
            make_ctx(),
        );
        assert!(matches!(
            engine.eval("import Demo.Math exposing (add)", Arc::clone(&interrupt)),
            EngineResponse::Output { .. }
        ));
        assert!(matches!(
            engine.eval("let x = add 20 22", Arc::clone(&interrupt)),
            EngineResponse::Output { .. }
        ));
        assert!(matches!(
            engine.save_image(&tmp_img),
            EngineResponse::Output { .. }
        ));
        let _ = engine.shutdown();
    }

    let mut fresh = SwitchingReplEngine::new_vm_with_project(
        PrintOptions::plain(),
        Box::new(|name, _| Err(format!("unexpected resolver call for `{name}`"))),
        make_ctx(),
    );
    match fresh.load_image(&tmp_img) {
        EngineResponse::Output { .. } => {}
        other => panic!("expected project image load to succeed, got: {other:?}"),
    }

    match fresh.eval("x", Arc::clone(&interrupt)) {
        EngineResponse::Output { result, .. } => {
            assert_eq!(result.as_deref(), Some("42 : Int"));
        }
        other => panic!("expected `x == 42 : Int` after project image load, got: {other:?}"),
    }

    match fresh.compare("--backends vm x", Arc::clone(&interrupt)) {
        EngineResponse::Output {
            result: Some(table),
            ..
        } => {
            assert!(
                table.contains("42 : Int"),
                "expected `:compare` after project image load to return `42 : Int`, got:\n{table}"
            );
        }
        other => panic!("expected `:compare` after project image load to succeed, got: {other:?}"),
    }

    let _ = fresh.shutdown();
    let _ = fs::remove_file(&tmp_img);
}

#[test]
fn stash_round_trip_resists_delimiter_injection_in_multiline_strings() {
    let tricky = "let s = \"\"\"\nline1\n-- phrase 99\n-- command:\n-- failed:\n-- flick-repl-stash v1\nline2\n\"\"\"";
    let entries = vec![TranscriptEntry {
        input: tricky.to_owned(),
        succeeded: true,
        is_command: false,
    }];
    let stashed = format_stash(&[], &entries);
    let parsed = parse_stash(&stashed).expect("recognized stash header");
    assert_eq!(parsed, vec![tricky]);

    // Legacy v1 stash without `(lines: N)` also does not split inside `""" ... """`.
    let legacy_v1 = format!("-- flick-repl-stash v1\n\n-- phrase 1\n{tricky}\n");
    let parsed_legacy = parse_stash(&legacy_v1).expect("legacy v1 stash");
    assert_eq!(parsed_legacy, vec![tricky]);
}

#[cfg(feature = "vm")]
#[test]
fn live_stash_and_load_preserves_multiline_string_with_stash_markers() {
    let stash_path = unique_tmp("multiline-markers.fl");
    let interrupt = Arc::new(AtomicBool::new(false));
    let tricky = "let s = \"\"\"\nline1\n-- phrase 99\n-- command:\n-- failed:\nline2\n\"\"\"";

    {
        let mut engine = super::vm_engine::VmReplEngine::new();
        let mut out = Vec::new();
        let mut err = Vec::new();
        let summary = run_eval_phrases(
            &mut engine,
            &[
                tricky.to_owned(),
                format!(":stash {}", stash_path.display()),
            ],
            &mut out,
            &mut err,
            &LoopOptions::default(),
            &interrupt,
        )
        .expect("stash run");
        assert!(
            !summary.had_error,
            "stash failed: {}",
            String::from_utf8_lossy(&err)
        );
    }

    let mut fresh = super::vm_engine::VmReplEngine::new();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let summary = run_eval_phrases(
        &mut fresh,
        &[format!(":load {}", stash_path.display()), "s".to_owned()],
        &mut out,
        &mut err,
        &LoopOptions::default(),
        &interrupt,
    )
    .expect("load run");
    let stdout = String::from_utf8(out).expect("utf8 stdout");
    let stderr = String::from_utf8(err).expect("utf8 stderr");
    assert!(
        !summary.had_error,
        "load failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("loaded 1 phrase(s)")
            && stdout.contains("-- phrase 99")
            && stdout.contains("-- failed:"),
        "expected intact multiline string after :load, got:\n{stdout}"
    );

    let _ = fs::remove_file(&stash_path);
}

#[cfg(feature = "vm")]
#[test]
fn load_fl_file_imports_clean_module_name_without_polluting_fix_or_diagnostics() {
    let dir = TempSessionDir::create("load_clean_mod").expect("temp dir");
    let foo_path = dir.path().join("Foo.fl");
    fs::write(
        &foo_path,
        "module Foo exposing (answer)\n\nanswer : Int\nlet answer = 42\n",
    )
    .expect("write Foo.fl");

    let interrupt = Arc::new(AtomicBool::new(false));
    let mut engine = super::vm_engine::VmReplEngine::with_project(
        PrintOptions::plain(),
        ProjectContext {
            start_dir: dir.path().to_path_buf(),
            explicit_project: None,
            ..ProjectContext::default()
        },
    );
    let mut out = Vec::new();
    let mut err = Vec::new();
    let summary = run_eval_phrases(
        &mut engine,
        &[format!(":load {}", foo_path.display()), "answer".to_owned()],
        &mut out,
        &mut err,
        &LoopOptions::default(),
        &interrupt,
    )
    .expect("run :load Foo.fl");
    let stdout = String::from_utf8(out).expect("utf8 stdout");
    let stderr = String::from_utf8(err).expect("utf8 stderr");
    assert!(
        !summary.had_error,
        "unexpected error:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("loaded Foo (rev 1)") && stdout.contains("42 : Int"),
        "expected Foo loaded and `answer` -> `42 : Int`, got:\n{stdout}"
    );
    assert!(
        engine.last_diagnostics().is_empty(),
        "expected empty last_diagnostics, got: {:?}",
        engine.last_diagnostics()
    );
    assert!(matches!(engine.prepare_fix(), FixPreview::NothingToFix));

    // Also verify `:fix` reports "no failed phrase to fix" right after `:load`.
    let mut fix_engine = super::vm_engine::VmReplEngine::with_project(
        PrintOptions::plain(),
        ProjectContext {
            start_dir: dir.path().to_path_buf(),
            explicit_project: None,
            ..ProjectContext::default()
        },
    );
    let mut fix_out = Vec::new();
    let mut fix_err = Vec::new();
    let _ = run_eval_phrases(
        &mut fix_engine,
        &[format!(":load {}", foo_path.display()), ":fix".to_owned()],
        &mut fix_out,
        &mut fix_err,
        &LoopOptions::default(),
        &interrupt,
    )
    .expect("run :load + :fix");
    let fix_stderr = String::from_utf8(fix_err).expect("utf8 fix stderr");
    assert!(
        fix_stderr.contains("no failed phrase to fix"),
        "expected `:fix` after `:load` to report `no failed phrase to fix`, got:\n{fix_stderr}"
    );
}

#[test]
fn quoted_paths_with_spaces_and_backslashes_parse_across_session_io_commands() {
    let (path, mod_name) =
        parse_save_args("\"/tmp/dir with spaces/my_mod.fl\"").expect("double-quoted :save");
    assert_eq!(path, PathBuf::from("/tmp/dir with spaces/my_mod.fl"));
    assert_eq!(mod_name, "MyMod");

    let (path, mod_name) =
        parse_save_args("'/tmp/dir with spaces/a.fl' Custom.Mod").expect("single-quoted :save");
    assert_eq!(path, PathBuf::from("/tmp/dir with spaces/a.fl"));
    assert_eq!(mod_name, "Custom.Mod");

    let (win_path, _) =
        parse_save_args("\"C:\\Users\\My Name\\saved.fl\"").expect("windows path :save");
    assert_eq!(win_path, PathBuf::from(r"C:\Users\My Name\saved.fl"));

    assert_eq!(
        parse_image_args("save \"/tmp/dir with spaces/snap.fvm\"").expect(":image save"),
        ImageCommand::Save(PathBuf::from("/tmp/dir with spaces/snap.fvm"))
    );
    assert_eq!(
        parse_image_args("load '/tmp/dir with spaces/snap.fvm'").expect(":image load"),
        ImageCommand::Load(PathBuf::from("/tmp/dir with spaces/snap.fvm"))
    );
    assert_eq!(
        parse_path_arg("\"/tmp/dir with spaces/s.fl\"", "usage").expect("double-quoted path"),
        PathBuf::from("/tmp/dir with spaces/s.fl")
    );
    assert_eq!(
        parse_path_arg("'/tmp/dir with spaces/s.fl'", "usage").expect("single-quoted path"),
        PathBuf::from("/tmp/dir with spaces/s.fl")
    );
    assert!(parse_save_args("\"/tmp/unterminated.fl").is_err());
    assert!(parse_image_args("save \"/tmp/unterminated.fvm").is_err());
    assert!(parse_path_arg("\"/tmp/unterminated.fl", "usage").is_err());
}

#[cfg(feature = "vm")]
#[test]
fn live_save_stash_load_and_image_work_with_quoted_paths_containing_spaces() {
    let base = TempSessionDir::create("quoted_spaces").expect("temp dir");
    let spaced = base.path().join("dir with spaces");
    fs::create_dir_all(&spaced).expect("create spaced dir");
    let save_path = spaced.join("saved mod.fl");
    let stash_path = spaced.join("stashed session.fl");
    let img_path = spaced.join("snap shot.fvm");
    let interrupt = Arc::new(AtomicBool::new(false));

    {
        let mut engine = super::vm_engine::VmReplEngine::new();
        let mut out = Vec::new();
        let mut err = Vec::new();
        let summary = run_eval_phrases(
            &mut engine,
            &[
                "let magic = 42".to_owned(),
                format!(":save \"{}\"", save_path.display()),
                format!(":stash \"{}\"", stash_path.display()),
                format!(":image save \"{}\"", img_path.display()),
            ],
            &mut out,
            &mut err,
            &LoopOptions::default(),
            &interrupt,
        )
        .expect("save/stash/image save");
        assert!(
            !summary.had_error,
            "commands failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out),
            String::from_utf8_lossy(&err)
        );
        assert!(save_path.exists() && stash_path.exists() && img_path.exists());
    }

    // Load stash with single quotes and verify `magic`.
    {
        let mut engine = super::vm_engine::VmReplEngine::new();
        let mut out = Vec::new();
        let mut err = Vec::new();
        let summary = run_eval_phrases(
            &mut engine,
            &[
                format!(":load '{}'", stash_path.display()),
                "magic".to_owned(),
            ],
            &mut out,
            &mut err,
            &LoopOptions::default(),
            &interrupt,
        )
        .expect("load quoted stash");
        let stdout = String::from_utf8(out).expect("utf8 stdout");
        assert!(
            !summary.had_error && stdout.contains("42 : Int"),
            "stash load failed:\nstdout:\n{stdout}\nstderr:\n{}",
            String::from_utf8_lossy(&err)
        );
    }

    // Load image with double quotes and verify `magic`.
    {
        let mut engine = super::vm_engine::VmReplEngine::new();
        let mut out = Vec::new();
        let mut err = Vec::new();
        let summary = run_eval_phrases(
            &mut engine,
            &[
                format!(":image load \"{}\"", img_path.display()),
                "magic".to_owned(),
            ],
            &mut out,
            &mut err,
            &LoopOptions::default(),
            &interrupt,
        )
        .expect("load quoted image");
        let stdout = String::from_utf8(out).expect("utf8 stdout");
        assert!(
            !summary.had_error && stdout.contains("42 : Int"),
            "image load failed:\nstdout:\n{stdout}\nstderr:\n{}",
            String::from_utf8_lossy(&err)
        );
    }
}

#[cfg(feature = "vm")]
#[test]
fn relative_load_resolves_against_explicit_project_and_invalid_manifest_fails_eval() {
    let outside = TempSessionDir::create("rel_load_outside").expect("outside dir");
    let proj_dir = TempSessionDir::create("rel_load_proj").expect("proj dir");
    let std_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let manifest = format!(
        "schema-version = 1\n\n[package]\nname = \"demo\"\nversion = \"0.1.0\"\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nstd = {{ path = {:?} }}\n",
        std_dir.display().to_string()
    );
    fs::create_dir_all(proj_dir.path().join("src/Demo")).expect("src/Demo");
    fs::write(proj_dir.path().join("flick.toml"), manifest).expect("write flick.toml");
    fs::write(
        proj_dir.path().join("Extra.fl"),
        "module Extra exposing (triple)\n\ntriple : Int -> Int\nlet triple x = x * 3\n",
    )
    .expect("write Extra.fl");
    fs::write(
        proj_dir.path().join("saved.stash.fl"),
        "-- flick-repl-stash v1\n\n-- phrase 1\nlet from_stash = 99\n",
    )
    .expect("write saved.stash.fl");

    let interrupt = Arc::new(AtomicBool::new(false));
    let mut engine = SwitchingReplEngine::new_vm_with_project(
        PrintOptions::plain(),
        Box::new(|name, _| Err(format!("unexpected resolver call for `{name}`"))),
        ProjectContext {
            start_dir: outside.path().to_path_buf(),
            explicit_project: Some(proj_dir.path().to_path_buf()),
            ..ProjectContext::default()
        },
    );
    let mut out = Vec::new();
    let mut err = Vec::new();
    let summary = run_eval_phrases(
        &mut engine,
        &[
            ":load Extra.fl".to_owned(),
            "triple 14".to_owned(),
            ":load saved.stash.fl".to_owned(),
            "from_stash".to_owned(),
        ],
        &mut out,
        &mut err,
        &LoopOptions::default(),
        &interrupt,
    )
    .expect("run relative :load in --project");
    let stdout = String::from_utf8(out).expect("utf8 stdout");
    let stderr = String::from_utf8(err).expect("utf8 stderr");
    assert!(
        !summary.had_error,
        "relative :load failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("42 : Int") && stdout.contains("99 : Int"),
        "expected `42 : Int` and `99 : Int`, got:\n{stdout}"
    );

    // Invalid flick.toml with explicit `--project` must surface diagnostic and fail eval.
    let bad_proj = TempSessionDir::create("bad_manifest_proj").expect("bad proj dir");
    fs::write(bad_proj.path().join("flick.toml"), "[broken toml").expect("write bad flick.toml");
    let mut bad_engine = super::vm_engine::VmReplEngine::with_project(
        PrintOptions::plain(),
        ProjectContext {
            start_dir: outside.path().to_path_buf(),
            explicit_project: Some(bad_proj.path().to_path_buf()),
            ..ProjectContext::default()
        },
    );
    let mut bad_out = Vec::new();
    let mut bad_err = Vec::new();
    let bad_summary = run_eval_phrases(
        &mut bad_engine,
        &["1 + 1".to_owned()],
        &mut bad_out,
        &mut bad_err,
        &LoopOptions::default(),
        &interrupt,
    )
    .expect("run eval with bad manifest");
    let bad_stderr = String::from_utf8(bad_err).expect("utf8 bad stderr");
    assert!(
        bad_summary.had_error,
        "expected fatal error for invalid explicit --project manifest"
    );
    assert!(
        bad_stderr.contains("FLICK-P00") || bad_stderr.contains("flick.toml"),
        "expected manifest diagnostic on stderr, got:\n{bad_stderr}"
    );
}

#[test]
fn stash_parse_skips_non_state_commands_and_keeps_state_commands() {
    let entries: Vec<TranscriptEntry> = [
        ("let f x = x + 1", false),
        (":?", true),
        (":break f", true),
        (":breaks", true),
        (":jobs", true),
        (":bg task { 1 }", true),
        (":kill 1", true),
        (":t f", true),
        (":time 1 + 1", true),
        (":alloc 1 + 1", true),
        (":bc 1 + 1", true),
        (":compare 1 + 1", true),
        (":tui", true),
        (":debug 1 + 1", true),
        (":output", true),
        (":fix", true),
        (":set", true),
        (":backend", true),
        (":module", true),
        (":set print-width 100", true),
        (":handle | Ask.ask () -> 42", true),
        (":provide File.node", true),
        (":redef let f x = x + 10", true),
        (":migrate cell (fun x -> x + 1)", true),
        (":backend vm", true),
        (":module Demo.Math", true),
        (":reload", true),
        (":restart", true),
    ]
    .into_iter()
    .map(|(input, is_command)| TranscriptEntry {
        input: input.to_owned(),
        succeeded: true,
        is_command,
    })
    .collect();

    let stashed = format_stash(&[], &entries);
    let replayed = parse_stash(&stashed).expect("recognized stash header");
    assert_eq!(
        replayed,
        vec![
            "let f x = x + 1",
            ":set print-width 100",
            ":handle | Ask.ask () -> 42",
            ":provide File.node",
            ":redef let f x = x + 10",
            ":migrate cell (fun x -> x + 1)",
            ":backend vm",
            ":module Demo.Math",
            ":reload",
            ":restart",
        ]
    );
}

#[cfg(feature = "vm")]
#[test]
fn stash_live_replay_skips_non_state_commands_and_keeps_state_commands() {
    let stash_path = unique_tmp("filter-commands.fl");
    let interrupt = Arc::new(AtomicBool::new(false));
    {
        let mut engine = super::vm_engine::VmReplEngine::new();
        let mut out = Vec::new();
        let mut err = Vec::new();
        let summary = run_eval_phrases(
            &mut engine,
            &[
                "effect Ask = ask : Unit ->{} Int".to_owned(),
                ":handle | Ask.ask () -> 42".to_owned(),
                "let f x = x + 1".to_owned(),
                ":?".to_owned(),
                ":break f".to_owned(),
                ":jobs".to_owned(),
                ":t f".to_owned(),
                ":time 1 + 1".to_owned(),
                ":bc 1 + 1".to_owned(),
                ":set print-width 100".to_owned(),
                ":redef let f x = x + 100".to_owned(),
                format!(":stash {}", stash_path.display()),
            ],
            &mut out,
            &mut err,
            &LoopOptions::default(),
            &interrupt,
        )
        .expect("live stash with mixed commands");
        assert!(
            !summary.had_error,
            "stash session failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out),
            String::from_utf8_lossy(&err)
        );
    }

    let stash_text = fs::read_to_string(&stash_path).expect("read stashed file");
    for skipped in [
        ":?",
        ":break f",
        ":jobs",
        ":t f",
        ":time 1 + 1",
        ":bc 1 + 1",
    ] {
        assert!(
            !stash_text.contains(skipped),
            "expected non-state command `{skipped}` omitted from stash:\n{stash_text}"
        );
    }

    let mut fresh = super::vm_engine::VmReplEngine::new();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let summary = run_eval_phrases(
        &mut fresh,
        &[
            format!(":load {}", stash_path.display()),
            "Ask.ask ()".to_owned(),
            "f 1".to_owned(),
        ],
        &mut out,
        &mut err,
        &LoopOptions::default(),
        &interrupt,
    )
    .expect("live load filtered stash");
    let stdout = String::from_utf8(out).expect("utf8 stdout");
    let stderr = String::from_utf8(err).expect("utf8 stderr");
    assert!(
        !summary.had_error,
        "load failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("42 : Int") && stdout.contains("101 : Int"),
        "expected `:handle` and `:redef` replayed cleanly, got:\n{stdout}"
    );
    assert!(
        !stdout.contains("Flick REPL") && !stdout.contains("(no background jobs)"),
        "expected non-state commands not replayed, got:\n{stdout}"
    );

    let _ = fs::remove_file(&stash_path);
}
