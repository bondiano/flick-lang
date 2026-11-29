//! Backend-neutral conformance and `#1014` acceptance tests against the real
//! pinned `backends/lua/package/component.wasm` running in persistent `lua` (5.1)
//! and `luajit` (2.1) processes.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use flick_backend::host::{Budget, WasmBackend, runtime};
use flick_backend::{BackendPin, Environment, OptionValue};
use flick_core::repl::PrintOptions;

use super::backend_engine::BackendReplEngine;
use super::engine::{EngineResponse, ReplEngine};
#[cfg(feature = "vm")]
use super::vm_engine::VmReplEngine;

fn open_pinned_lua_engine(dialect: &str) -> BackendReplEngine {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("repo root")
        .to_path_buf();
    let pkg_dir = repo.join("backends/lua/package");
    let pin: BackendPin = serde_json::from_slice(
        &fs::read(pkg_dir.join("backend.json")).expect("read lua backend.json"),
    )
    .expect("parse lua backend.json");
    let wasm = fs::read(pkg_dir.join("component.wasm")).expect("read lua component.wasm");
    let engine = runtime::engine(None).expect("wasmtime engine");
    let backend =
        Arc::new(WasmBackend::load(&engine, pin.clone(), &wasm, Budget::default()).expect("load"));
    let environment = Environment {
        backend: "lua".to_owned(),
        platform: "repl".to_owned(),
    };
    let mut options = vec![OptionValue {
        key: "dialect".to_owned(),
        value: dialect.to_owned(),
    }];
    if dialect == "luajit" {
        if let Ok(path) = env::var("LUAJIT")
            && !path.is_empty()
        {
            options.push(OptionValue {
                key: "session.luajit".to_owned(),
                value: path,
            });
        }
    } else if let Ok(path) = env::var("LUA51")
        && !path.is_empty()
    {
        options.push(OptionValue {
            key: "session.lua".to_owned(),
            value: path,
        });
    }
    BackendReplEngine::open_with_project(
        format!("lua-{dialect}"),
        backend,
        pin,
        environment,
        options,
        PrintOptions::default(),
        Duration::from_secs(2),
        Some(&repo),
    )
    .unwrap_or_else(|e| panic!("open live lua ({dialect}) repl session: {e}"))
}

fn eval_ok(engine: &mut dyn ReplEngine, phrase: &str) -> EngineResponse {
    engine.eval(phrase, Arc::new(AtomicBool::new(false)))
}

#[test]
#[ignore = "needs Lua 5.1 and LuaJIT"]
fn lua_live_session_type_function_let_bang_and_once_only_file_read() {
    for dialect in ["lua51", "luajit"] {
        let mut lua = open_pinned_lua_engine(dialect);
        check_type_function_and_let_bang(&mut lua, dialect);
        check_once_only_file_read_and_stdout(&mut lua, dialect);
        lua.shutdown().expect("shutdown lua");
    }
}

fn check_type_function_and_let_bang(lua: &mut BackendReplEngine, dialect: &str) {
    assert_eq!(
        eval_ok(lua, "type Shape = Circle Float | Rect Float Float"),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        },
        "{dialect}: type decl"
    );
    let p1_path = lua.session_dir().join("Repl/P1_c1.lua");
    let p1_mtime = fs::metadata(&p1_path)
        .expect("P1 chunk written")
        .modified()
        .expect("P1 mtime");

    assert_eq!(
        eval_ok(
            lua,
            "area : Shape -> Float\nlet area s =\n  match s with\n  | Circle r -> 3.0 * r * r\n  | Rect w h -> w * h"
        ),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        },
        "{dialect}: area fn"
    );
    assert_eq!(
        eval_ok(lua, "let! shape = Circle 2.0"),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        },
        "{dialect}: first let!"
    );
    assert_eq!(
        eval_ok(lua, "area shape"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("12 : Float".to_owned()),
        },
        "{dialect}: area shape"
    );
    assert_eq!(
        fs::metadata(&p1_path)
            .expect("P1 chunk still present")
            .modified()
            .expect("P1 mtime unchanged"),
        p1_mtime,
        "{dialect}: earlier chunk P1 must not be rewritten or replayed"
    );
}

fn check_once_only_file_read_and_stdout(lua: &mut BackendReplEngine, dialect: &str) {
    let data_file = lua.session_dir().join("read_once.lua");
    fs::write(&data_file, "return \"from-disk-once\"\n").expect("write data file");
    let data_path_lit = data_file.to_string_lossy().replace('\\', "/");

    assert_eq!(
        eval_ok(
            lua,
            "read_chunk : String -> String\nforeign pure read_chunk from global \"dofile\""
        ),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        },
        "{dialect}: foreign dofile"
    );
    assert_eq!(
        eval_ok(
            lua,
            &format!("let! loaded = read_chunk \"{data_path_lit}\"")
        ),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        },
        "{dialect}: second let! file read"
    );
    // Remove the file so any replay would fail immediately.
    fs::remove_file(&data_file).expect("remove data file after let!");

    assert_eq!(
        eval_ok(lua, "loaded"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("\"from-disk-once\" : String".to_owned()),
        },
        "{dialect}: reuse file-read binding without replay"
    );
    assert_eq!(
        eval_ok(lua, "loaded ++ \"!\""),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("\"from-disk-once!\" : String".to_owned()),
        },
        "{dialect}: reuse binding a second time"
    );

    assert_eq!(
        eval_ok(
            lua,
            "say : String -> Unit\nforeign pure say from global \"print\""
        ),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );
    assert_eq!(
        eval_ok(lua, "let! (a, b) =\n  say \"once\"\n  (10, 32)"),
        EngineResponse::Output {
            stdout: "once\n".to_owned(),
            result: None,
        },
        "{dialect}: destructuring let! captures stdout once"
    );
    assert_eq!(
        eval_ok(lua, "a + b"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("42 : Int".to_owned()),
        },
        "{dialect}: destructured binders reused with no stdout replay"
    );
}

#[test]
#[ignore = "needs Lua 5.1 and LuaJIT"]
fn lua_live_session_shadowing_keeps_earlier_closures_on_old_definition() {
    let phrases = [
        "let x = 10",
        "add_x : Int -> Int\nlet add_x y = x + y",
        "let x = 20",
        "add_x 5",
        "add_x x",
        "x",
    ];
    for dialect in ["lua51", "luajit"] {
        let mut lua = open_pinned_lua_engine(dialect);
        let results: Vec<EngineResponse> = phrases.iter().map(|p| eval_ok(&mut lua, p)).collect();
        assert_eq!(
            results[3],
            EngineResponse::Output {
                stdout: String::new(),
                result: Some("15 : Int".to_owned()),
            },
            "{dialect}: phrase-2 closure must keep phrase-1 `x = 10`"
        );
        assert_eq!(
            results[4],
            EngineResponse::Output {
                stdout: String::new(),
                result: Some("30 : Int".to_owned()),
            },
            "{dialect}: phrase-2 closure (10) + shadowed `x` (20) = 30"
        );
        assert_eq!(
            results[5],
            EngineResponse::Output {
                stdout: String::new(),
                result: Some("20 : Int".to_owned()),
            },
            "{dialect}: newest `x` is 20"
        );
        lua.shutdown().expect("shutdown lua");

        #[cfg(feature = "vm")]
        {
            let mut vm = VmReplEngine::with_print_options(PrintOptions::default());
            let vm_results: Vec<EngineResponse> =
                phrases.iter().map(|p| eval_ok(&mut vm, p)).collect();
            assert_eq!(results, vm_results, "{dialect} must match VM on shadowing");
            vm.shutdown().expect("shutdown vm");
        }
    }
}

#[test]
#[ignore = "needs Lua 5.1 and LuaJIT"]
fn lua_live_session_runtime_error_maps_to_repl_span_and_stays_usable() {
    for dialect in ["lua51", "luajit"] {
        let mut lua = open_pinned_lua_engine(dialect);
        assert_eq!(
            eval_ok(&mut lua, "let keep = 77"),
            EngineResponse::Output {
                stdout: String::new(),
                result: None,
            }
        );

        let fault = eval_ok(&mut lua, "todo \"boom\"");
        match &fault {
            EngineResponse::Error { message, .. } => {
                assert!(
                    message.contains("boom") && message.contains("<repl:2>:1"),
                    "{dialect}: expected source-mapped `<repl:2>:1` frame with `boom`, got:\n{message}"
                );
            }
            other => panic!("{dialect}: expected runtime Error from `todo`, got {other:?}"),
        }

        lua.ping(1)
            .unwrap_or_else(|e| panic!("{dialect}: Lua process must stay alive after error: {e}"));
        assert_eq!(
            eval_ok(&mut lua, "keep + 1"),
            EngineResponse::Output {
                stdout: String::new(),
                result: Some("78 : Int".to_owned()),
            },
            "{dialect}: session remains usable after runtime error"
        );

        // Multi-line function failing in non-tail position on line 3 maps its
        // traceback frame to `<repl:3>:3` and the caller frame to `<repl:4>:1`.
        assert_eq!(
            eval_ok(
                &mut lua,
                "boom : Int -> Int\nlet boom n =\n  let x = todo \"line3\"\n  x + n"
            ),
            EngineResponse::Output {
                stdout: String::new(),
                result: None,
            }
        );
        let nested_fault = eval_ok(&mut lua, "boom 1");
        match &nested_fault {
            EngineResponse::Error { message, .. } => {
                assert!(
                    message.contains("line3")
                        && message.contains("<repl:3>:3")
                        && message.contains("<repl:4>:1"),
                    "{dialect}: expected `<repl:3>:3` and `<repl:4>:1` in nested traceback, got:\n{message}"
                );
            }
            other => panic!("{dialect}: expected runtime Error from `boom 1`, got {other:?}"),
        }
        lua.ping(2).expect("lua still alive after nested error");
        lua.shutdown().expect("shutdown lua");
    }
}

#[test]
#[ignore = "needs Lua 5.1 and LuaJIT"]
fn lua_live_session_rejects_wow_and_love_host_bindings_at_use() {
    for dialect in ["lua51", "luajit"] {
        let mut lua = open_pinned_lua_engine(dialect);
        lua.add_session_file(
            "Wow/Api.fl",
            "@when \"lua && wow-retail\"\n\
             module Wow.Api exposing (spell_desc)\n\
             spell_desc : Int -> String\n\
             foreign pure spell_desc from global \"C_Spell.GetSpellDescription\"\n",
        );

        // Unused import of a WoW-only module is permitted by `#663`.
        assert_eq!(
            eval_ok(&mut lua, "import Wow.Api"),
            EngineResponse::Output {
                stdout: String::new(),
                result: None,
            },
            "{dialect}: unused import of @when module should succeed"
        );

        // Using a WoW-only binding fails at the use with `#663` FLICK-P064 naming the environment.
        let wow_use = eval_ok(&mut lua, "Wow.Api.spell_desc 1");
        match &wow_use {
            EngineResponse::Error { message, .. } => {
                assert!(
                    message.contains("FLICK-P064")
                        && message.contains("wow-retail")
                        && message.contains("lua/repl"),
                    "{dialect}: expected FLICK-P064 naming `wow-retail` and `lua/repl`, got:\n{message}"
                );
            }
            other => panic!("{dialect}: expected @when rejection for WoW binding, got {other:?}"),
        }

        // Direct WoW-only and LÖVE-only foreign globals also fail naming the missing host env.
        let direct_wow = eval_ok(
            &mut lua,
            "direct_spell : Int -> String\nforeign pure direct_spell from global \"C_Spell.GetSpellDescription\"",
        );
        match &direct_wow {
            EngineResponse::Error { message, .. } => {
                assert!(
                    message.contains("FLICK-P012") && message.contains("lua/wow-retail"),
                    "{dialect}: expected FLICK-P012 naming `lua/wow-retail`, got:\n{message}"
                );
            }
            other => panic!("{dialect}: expected refusal for direct WoW global, got {other:?}"),
        }

        let direct_love = eval_ok(
            &mut lua,
            "love_fps : Unit -> Float\nforeign pure love_fps from global \"love.timer.getFPS\"",
        );
        match &direct_love {
            EngineResponse::Error { message, .. } => {
                assert!(
                    message.contains("FLICK-P012") && message.contains("lua/love"),
                    "{dialect}: expected FLICK-P012 naming `lua/love`, got:\n{message}"
                );
            }
            other => panic!("{dialect}: expected refusal for direct LÖVE global, got {other:?}"),
        }

        // Session stays alive and usable after refusals.
        assert_eq!(
            eval_ok(&mut lua, "20 + 22"),
            EngineResponse::Output {
                stdout: String::new(),
                result: Some("42 : Int".to_owned()),
            }
        );
        lua.shutdown().expect("shutdown lua");
    }
}

#[test]
#[ignore = "needs Lua 5.1 and LuaJIT"]
fn lua_live_session_typed_values_match_numeric_policy_and_vm() {
    let phrases = [
        "()",
        "true",
        "42",
        "3.5",
        "1234567890123456789i64",
        "18446744073709551615u64",
        "123456789012345678901234567890n",
        "\"hello\"",
        "((), true)",
        "(1, \"hi\")",
        "{ x = 1; y = \"ok\" }",
        "List.map (fun x -> x * 2) [1, 2, 3]",
        "fun x -> x + 1",
    ];
    for dialect in ["lua51", "luajit"] {
        let mut lua = open_pinned_lua_engine(dialect);
        let lua_results: Vec<EngineResponse> =
            phrases.iter().map(|p| eval_ok(&mut lua, p)).collect();
        // Per `docs/backends/numeric-policy.md`, Float retains `-0` in shortest JS spelling.
        assert_eq!(
            eval_ok(&mut lua, "-0.0"),
            EngineResponse::Output {
                stdout: String::new(),
                result: Some("-0 : Float".to_owned()),
            },
            "{dialect}: -0.0 must preserve negative zero sign"
        );
        lua.shutdown().expect("shutdown lua");

        let expected = [
            "() : Unit",
            "true : Bool",
            "42 : Int",
            "3.5 : Float",
            "1234567890123456789 : Int64",
            "18446744073709551615 : UInt64",
            "123456789012345678901234567890n : BigInt",
            "\"hello\" : String",
            "((), true) : (Unit, Bool)",
            "(1, \"hi\") : (Int, String)",
            "{ x = 1, y = \"ok\" } : { x : Int; y : String }",
            "[2, 4, 6] : List Int",
            "<function> : Int -> Int",
        ];
        for (i, want) in expected.iter().enumerate() {
            assert_eq!(
                lua_results[i],
                EngineResponse::Output {
                    stdout: String::new(),
                    result: Some((*want).to_owned()),
                },
                "{dialect}: mismatch on phrase `{}`",
                phrases[i]
            );
        }

        #[cfg(feature = "vm")]
        {
            let mut vm = VmReplEngine::with_print_options(PrintOptions::default());
            let vm_results: Vec<EngineResponse> =
                phrases.iter().map(|p| eval_ok(&mut vm, p)).collect();
            assert_eq!(
                lua_results, vm_results,
                "{dialect}: Lua REPL value formatting must match VM"
            );
            vm.shutdown().expect("shutdown vm");
        }
    }
}
