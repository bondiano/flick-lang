//! Paired benchmark of the two typed-DSL plugins on the native compiler host.

use std::env;
use std::fs::File;
use std::hint::black_box;
use std::io::{BufWriter, Write};
use std::path::PathBuf;
use std::slice;
use std::time::Instant;

use flick_backend::host::runtime;
use serde::Serialize;
use wasmtime::component::Component;
use wasmtime::{Result, Store};

use super::{
    FUEL, MEMORY, Plugin, State, Wasm, convert, engine, memory_limits, plugin_store,
    prepare_plugin, read,
};
use fixture::{Fixture, KEYWORD, check_arena, check_parser_import};

mod fixture;

#[derive(Clone, Copy)]
enum Case {
    Metadata,
    Collect,
    Expand,
    Decline,
    Complete,
    Member,
    Hover,
    Miss,
}
const CASES: [Case; 8] = [
    Case::Metadata,
    Case::Collect,
    Case::Expand,
    Case::Decline,
    Case::Complete,
    Case::Member,
    Case::Hover,
    Case::Miss,
];
impl Case {
    fn name(self) -> &'static str {
        match self {
            Self::Metadata => "metadata",
            Self::Collect => "collect",
            Self::Expand => "expand_valid",
            Self::Decline => "expand_declined",
            Self::Complete => "complete",
            Self::Member => "complete_member",
            Self::Hover => "hover",
            Self::Miss => "hover_miss",
        }
    }

    fn call(
        self,
        guest: &Plugin,
        store: &mut Store<State>,
        fixture: &Fixture,
    ) -> Result<(u128, u64)> {
        let block = &fixture.block;
        match self {
            Self::Metadata => checked_call(
                store,
                |s| guest.call_metadata(s),
                |out| {
                    let m = convert::from_metadata(out);
                    assert_eq!(m.heads.len(), 1);
                    assert_eq!(m.heads[0].head, "validate");
                    assert_eq!(m.heads[0].module, "PositiveDsl");
                },
            ),
            Self::Collect => checked_call(
                store,
                |s| guest.call_collect(s, slice::from_ref(block)),
                |state| assert!(state.is_empty()),
            ),
            Self::Expand | Self::Decline => checked_call(
                store,
                |s| guest.call_expand(s, block, &[]),
                |out| {
                    if matches!(self, Self::Expand) {
                        check_arena(&convert::from_arena(out.expect("valid expansion")));
                    } else {
                        let errors = out.expect_err("declined expansion");
                        assert_eq!(errors.len(), 1);
                        let diagnostic =
                            convert::from_diagnostic(errors.into_iter().next().expect("V001"));
                        assert_eq!(diagnostic.code.as_deref(), Some("V001"));
                        assert_eq!(diagnostic.span, KEYWORD);
                        assert_eq!(diagnostic.severity, flick_plugin::Severity::Error);
                        assert!(diagnostic.fixes.is_empty());
                        assert_eq!(
                            diagnostic.message,
                            "expected `positive` followed by an Int expression"
                        );
                    }
                },
            ),
            Self::Complete | Self::Member => {
                let member = matches!(self, Self::Member);
                checked_call(
                    store,
                    |s| guest.call_complete(s, block, &[], KEYWORD.start, member),
                    |out| {
                        if member {
                            assert!(out.is_empty());
                        } else {
                            assert_eq!(out.len(), 1);
                            let item = convert::from_completion(
                                out.into_iter().next().expect("positive completion"),
                            );
                            assert_eq!(item.label, "positive");
                            assert_eq!(
                                item.detail.as_deref(),
                                Some("Int -> Result ValidationError Int")
                            );
                        }
                    },
                )
            }
            Self::Hover | Self::Miss => {
                let miss = matches!(self, Self::Miss);
                let offset = if miss { KEYWORD.end + 1 } else { KEYWORD.start };
                checked_call(
                    store,
                    |s| guest.call_hover(s, block, &[], offset, &[]),
                    |out| {
                        if miss {
                            assert!(out.is_none());
                        } else {
                            let hover = convert::from_hover(out.expect("keyword hover"));
                            assert_eq!(hover.span, KEYWORD);
                            assert_eq!(
                                hover.markdown,
                                "`positive`: an Int greater than zero, or `NotPositive`. No I/O."
                            );
                        }
                    },
                )
            }
        }
    }
}

fn checked_call<R>(
    store: &mut Store<State>,
    call: impl FnOnce(&mut Store<State>) -> Result<R>,
    verify: impl FnOnce(R),
) -> Result<(u128, u64)> {
    let before = store.get_fuel()?;
    let start = Instant::now();
    let out = call(store)?;
    let ns = start.elapsed().as_nanos();
    let fuel = before - store.get_fuel()?;
    assert!(fuel > 0 && fuel <= FUEL);
    verify(out);
    Ok((ns, fuel))
}

#[derive(Serialize)]
struct Row<'a> {
    guest: &'a str,
    phase: &'a str,
    hook: &'a str,
    iteration: usize,
    ns: u128,
    #[serde(skip_serializing_if = "Option::is_none")]
    fuel: Option<u64>,
}

fn order(pair: usize) -> [usize; 2] {
    if pair.is_multiple_of(2) {
        [0, 1]
    } else {
        [1, 0]
    }
}

fn count(name: &str, default: usize) -> usize {
    env::var(name).map_or(default, |v| v.parse().expect("nonnegative sample count"))
}

fn warm(wasm: &Wasm, fixture: &Fixture, case: Case) -> Result<(u128, u128, u64)> {
    let (component, linker) = wasm.compiled().expect("production linker");
    let state = State {
        source: fixture.source(),
        limits: memory_limits(MEMORY),
    };
    let mut store = plugin_store(engine().expect("production engine"), state);
    prepare_plugin(&mut store)?;
    let start = Instant::now();
    let guest = Plugin::instantiate(&mut store, component, linker)?;
    let instantiate_ns = start.elapsed().as_nanos();
    let (call_ns, fuel) = case.call(&guest, &mut store, fixture)?;
    Ok((instantiate_ns, call_ns, fuel))
}

#[test]
#[ignore = "needs both release typed-DSL plugin components and a timing output path"]
fn measure_typed_dsl_plugins() -> Result<()> {
    let path =
        |name| PathBuf::from(env::var_os(name).expect("benchmark path environment variable"));
    let guests = [
        (
            "rust",
            read("rust", &path("FLICK_PLUGIN_BENCH_RUST_COMPONENT")).expect("Rust component"),
        ),
        (
            "flick",
            read("flick", &path("FLICK_PLUGIN_BENCH_FLICK_COMPONENT")).expect("Flick component"),
        ),
    ];
    let mut output = BufWriter::new(File::create(path("FLICK_PLUGIN_BENCH_HOOKS_OUT"))?);
    let mut record = |row: Row<'_>| -> Result<()> {
        serde_json::to_writer(&mut output, &row)?;
        writeln!(output)?;
        Ok(())
    };
    let cold = count("FLICK_PLUGIN_BENCH_COLD", 20);
    for i in 0..cold {
        for index in order(i) {
            let (guest, wasm) = &guests[index];
            let engine =
                runtime::engine(None).expect("fresh production-config engine without cache");
            let start = Instant::now();
            let compiled = Component::new(&engine, &wasm.bytes)?;
            let ns = start.elapsed().as_nanos();
            black_box(&compiled);
            record(Row {
                guest,
                phase: "compile",
                hook: "component",
                iteration: i,
                ns,
                fuel: None,
            })?;
        }
    }
    let valid = Fixture::new("positive");
    let invalid = Fixture::new("negative");
    for (_, wasm) in &guests {
        check_parser_import(wasm, &valid);
    }
    let warmup = count("FLICK_PLUGIN_BENCH_WARMUP", 100);
    let samples = count("FLICK_PLUGIN_BENCH_SAMPLES", 1000);
    for case in CASES {
        let fixture = if matches!(case, Case::Decline) {
            &invalid
        } else {
            &valid
        };
        for (report, pairs) in [(false, warmup), (true, samples)] {
            for i in 0..pairs {
                for index in order(i) {
                    let (guest, wasm) = &guests[index];
                    let (instantiate, call, fuel) = warm(wasm, fixture, case)?;
                    if report {
                        for (phase, ns, fuel) in [
                            ("instantiate", instantiate, None),
                            ("call", call, Some(fuel)),
                        ] {
                            record(Row {
                                guest,
                                phase,
                                hook: case.name(),
                                iteration: i,
                                ns,
                                fuel,
                            })?;
                        }
                    }
                }
            }
        }
    }
    output.flush()?;
    Ok(())
}
