//! The VM plugin `vm_bytes` of `vm/tests/plugin-bytes`, the baseline of the
//! plugin call path: what each call crosses and copies on each tier and,
//! ignored, what a call costs with buffers of 1 KiB, 64 KiB and 1 MiB.
#![cfg(feature = "vm-plugins")]

mod vm_plugins_support;

use std::hint::black_box;
use std::sync::Arc;
use std::time::{Duration, Instant};

use flick_test_vm_bytes as sample;
use flick_vm::plugins::{Copies, Linked, PluginHost, PluginValue, WasmtimePlugin};
use flick_vm::sandbox::SandboxConfig;
use vm_plugins_support::{Lowered, Tier, component_of, link, lower_project, run_with_args};

fn lower() -> Lowered {
    lower_project("plugin-bytes", "VmBytes.fl")
}

fn host() -> Arc<WasmtimePlugin> {
    let (pin, bytes) = component_of("plugin-bytes");
    Arc::new(WasmtimePlugin::load(&pin, &bytes).expect("the pinned component loads"))
}

/// What the program prints for `calls` calls of `function` on `size`
/// bytes `a`, computed here.
fn expected(function: &str, size: usize, calls: usize) -> String {
    let mut bytes = vec![b'a'; size];
    let result = if function == "checksum" {
        let last = if calls == 0 {
            0
        } else {
            sample::checksum(&bytes)
        };
        last.to_string()
    } else {
        for _ in 0..calls {
            sample::mix(&mut bytes, 3, 1, 2).expect("a positive stride");
        }
        let shown = |byte: Option<&u8>| byte.map_or("None".to_owned(), |b| format!("Some {b}"));
        format!(
            "{size} bytes, {} {}",
            shown(bytes.first()),
            shown(bytes.get(1))
        )
    };
    format!("{function} {size} x{calls}: {result}\n")
}

/// The payload copies of one call on `tier`.
fn copies_per_call(tier: Tier, function: &str) -> u64 {
    let engine = u64::from(tier != Tier::Reference);
    // the buffer: the VM's copy out of its heap, the host's into a WIT value
    // and the canonical ABI's into the component's memory, and the
    // Engine's out of its flat heap before them
    let argument = 3 + engine;
    // the canonical ABI's copy of `mix`'s result out of the component's
    // memory, and the Engine's into its flat heap after it
    let result = if function == "mix" { 1 + engine } else { 0 };
    argument + result
}

fn run(tier: Tier, lowered: &Lowered, plugins: &Linked, args: [&str; 3]) -> String {
    run_with_args(
        tier,
        lowered,
        plugins,
        &SandboxConfig::unrestricted(),
        &args,
    )
    .unwrap_or_else(|e| panic!("{tier:?} runs {args:?}: {e}"))
}

#[test]
fn each_call_crosses_once_and_copies_every_payload() {
    let lowered = lower();
    for tier in [Tier::Reference, Tier::Engine, Tier::EngineNative] {
        for function in ["checksum", "mix"] {
            let plugins = link(host(), &lowered).expect("the sample links");
            let out = run(tier, &lowered, &plugins, [function, "4096", "3"]);
            assert_eq!(out, expected(function, 4096, 3), "{tier:?}");
            let per_call = copies_per_call(tier, function);
            let plugins = plugins.plugins();
            assert_eq!(plugins.boundary_calls(), 3, "{tier:?} {function}");
            assert_eq!(
                plugins.copies(),
                Copies {
                    count: 3 * per_call,
                    bytes: 3 * per_call * 4096,
                },
                "{tier:?} {function}"
            );
        }
    }
}

#[test]
fn a_run_without_calls_copies_nothing() {
    let lowered = lower();
    let plugins = link(host(), &lowered).expect("the sample links");
    let out = run(Tier::Engine, &lowered, &plugins, ["mix", "4096", "0"]);
    assert_eq!(out, expected("mix", 4096, 0));
    assert_eq!(plugins.plugins().boundary_calls(), 0);
    assert_eq!(plugins.plugins().copies(), Copies::default());
}

/// The fastest of three timings of `f`, divided by `calls`.
fn per_call(calls: u32, mut f: impl FnMut()) -> Duration {
    let mut fastest = Duration::MAX;
    for _ in 0..3 {
        let start = Instant::now();
        f();
        fastest = fastest.min(start.elapsed());
    }
    fastest / calls
}

fn micros(time: Duration) -> String {
    format!("{:.2}", time.as_secs_f64() * 1e6)
}

/// Prints, for each buffer size, function and tier, the time of a call
/// from a program (each run's time with `calls` calls less its time with
/// none), of the same call made to the host directly, and of the function
/// computed natively, with the copies of a call.
/// `cargo test --profile e2e -p flick-vm --features vm-plugins --test vm_bytes_plugin -- --ignored --nocapture`
#[test]
#[ignore = "measures time: run it in an optimized build"]
fn measure_the_time_and_copies_of_a_call() {
    let lowered = lower();
    println!(
        "| size | function | tier | VM call µs | host call µs | native µs | copies | copied bytes |"
    );
    println!("|-|-|-|-:|-:|-:|-:|-:|");
    for (size, calls) in [(1usize << 10, 2000u32), (64 << 10, 200), (1 << 20, 20)] {
        for function in ["checksum", "mix"] {
            let name = if function == "mix" {
                sample::MIX_FIELDS
            } else {
                sample::CHECKSUM
            };
            let mut args = vec![PluginValue::Bytes(vec![b'a'; size])];
            if function == "mix" {
                args.extend([3, 1, 2].map(PluginValue::Int));
            }
            let direct = host();
            let host_call = per_call(calls, || {
                for _ in 0..calls {
                    black_box(direct.invoke_intrinsic(name, &args).expect("the call"));
                }
            });
            let mut bytes = vec![b'a'; size];
            let native = per_call(calls, || {
                for _ in 0..calls {
                    if function == "mix" {
                        sample::mix(black_box(&mut bytes), 3, 1, 2).expect("a positive stride");
                    } else {
                        black_box(sample::checksum(black_box(&bytes)));
                    }
                }
            });
            for tier in [Tier::Reference, Tier::Engine] {
                let plugins = link(host(), &lowered).expect("the sample links");
                let (size_arg, calls_arg) = (size.to_string(), calls.to_string());
                let none = per_call(1, || {
                    run(tier, &lowered, &plugins, [function, &size_arg, "0"]);
                });
                let before = plugins.plugins().copies();
                let all = per_call(1, || {
                    run(tier, &lowered, &plugins, [function, &size_arg, &calls_arg]);
                });
                let copies = plugins.plugins().copies();
                // three runs of `calls` calls each
                let runs = 3 * u64::from(calls);
                println!(
                    "| {} KiB | {function} | {tier:?} | {} | {} | {} | {} | {} |",
                    size >> 10,
                    micros(all.saturating_sub(none) / calls),
                    micros(host_call),
                    micros(native),
                    (copies.count - before.count) / runs,
                    (copies.bytes - before.bytes) / runs,
                );
            }
        }
    }
}
