//! The VM plugin `vm_bytes` of `vm/tests/plugin-bytes`, the baseline of the
//! plugin call path: what each call crosses and copies on each tier, which
//! buffers the Engine lends or moves, and, ignored, what a call costs with
//! buffers of 1 KiB, 64 KiB and 1 MiB.
#![cfg(feature = "vm-plugins")]

mod vm_plugins_support;

use std::hint::black_box;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use flick_test_vm_bytes as sample;
use flick_vm::plugins::{
    Buffer, Copies, Descriptor, Function, Linked, PluginHost, PluginValue, WasmtimePlugin,
};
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
    let bytes = vec![b'a'; size];
    let mut mixed = bytes.clone();
    for _ in 0..calls {
        sample::mix(&mut mixed, 3, 1, 2).expect("a positive stride");
    }
    let shown = |byte: Option<&u8>| byte.map_or("None".to_owned(), |b| format!("Some {b}"));
    let result = match function {
        "checksum" if calls == 0 => "0".to_owned(),
        "checksum" => sample::checksum(&bytes).to_string(),
        "made" => sample::checksum(&mixed).to_string(),
        "keep" => format!("{} {}", shown(bytes.first()), shown(mixed.first())),
        _ => format!(
            "{size} bytes, {} {}",
            shown(mixed.first()),
            shown(mixed.get(1))
        ),
    };
    format!("{function} {size} x{calls}: {result}\n")
}

/// The payload copies of a run of `calls` calls on `tier`. Reference
/// copies the bytes into a buffer for each call and a result's out of it.
/// The Engine copies the program's bytes into the plugin once, the first
/// time they cross, and a result's out once, when the program reads them;
/// a call copies nothing, and bytes the plugin made and the program never
/// reads are never copied.
fn copies_per_run(tier: Tier, function: &str, calls: u64) -> u64 {
    match (tier, function, calls) {
        // `filled` out, each `mix` in and out, `checksum` in
        (Tier::Reference, "made", _) => 2 * calls + 2,
        (Tier::Reference, "checksum", _) => calls,
        (Tier::Reference, _, _) => 2 * calls,
        (_, "made", _) | (_, _, 0) => 0,
        (_, "checksum", _) => 1,
        _ => 2,
    }
}

/// The calls into the plugin of a run: `made` calls `filled` and
/// `checksum` around its calls of `mix`.
fn boundary_calls(function: &str, calls: u64) -> u64 {
    if function == "made" { calls + 2 } else { calls }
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
fn each_call_crosses_once_and_the_engine_copies_no_bytes_per_call() {
    let lowered = lower();
    for tier in [Tier::Reference, Tier::Engine, Tier::EngineNative] {
        for function in ["checksum", "mix", "keep", "made"] {
            for calls in [1, 3] {
                let plugins = link(host(), &lowered).expect("the sample links");
                let out = run(
                    tier,
                    &lowered,
                    &plugins,
                    [function, "4096", &calls.to_string()],
                );
                assert_eq!(out, expected(function, 4096, calls), "{tier:?}");
                let copies = copies_per_run(tier, function, calls as u64);
                let plugins = plugins.plugins();
                let at = format!("{tier:?} {function} x{calls}");
                assert_eq!(
                    plugins.boundary_calls(),
                    boundary_calls(function, calls as u64),
                    "{at}"
                );
                assert_eq!(
                    plugins.copies(),
                    Copies {
                        count: copies,
                        bytes: copies * 4096,
                    },
                    "{at}"
                );
            }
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

/// `vm_bytes` in Rust over a table of buffers, as the guest glue keeps
/// them, noting how each call got its bytes.
#[derive(Default)]
struct Recorder {
    buffers: Mutex<Vec<Option<Vec<u8>>>>,
    passed: Mutex<Vec<&'static str>>,
}

impl Recorder {
    fn put(&self, bytes: Vec<u8>) -> Buffer {
        let mut buffers = self.buffers.lock().unwrap_or_else(PoisonError::into_inner);
        let len = u32::try_from(bytes.len()).expect("a small buffer");
        buffers.push(Some(bytes));
        let handle = u32::try_from(buffers.len() - 1).expect("few buffers");
        Buffer { handle, len }
    }

    fn bytes(&self, value: &PluginValue) -> Result<Vec<u8>, String> {
        let mut buffers = self.buffers.lock().unwrap_or_else(PoisonError::into_inner);
        let (buffer, kind) = match value {
            PluginValue::Bytes(buffer) => (buffer, "lent"),
            PluginValue::OwnedBytes(buffer) => (buffer, "moved"),
            _ => return Err("no bytes".to_owned()),
        };
        self.passed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(kind);
        let slot = &mut buffers[buffer.handle as usize];
        let bytes = if kind == "moved" {
            slot.take()
        } else {
            slot.clone()
        };
        bytes.ok_or_else(|| format!("no buffer {}", buffer.handle))
    }
}

impl PluginHost for Recorder {
    fn describe(&self) -> Result<Descriptor, String> {
        let function = |name: &str, signature: &str| Function {
            name: name.to_owned(),
            signature: signature.to_owned(),
        };
        Ok(Descriptor {
            id: sample::ID.to_owned(),
            version: "0.1.0".to_owned(),
            intrinsics: vec![
                function(sample::CHECKSUM, sample::CHECKSUM_SIGNATURE),
                function(sample::MIX, sample::MIX_SIGNATURE),
                function(sample::FILLED, sample::FILLED_SIGNATURE),
            ],
            host_functions: Vec::new(),
            passes: Vec::new(),
        })
    }

    fn invoke_intrinsic(&self, name: &str, args: &[PluginValue]) -> Result<PluginValue, String> {
        if let [PluginValue::Int(size), PluginValue::Int(byte)] = args {
            return Ok(PluginValue::OwnedBytes(
                self.put(sample::filled(*size, *byte)?),
            ));
        }
        let mut bytes = self.bytes(args.last().ok_or("no arguments")?)?;
        if name == sample::CHECKSUM {
            return Ok(PluginValue::Int(sample::checksum(&bytes)));
        }
        // the record's fields, by label, then the bytes
        let [
            PluginValue::Int(offset),
            PluginValue::Int(scale),
            PluginValue::Int(stride),
            _,
        ] = args
        else {
            return Err("mix takes three Ints and bytes".to_owned());
        };
        sample::mix(&mut bytes, *scale, *offset, *stride)?;
        Ok(PluginValue::OwnedBytes(self.put(bytes)))
    }

    fn invoke_host_function(&self, name: &str, _: &[PluginValue]) -> Result<PluginValue, String> {
        Err(format!("no host function `{name}`"))
    }

    fn run_pass(&self, name: &str, _: &[u8]) -> Result<Vec<u8>, String> {
        Err(format!("no pass `{name}`"))
    }

    fn hot_intrinsic_wasm(&self, _: &str) -> Result<Option<Vec<u8>>, String> {
        Ok(None)
    }

    fn adopt(&self, bytes: &[u8]) -> Result<Buffer, String> {
        Ok(self.put(bytes.to_vec()))
    }

    fn take(&self, handle: u32) -> Result<Vec<u8>, String> {
        let mut buffers = self.buffers.lock().unwrap_or_else(PoisonError::into_inner);
        buffers[handle as usize]
            .take()
            .ok_or_else(|| format!("no buffer {handle}"))
    }

    fn release(&self, handles: &[u32]) -> Result<(), String> {
        let mut buffers = self.buffers.lock().unwrap_or_else(PoisonError::into_inner);
        for &handle in handles {
            buffers[handle as usize] = None;
        }
        Ok(())
    }
}

#[test]
fn the_engine_lends_bytes_the_program_keeps_and_moves_the_rest() {
    let lowered = lower();
    let cases: [(_, _, &[&str]); 6] = [
        (Tier::Engine, "checksum", &["lent"; 3]),
        (Tier::Engine, "mix", &["moved"; 3]),
        // the first buffer is read after the calls; their results are not
        (Tier::Engine, "keep", &["lent", "moved", "moved"]),
        (Tier::Engine, "made", &["moved", "moved", "moved", "moved"]),
        // Reference copies the bytes into a buffer of each call's own
        (Tier::Reference, "checksum", &["moved"; 3]),
        (Tier::Reference, "keep", &["moved"; 3]),
    ];
    for (tier, function, passed) in cases {
        let recorder = Arc::new(Recorder::default());
        let plugins = link(recorder.clone(), &lowered).expect("the recorder links");
        let out = run(tier, &lowered, &plugins, [function, "64", "3"]);
        assert_eq!(out, expected(function, 64, 3), "{tier:?} {function}");
        let seen = recorder
            .passed
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        assert_eq!(*seen, passed, "{tier:?} {function}");
    }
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

/// The time of a call made to the host directly: `checksum` lent the
/// buffer, `mix` moved it, each time the last result.
fn host_call(size: usize, calls: u32, function: &str) -> Duration {
    let direct = host();
    let mut buffer = direct.adopt(&vec![b'a'; size]).expect("adopts");
    per_call(calls, || {
        for _ in 0..calls {
            if function == "checksum" {
                let args = [PluginValue::Bytes(buffer)];
                black_box(direct.invoke_intrinsic(sample::CHECKSUM, &args)).expect("sums");
            } else {
                // offset, scale and stride, then the bytes
                let mut args = [1, 3, 2].map(PluginValue::Int).to_vec();
                args.push(PluginValue::OwnedBytes(buffer));
                match direct.invoke_intrinsic(sample::MIX, &args) {
                    Ok(PluginValue::OwnedBytes(next)) => buffer = next,
                    other => panic!("mix gave {other:?}"),
                }
            }
        }
    })
}

/// Prints, for each buffer size, function and tier, the time of a call
/// from a program (each run's time with `calls` calls less its time with
/// none), of the same call made to the host directly, and of the function
/// computed natively, with the copies of a run of `calls` calls.
/// `cargo test --profile e2e -p flick-vm --features vm-plugins --test vm_bytes_plugin -- --ignored --nocapture`
#[test]
#[ignore = "measures time: run it in an optimized build"]
fn measure_the_time_and_copies_of_a_call() {
    let lowered = lower();
    println!(
        "| size | function | tier | VM call µs | host call µs | native µs | copies per run | copied bytes per run |"
    );
    println!("|-|-|-|-:|-:|-:|-:|-:|");
    for (size, calls) in [(1usize << 10, 2000u32), (64 << 10, 200), (1 << 20, 20)] {
        for function in ["checksum", "mix"] {
            let host_call = host_call(size, calls, function);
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
                println!(
                    "| {} KiB | {function} | {tier:?} | {} | {} | {} | {} | {} |",
                    size >> 10,
                    micros(all.saturating_sub(none) / calls),
                    micros(host_call),
                    micros(native),
                    // three runs of `calls` calls each
                    (copies.count - before.count) / 3,
                    (copies.bytes - before.bytes) / 3,
                );
            }
        }
    }
}
