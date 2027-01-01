//! Prepared images run as the ordinary images they are made from, and a file
//! that something changed is refused or runs within the limits of its host.

#[path = "../../host/tests/support/mod.rs"]
mod support;

#[path = "prepared_image/stored.rs"]
mod stored;

use std::any::Any;
use std::panic::AssertUnwindSafe;
use std::{env, panic, slice};

use flick_core::ir::memory::Name;
use flick_vm::engine::{Prepared, RunStats};
use flick_vm::image::{
    PreparedImage, VmImage, build_static_image, execute_prepared_image_measured,
    execute_sandboxed_image_main_engine_with_sink_measured,
    execute_sandboxed_image_main_native_with_sink_measured,
};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome};
use flick_vm::sandbox::{CapabilitySet, ResourceLimits, SandboxConfig};
use flick_vm::session::render_value;
use flick_vm::stdlib::ConsoleSink;

use sha2::{Digest as _, Sha256};
use stored::TestFile;
use support::{compiled, lowered};

/// Records, closures, dictionaries, a handler, a scratch object and a promise.
const PROGRAM: &str = r#"module Main exposing (main)

type alias Row = { name : String; count : Int }

type error Low = Low Int

effect Tick =
  tick : Unit -> Int

total : List Row -> Int
let total rows = rows |> List.map .count |> List.sum

need : Int -> Int ->{; Low} Int
let need least x = if x > least then x else Fail.fail (Low x)

ticks : Int ->{Tick} Int
let ticks n = if n == 0 then 0 else Tick.tick () + ticks (n - 1)

@no_alloc
gcd : Int -> Int -> Int
let gcd a b = if b == 0 then a else gcd b (a % b)

let main =
  let rows = [{ name = "a"; count = 12 }, { name = "b"; count = 30 }]
  let counted = try ticks 3 with | Tick.tick () -> 2
  let failed = try need 50 (total rows) with | Low n -> n + 1
  let nums = [total rows, counted, failed, gcd (total rows) 36]
  String.join ", " (List.map show nums)
"#;

#[derive(Debug, Default)]
struct NullSink;

impl ConsoleSink for NullSink {
    fn write_stdout(&mut self, _text: &str) {}
    fn write_stderr(&mut self, _text: &str) {}
}

fn image_of(source: &str) -> VmImage {
    let entry = Name::new("Main", "main");
    let program = lowered(&compiled("Main", source), slice::from_ref(&entry), true).expect("IR");
    build_static_image(program, vec![], Some(entry), None).expect("static image")
}

fn sandbox(fuel: Option<u64>) -> SandboxConfig {
    let mut limits = ResourceLimits::unlimited();
    limits.fuel = fuel;
    SandboxConfig {
        capabilities: CapabilitySet::pure(),
        limits,
    }
}

fn rendered(heap: &mut Heap, outcome: ProgramOutcome) -> String {
    match outcome {
        ProgramOutcome::Returned(value) => {
            let text = render_value(heap, &value).expect("a value to show");
            heap.drop_value(value).expect("the result goes");
            text
        }
        other => format!("{other:?}"),
    }
}

fn run_ordinary(image: &VmImage, native: bool, limits: &SandboxConfig) -> (String, RunStats) {
    let run = if native {
        execute_sandboxed_image_main_native_with_sink_measured
    } else {
        execute_sandboxed_image_main_engine_with_sink_measured
    };
    let mut heap = Heap::new();
    let entry = image.entry().expect("entry");
    let host = HostMode::Deterministic;
    let (report, stats) = run(&mut heap, image, entry, host, vec![], &mut NullSink, limits)
        .expect("ordinary image runs");
    (rendered(&mut heap, report.outcome), stats)
}

fn run_prepared(image: PreparedImage, native: bool, limits: &SandboxConfig) -> (String, RunStats) {
    let mut heap = Heap::new();
    let host = HostMode::Deterministic;
    let sink = &mut NullSink;
    let (report, stats) =
        execute_prepared_image_measured(&mut heap, image, native, host, vec![], sink, limits)
            .expect("prepared image runs");
    (rendered(&mut heap, report.outcome), stats)
}

fn reread(image: &VmImage) -> PreparedImage {
    let prepared = PreparedImage::build(image).expect("prepared image");
    PreparedImage::decode(&prepared.encode().expect("encode")).expect("decode")
}

#[test]
fn a_prepared_image_does_what_its_ordinary_one_does() {
    let image = image_of(PROGRAM);
    for native in [false, true] {
        let all = sandbox(None);
        let (value, stats) = run_prepared(reread(&image), native, &all);
        assert_eq!(value, "\"42, 6, 43, 6\"");
        assert_eq!((value, stats), run_ordinary(&image, native, &all));
    }
    // and stops at the same step
    for fuel in (0..400).step_by(7) {
        let limits = sandbox(Some(fuel));
        assert_eq!(
            run_prepared(reread(&image), false, &limits),
            run_ordinary(&image, false, &limits),
            "fuel {fuel}"
        );
    }
}

/// What follows from the code is not in the file, but is the same again.
#[test]
fn a_reader_finds_the_same_proofs() {
    let image = image_of(PROGRAM);
    let (built, read) = (
        PreparedImage::build(&image).expect("prepared image"),
        reread(&image),
    );
    let (built, read) = (built.bytecode(), read.bytecode());
    let shown = |code: &Prepared| {
        let functions: Vec<_> = (code.functions.iter())
            .map(|f| (&f.instructions, &f.spans, &f.block_len, &f.reserve))
            .collect();
        format!(
            "{functions:?} {:?} {:?}",
            code.arena_plans, code.arena_report
        )
    };
    assert_eq!(shown(read), shown(built));
    assert!(
        read.functions
            .iter()
            .any(|function| function.reserve.is_some()),
        "`gcd` keeps its promise"
    );
}

#[test]
fn a_program_has_one_prepared_image() {
    let encode = || {
        PreparedImage::build(&image_of(PROGRAM))
            .and_then(|image| image.encode())
            .expect("encode")
    };
    assert_eq!(encode(), encode());
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        let x = self.0.wrapping_mul(0x2545_f491_4f6c_dd1d);
        usize::try_from(x % n as u64).expect("fits")
    }
}

/// Changes bytes behind the header and the directory, so most of the files
/// have all sections in their places. Each gets the digest of what it holds.
#[test]
fn a_changed_file_is_refused_or_stays_in_its_limits() {
    const HEADER: usize = 96;
    const SECTIONS: usize = HEADER + 5 * 16;
    let count: usize = env::var("FLICK_FUZZ_ITERATIONS")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(5_000);
    let file = reread(&image_of(PROGRAM)).encode().expect("encode");
    let mut limits = sandbox(Some(20_000));
    limits.limits.heap_bytes = Some(1 << 20);
    limits.limits.max_stack_depth = Some(1_000);
    let (mut rng, mut ran) = (Rng(0x5eed_f11c_2007_0001), 0_usize);
    for i in 0..count {
        let mut bad = file.clone();
        for _ in 0..=rng.below(3) {
            let at = SECTIONS + rng.below(file.len() - SECTIONS);
            bad[at] = match rng.below(3) {
                0 => bad[at] ^ 1 << rng.below(8),
                1 => bad[SECTIONS + rng.below(file.len() - SECTIONS)],
                _ => u8::try_from(rng.below(256)).expect("a byte"),
            };
        }
        let digest = Sha256::digest(&bad[HEADER..]);
        bad[64..HEADER].copy_from_slice(&digest);
        let native = i % 4 == 0;
        let went = panic::catch_unwind(AssertUnwindSafe(|| {
            let image = PreparedImage::decode(&bad);
            let stored = PreparedImage::open(TestFile::of(bad));
            assert_eq!(image.is_ok(), stored.is_ok(), "one verdict on file {i}");
            let image = if i % 4 == 1 { stored } else { image }.ok()?;
            let (sink, host) = (&mut NullSink, HostMode::Deterministic);
            let mut heap = Heap::new();
            let _ = execute_prepared_image_measured(
                &mut heap,
                image,
                native,
                host,
                vec![],
                sink,
                &limits,
            );
            Some(())
        }));
        // only the compiler promises that no store loses a value, and a debug
        // build asserts it; another build leaks the value within its limit
        let is_lost_value = |panic: Box<dyn Any + Send>| {
            let message = panic.downcast_ref::<String>();
            assert!(
                message.is_some_and(|text| text.starts_with("store to occupied register")),
                "a panic on file {i}"
            );
            Some(())
        };
        ran += usize::from(went.unwrap_or_else(is_lost_value).is_some());
    }
    println!("{ran} of {count} changed files ran");
    assert!(ran > count / 100, "only {ran} of {count} files ran");
}
