//! Two modules instantiated from the same immutable code: `Twin.A.counter`
//! and `Twin.B.counter` share one initializer, whose bytes a verified image
//! holds once. Each global is initialized on its own and keeps its own `Ref`
//! cell, and each run of the same image bytes starts from fresh state, on
//! every tier.

#[path = "warm_image_support/mod.rs"]
#[allow(dead_code, reason = "a shared support module")]
mod support;

use flick_core::ir::BinOp;
use flick_core::ir::Lit;
use flick_core::ir::memory::{Instruction, Intrinsic, Name, Operation, Program};
use flick_core::numeric::{Arith, Num};
use flick_vm::image::{
    ImageError, VmImage, build_static_image, execute_image_main_engine_with_sink,
    execute_image_main_native_with_sink, execute_image_main_with_sink,
};
use flick_vm::reference::{ExecutionReport, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::verify_image_bytes;
use flick_vm::stdlib::ConsoleSink;

use support::{build_program, fn_body, let_};

/// A tier's image runner.
type Run = fn(
    &mut Heap,
    &VmImage,
    &Name,
    u64,
    HostMode,
    Vec<String>,
    &mut (dyn ConsoleSink + 'static),
) -> Result<ExecutionReport, ImageError>;

#[derive(Debug)]
struct Discard;

impl ConsoleSink for Discard {
    fn write_stdout(&mut self, _: &str) {}
    fn write_stderr(&mut self, _: &str) {}
}

fn global(module: &str) -> Operation {
    Operation::Global(Name::new(module, "counter"))
}

fn intrinsic(kind: Intrinsic, args: Vec<u32>) -> Operation {
    Operation::Intrinsic { kind, args }
}

fn int(op: Arith, left: u32, right: u32) -> Operation {
    Operation::Binary {
        op: BinOp::Arith(op, Num::Int),
        left,
        right,
    }
}

/// `main` sets `Twin.A.counter` to 5, then returns `A * 10 + B`: 50 when
/// the two cells are apart, 55 when they are one.
fn program() -> Program {
    let init = fn_body(
        vec![],
        vec![
            let_(0, Operation::Literal(Lit::Int(0))),
            let_(1, intrinsic(Intrinsic::RefMake, vec![0])),
        ],
        1,
    );
    let main = fn_body(
        vec![],
        vec![
            let_(0, global("Twin.A")),
            let_(1, Operation::Literal(Lit::Int(5))),
            let_(2, intrinsic(Intrinsic::RefSet, vec![0, 1])),
            Instruction::Drop(2),
            let_(3, global("Twin.A")),
            let_(4, intrinsic(Intrinsic::RefGet, vec![3])),
            let_(5, global("Twin.B")),
            let_(6, intrinsic(Intrinsic::RefGet, vec![5])),
            let_(7, Operation::Literal(Lit::Int(10))),
            let_(8, int(Arith::Mul, 4, 7)),
            let_(9, int(Arith::Add, 8, 6)),
        ],
        9,
    );
    build_program(
        vec![(0, init), (1, main)],
        vec![
            ("Twin.A", "counter", 0),
            ("Twin.B", "counter", 0),
            ("App", "main", 1),
        ],
    )
}

#[test]
fn modules_sharing_code_initialize_apart_and_keep_their_own_state() {
    let entry = Name::new("App", "main");
    let bytes = build_static_image(program(), Vec::new(), Some(entry.clone()), None)
        .expect("an image")
        .encode()
        .expect("image bytes");
    let image = verify_image_bytes(&bytes).expect("verified bytes");
    let initializers: Vec<_> = (image.program().globals.iter())
        .filter(|global| global.name.name == "counter")
        .map(|global| global.initializer)
        .collect();
    assert_eq!(initializers, [0, 0], "one initializer for both modules");

    let tiers: [(&str, Run); 3] = [
        ("reference", execute_image_main_with_sink),
        ("engine", execute_image_main_engine_with_sink),
        ("native code", execute_image_main_native_with_sink),
    ];
    for (tier, run) in tiers {
        // two instances of the same bytes: the second sees none of the first's writes
        for instance in 0..2 {
            let mut heap = Heap::new();
            let report = run(
                &mut heap,
                &image,
                &entry,
                u64::MAX,
                HostMode::Deterministic,
                Vec::new(),
                &mut Discard,
            )
            .unwrap_or_else(|error| panic!("{tier}: {error}"));
            match report.outcome {
                ProgramOutcome::Returned(value) => {
                    assert_eq!(value, Value::Int(50), "{tier}, instance {instance}");
                    heap.drop_value(value).expect("a dropped value");
                }
                other => panic!("{tier}: {other:?}"),
            }
            heap.finish()
                .unwrap_or_else(|leak| panic!("{tier} leaked: {leak}"));
        }
    }
}
