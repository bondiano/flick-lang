//! A program runs on the Engine while its regions compile and enters them
//! once they are ready.

use std::collections::BTreeMap;
use std::sync::mpsc::{self, Receiver};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use flick_core::ir::memory::{
    Block, Exit, Function, Global, Instruction, Name, Operation, Program,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_vm_core::{Heap, ProgramOutcome, Value};
use flick_vm_stdlib::HostMode;

use super::CompiledRegionModule;
use crate::native::backend::{
    LoopInstance, RegionBackend, RegionInstantiateSpec, RegionModuleHandle, RegionTables,
    active_region_backend,
};
use crate::native::compiled::CompiledLoopTable;
use crate::native::region::select::RegionPlan;
use crate::native::{BailoutHook, RegionBailoutHook};
use crate::prepare::prepare_base;
use crate::{Prepared, execute_prepared_native_with_hooks};

/// The native backend, or none, once the test sends which.
#[derive(Debug)]
struct GatedBackend(Mutex<Receiver<Option<Arc<dyn RegionBackend>>>>);

impl RegionBackend for GatedBackend {
    fn instantiate_loop(&self, _wasm: &[u8]) -> Result<Box<dyn LoopInstance>, String> {
        Err("the test has no loops".to_owned())
    }

    fn instantiate_region(
        &self,
        wasm: &[u8],
        spec: &RegionInstantiateSpec,
        tables: Arc<RegionTables>,
    ) -> Result<Box<dyn RegionModuleHandle>, String> {
        let released = self.0.lock().expect("gate").recv();
        released
            .ok()
            .flatten()
            .ok_or("no backend")?
            .instantiate_region(wasm, spec, tables)
    }

    fn runs_over_heap(&self) -> bool {
        true
    }
}

/// `main = 20 + 22`, whose initializer is a region.
fn sum() -> Prepared {
    let entry = Name::new("Background", "main");
    let int = |binding, value| Instruction::Let {
        binding,
        value: Operation::Literal(Lit::Int(value)),
    };
    let program = Program {
        functions: BTreeMap::from([(
            0,
            Function {
                params: vec![],
                body: Block {
                    instructions: vec![
                        int(0, 20),
                        int(1, 22),
                        Instruction::Let {
                            binding: 2,
                            value: Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 0,
                                right: 1,
                            },
                        },
                    ],
                    exit: Exit::Return(2),
                },
            },
        )]),
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        ..Program::default()
    };
    prepare_base(&program, &entry, None).expect("prepare")
}

/// Runs `main` and returns how many regions it entered.
fn region_calls(bytecode: &Prepared, regions: &CompiledRegionModule) -> u64 {
    let mut heap = Heap::new();
    let (report, counters) = execute_prepared_native_with_hooks(
        &mut heap,
        bytecode,
        &CompiledLoopTable::default(),
        regions,
        Vec::new(),
        u64::MAX,
        HostMode::Deterministic,
        Vec::new(),
        false,
        None,
        BailoutHook::None,
        RegionBailoutHook::None,
    );
    assert!(matches!(
        report.outcome,
        ProgramOutcome::Returned(Value::Int(42))
    ));
    heap.finish().expect("no leaks");
    counters.region_calls
}

/// The region calls before and after the backend gets `released`.
fn calls_around_release(released: Option<Arc<dyn RegionBackend>>) -> (u64, u64) {
    let bytecode = Arc::new(sum());
    let (release, gate) = mpsc::channel();
    let backend = Arc::new(GatedBackend(Mutex::new(gate)));
    let plan = RegionPlan::analyze(&bytecode, &[]);
    let regions =
        CompiledRegionModule::from_plan(&bytecode, plan, backend, true).expect("encode regions");
    assert_eq!(regions.compiled_count(), 1);
    assert!(regions.is_compiling());
    let before = region_calls(&bytecode, &regions);
    release.send(released).expect("the compile thread waits");
    while regions.is_compiling() {
        thread::yield_now();
    }
    (before, region_calls(&bytecode, &regions))
}

#[test]
fn a_program_runs_before_its_regions_compile_and_enters_them_after() {
    assert_eq!(calls_around_release(active_region_backend()), (0, 1));
}

#[test]
fn a_region_module_that_fails_to_compile_leaves_the_program_interpreted() {
    assert_eq!(calls_around_release(None), (0, 0));
}

/// The backoff of the arena would switch off regions that are worth it over the
/// heap.
#[test]
fn no_region_runs_with_an_arena_before_the_regions_over_the_heap_compile() {
    let bytecode = Arc::new(sum());
    let (_release, gate) = mpsc::channel();
    let backend = Arc::new(GatedBackend(Mutex::new(gate)));
    let plan = RegionPlan::analyze(&bytecode, &[]);
    let regions =
        CompiledRegionModule::from_plan(&bytecode, plan, backend, true).expect("encode regions");
    let deadline = Instant::now() + Duration::from_secs(60);
    while regions.heap.get().is_none() && Instant::now() < deadline {
        thread::yield_now();
    }
    assert!(regions.is_compiling());
    assert!(regions.heap.get().is_some());
}
